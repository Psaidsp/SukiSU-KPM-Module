#include <linux/export.h>
#include <linux/module.h>
#include <linux/kernel.h>
#include <linux/fs.h>
#include <linux/kernfs.h>
#include <linux/file.h>
#include <linux/slab.h>
#include <linux/vmalloc.h>
#include <linux/uaccess.h>
#include <linux/elf.h>
#include <linux/kallsyms.h>
#include <linux/version.h>
#include <linux/list.h>
#include <linux/spinlock.h>
#include <linux/rcupdate.h>
#include <asm/elf.h>
#include <linux/vmalloc.h>
#include <linux/mm.h>
#include <linux/string.h>
#include <asm/cacheflush.h>
#include <linux/module.h>
#include <linux/vmalloc.h>
#include <linux/set_memory.h>
#include <linux/version.h>
#include <linux/export.h>
#include <linux/slab.h>
#include <linux/kprobes.h>
#include <linux/sched.h>
#include <linux/cred.h>
#include <linux/uprobes.h>
#include <linux/namei.h>
#include "infra/symbol_resolver.h"
#include "kpm.h"
#include "compact.h"
#include "policy/allowlist.h"
#include "manager/manager_identity.h"

static int sukisu_is_su_allow_uid(uid_t uid)
{
    return ksu_is_allow_uid_for_current(uid) ? 1 : 0;
}

static int sukisu_get_ap_mod_exclude(uid_t uid)
{
    return 0; /* Not supported */
}

static int sukisu_is_uid_should_umount(uid_t uid)
{
    return ksu_uid_should_umount(uid) ? 1 : 0;
}

static int sukisu_is_current_uid_manager(void)
{
    return is_manager();
}

static uid_t sukisu_get_manager_uid(void)
{
    return ksu_manager_appid;
}

static void sukisu_set_manager_uid(uid_t uid, int force)
{
    if (force || ksu_manager_appid == -1)
        ksu_manager_appid = uid;
}

/*
 * KernelPatch environment symbols that KPM modules reference as UND
 * (demo-hello: kpver / kf_strncat / compat_copy_to_user). The upstream
 * patch environment provides them; module form serves them from here.
 */
static int kpm_kpver = 5;

static char *kpm_kf_strncat(char *dest, const char *src, size_t count)
{
    return strncat(dest, src, count);
}

static int kpm_compat_copy_to_user(void __user *to, const void *from, int n)
{
    return copy_to_user(to, from, n) ? -EFAULT : n;
}

/*
 * KPM-safe kprobe wrappers: a KPM can't know struct kprobe's layout at
 * build time (it varies by kernel version), so we allocate + register
 * on its behalf and hand back an opaque handle.
 *
 * Usage inside a KPM:
 *     void *kh = kpm_kprobe_install("__arm64_sys_openat", pre_fn, post_fn);
 *     // pre_fn/post_fn signature: int (*)(void *kp, void *regs)
 *     // on exit:
 *     kpm_kprobe_remove(kh);
 */
typedef int  (*kpm_kprobe_pre_t)(void *kp, void *regs);
typedef void (*kpm_kprobe_post_t)(void *kp, void *regs, unsigned long flags);

/* Because our .ko can be built against 6.1.166 sources but loaded on a
 * 6.1.162 kernel (or the reverse), struct kprobe layouts can diverge,
 * and a tight kzalloc(sizeof(struct kprobe)) lets the kernel write past
 * our allocation and corrupt the slab — delayed-panic in rb_next from
 * a timer tick is the typical symptom.
 *
 * Reserve a very generous header for struct kprobe, so no matter which
 * kernel version actually consumes it, writes stay inside our buffer.
 * User callbacks live AFTER this zone so they can't be clobbered. */
#define KPM_KPROBE_ZONE 4096

struct kpm_kprobe_wrap {
    unsigned char kp_zone[KPM_KPROBE_ZONE];    /* struct kprobe lives here */
    kpm_kprobe_pre_t  user_pre;
    kpm_kprobe_post_t user_post;
    void *self;                                 /* self-ptr: used by dispatcher
                                                 * to find the wrapper from the
                                                 * struct kprobe pointer */
};

/* Global registry: one slot per simultaneously-installed probe. */
#define KPM_MAX_PROBES 16
static struct kpm_kprobe_wrap *kpm_probe_slots[KPM_MAX_PROBES];
static DEFINE_SPINLOCK(kpm_probe_lock);

static struct kpm_kprobe_wrap *kpm_probe_find_by_kp(struct kprobe *p)
{
    int i;
    unsigned long flags;
    struct kpm_kprobe_wrap *hit = NULL;
    spin_lock_irqsave(&kpm_probe_lock, flags);
    for (i = 0; i < KPM_MAX_PROBES; i++) {
        struct kpm_kprobe_wrap *w = kpm_probe_slots[i];
        if (w && (struct kprobe *)w->kp_zone == p) { hit = w; break; }
    }
    spin_unlock_irqrestore(&kpm_probe_lock, flags);
    return hit;
}

static unsigned long kpm_dispatch_hits = 0;

/* The kernel calls pre_handler through a KCFI-checked indirect call:
 * it reads the 4-byte type-hash word immediately before the target
 * function and compares to kprobe_pre_handler_t's expected hash.
 * If the dispatcher is marked __nocfi, clang omits the prefix, the
 * kernel reads garbage, mismatches, and takes the KCFI trap -> we see
 * "Undefined instruction, comm:our_lib" at a module address.
 *
 * Give the dispatcher proper KCFI metadata so kernel can call it. The
 * user_pre callback inside the KPM has no KCFI prefix (aarch64-elf-gcc
 * KPMs), so route that indirect call through a minimal __nocfi thunk
 * that suppresses the check at THAT call site only. */
static __nocfi int kpm_invoke_user_pre(kpm_kprobe_pre_t fn, void *a, void *b)
{
    return fn(a, b);
}

static __nocfi void kpm_invoke_user_post(kpm_kprobe_post_t fn, void *a, void *b, unsigned long f)
{
    fn(a, b, f);
}

static int kpm_kprobe_dispatch_pre(struct kprobe *p, struct pt_regs *regs)
{
    struct kpm_kprobe_wrap *w = kpm_probe_find_by_kp(p);
    kpm_dispatch_hits++;
    if (w && w->user_pre) return kpm_invoke_user_pre(w->user_pre, (void *)p, (void *)regs);
    return 0;
}

static void kpm_kprobe_dispatch_post(struct kprobe *p, struct pt_regs *regs, unsigned long flags)
{
    struct kpm_kprobe_wrap *w = kpm_probe_find_by_kp(p);
    if (w && w->user_post) kpm_invoke_user_post(w->user_post, (void *)p, (void *)regs, flags);
}

static __nocfi void *kpm_kprobe_install(const char *symbol, kpm_kprobe_pre_t pre, kpm_kprobe_post_t post)
{
    struct kpm_kprobe_wrap *w;
    struct kprobe *kp;
    int rc, i, slot = -1;
    unsigned long flags;

    if (!symbol || !pre) return NULL;
    w = kzalloc(sizeof(*w), GFP_KERNEL);
    if (!w) return NULL;

    kp = (struct kprobe *)w->kp_zone;    /* kernel writes stay inside kp_zone */
    kp->symbol_name = symbol;
    kp->pre_handler = kpm_kprobe_dispatch_pre;
    if (post) kp->post_handler = kpm_kprobe_dispatch_post;
    w->user_pre = pre;
    w->user_post = post;
    w->self = w;

    spin_lock_irqsave(&kpm_probe_lock, flags);
    for (i = 0; i < KPM_MAX_PROBES; i++) {
        if (!kpm_probe_slots[i]) { kpm_probe_slots[i] = w; slot = i; break; }
    }
    spin_unlock_irqrestore(&kpm_probe_lock, flags);
    if (slot < 0) {
        pr_err("kpm: kpm_kprobe_install(%s) no free slots\n", symbol);
        kfree(w);
        return NULL;
    }

    rc = register_kprobe(kp);
    if (rc) {
        pr_err("kpm: kpm_kprobe_install(%s) register_kprobe rc=%d\n", symbol, rc);
        spin_lock_irqsave(&kpm_probe_lock, flags);
        kpm_probe_slots[slot] = NULL;
        spin_unlock_irqrestore(&kpm_probe_lock, flags);
        kfree(w);
        return NULL;
    }
    pr_info("kpm: kpm_kprobe_install(%s) slot=%d ok\n", symbol, slot);
    return w;
}

/* Root-cause fix 2026-12-28:
 *
 * The previous implementation called unregister_kprobe() synchronously
 * from the ksud ioctl path. On a hot kprobe target (do_sys_openat2,
 * __arm64_sys_openat, anything hit by ksud's own syscalls),
 * unregister_kprobe() runs:
 *   1. synchronize_rcu_tasks()  — needs every task to context-switch
 *   2. stop_machine()           — needs every CPU at a safe parking point
 *   3. synchronize_rcu()        — needs every RCU reader to exit
 *
 * ksud is the task calling the ioctl. It is scheduled and inside a
 * syscall → it cannot context-switch voluntarily. Every openat it
 * issues enters the kprobe trap → acquires an RCU read section via the
 * dispatcher's find_by_kp. synchronize_rcu_tasks() therefore never
 * observes a quiescent transition for ksud, stop_machine() never
 * starts, workqueues on other CPUs starve (pstore showed
 * kbase_pm_gpu_poweroff_wait_wq and ufshcd_ungate_work pending for 50s),
 * and the RCU stall detector trips the kernel panic (reboot reason 0xbaba).
 *
 * Fix: don't unregister. The kprobe stays installed for the lifetime
 * of kpm_ksu1 (= next reboot). We just null the user callbacks on the
 * wrap and keep the slot allocated. The dispatcher (kpm_kprobe_dispatch_pre)
 * does `if (w && w->user_pre) kpm_invoke_user_pre(...)` — with
 * w->user_pre cleared, it returns 0 immediately. Per-fire cost when
 * no user is attached is ~10ns (find_by_kp walk + null check). This
 * is safe to call from any context: writing a pointer under the probe
 * lock is atomic and does not require RCU synchronization.
 *
 * Trade-off: `kpm unload` of a KPM that installed a kprobe cannot
 * reclaim that slot until reboot. KPM_MAX_PROBES caps total usage.
 * We never approach the cap in practice.
 */
static void kpm_kprobe_remove(void *handle)
{
    struct kpm_kprobe_wrap *w = handle;
    unsigned long flags;
    if (!w) return;
    spin_lock_irqsave(&kpm_probe_lock, flags);
    w->user_pre = NULL;
    w->user_post = NULL;
    spin_unlock_irqrestore(&kpm_probe_lock, flags);
    /* Deliberately NOT: unregister_kprobe, slot clear, kfree(w).
     * The wrap stays reachable via kpm_probe_slots[] so a late trap
     * sees a valid (w, w->user_pre==NULL) pair. kfree would let a
     * concurrent dispatcher see freed memory. */
}

/* Pull pt_regs register access into a helper so KPMs don't depend on the
 * pt_regs layout. On arm64 struct pt_regs starts with an inline union
 * whose first member is u64 regs[31]; that's offset 0 by ABI, so
 * casting to u64* and indexing by N gets the Nth register no matter
 * what the surrounding struct looks like. */
static unsigned long kpm_pt_regs_arg(void *regs, int n)
{
    unsigned long *r = regs;
    if (!r || n < 0 || n > 7) return 0;
    return r[n];
}

/* current task helper — reads sp_el0 directly; no struct access. */
static void *kpm_get_current_task(void)
{
    unsigned long sp_el0;
    asm("mrs %0, sp_el0" : "=r"(sp_el0));
    return (void *)sp_el0;
}

/* Fetch current task's comm (16-byte TASK_COMM_LEN string).
 * Resolve __get_task_comm via kallsyms at first call — avoids touching
 * task_struct->comm directly (which would require matching struct
 * offsets between our build-time kernel headers and the runtime
 * kernel; they diverge even within the same KMI patch-level stream).
 *
 * The kernel function signature is:
 *   char *__get_task_comm(char *buf, size_t buf_size, struct task_struct *tsk);
 * On arm64 size_t is 64-bit and lives in x1. If we pass an int 16, the
 * compiler puts 16 into w1 but the upper 32 bits of x1 are undefined,
 * and __get_task_comm sees a huge buf_size, strncpys past our 16-byte
 * caller buffer, smashes the stack and panics. Hard-cap to the real
 * TASK_COMM_LEN (16) and pass it through as size_t explicitly. */
#define KPM_TASK_COMM_LEN 16
static char *(*kpm_p_get_task_comm)(char *buf, unsigned long len, void *tsk) = NULL;

/* __nocfi disables CFI's type-signature check at indirect call sites in this
 * function. Required because kallsyms-resolved function pointers lose their
 * original type-hash at the raw-void*-to-funcptr cast, and CFI then kills us
 * (comm:our_lib PC:kpm_get_current_comm+0x74). */
static __nocfi void kpm_get_current_comm(char *out, int out_len)
{
    unsigned long sp_el0;
    unsigned long copy_len;
    if (!out || out_len <= 0) return;
    if (!kpm_p_get_task_comm) {
        kpm_p_get_task_comm = (void *)kallsyms_lookup_name("__get_task_comm");
        if (!kpm_p_get_task_comm) {
            out[0] = 0;
            return;
        }
    }
    copy_len = (unsigned long)out_len;
    if (copy_len > KPM_TASK_COMM_LEN) copy_len = KPM_TASK_COMM_LEN;
    asm("mrs %0, sp_el0" : "=r"(sp_el0));
    kpm_p_get_task_comm(out, copy_len, (void *)sp_el0);
    out[KPM_TASK_COMM_LEN - 1] = 0;
}

/* strncpy_from_user via kallsyms. Kernel signature:
 *   long strncpy_from_user(char *dst, const char __user *src, long count);
 * `long` is 64-bit on arm64 so no size-extension foot-gun here, but we
 * still cap defensively to avoid unbounded copies on wrong input. */
static long (*kpm_p_strncpy_from_user)(char *, const void __user *, long) = NULL;

static __nocfi long kpm_strncpy_from_user_safe(char *dst, const void __user *src, long max)
{
    if (!dst || !src || max <= 0) return -1;
    if (max > 4096) max = 4096;    /* safety cap */
    if (!kpm_p_strncpy_from_user) {
        kpm_p_strncpy_from_user = (void *)kallsyms_lookup_name("strncpy_from_user");
        if (!kpm_p_strncpy_from_user) return -1;
    }
    return kpm_p_strncpy_from_user(dst, src, max);
}

/* ===========================================================================
 * Luke-stack additions (2026-12-28 round 2): uid/gid, uprobe, fd->rdev.
 *
 * These unblock the Luke-style spoofer categories that pure kprobe-on-syscall
 * can't reach:
 *   - current uid/gid: needed to filter spoofs to only app uids (>=10000)
 *     so system services aren't affected.
 *   - uprobe: __system_property_get / AMediaDrm_getPropertyString /
 *     vkGetPhysicalDeviceProperties live in libc.so / libmediandk.so /
 *     vulkan.so — userspace functions. kprobe doesn't fire in userspace;
 *     uprobe does. Registers at (inode of library, function offset in file).
 *   - fd->rdev: ioctl filter on MediaDrm HAL, sensor HAL, socket ioctls
 *     need to know which device (char-dev major:minor) the fd references.
 * ======================================================================== */

/* -- current task uid/gid, read from struct cred via known kernel headers.
 *
 * __task_cred() is an rcu_dereference of task->real_cred. In a kprobe or
 * uprobe handler we are either in a syscall path (RCU read-locked by the
 * syscall entry) or in a trap context where RCU readers are implicitly
 * safe. We don't need to take an extra RCU read lock. The returned cred
 * pointer is valid for the duration of this call (next scheduler
 * preemption point would end the RCU section, but we return before that). */
static unsigned int kpm_current_uid(void)
{
    const struct cred *cred = __task_cred(current);
    return cred ? __kuid_val(cred->uid) : 0xffffffff;
}

static unsigned int kpm_current_gid(void)
{
    const struct cred *cred = __task_cred(current);
    return cred ? __kgid_val(cred->gid) : 0xffffffff;
}

/* -- fd -> rdev. Used to filter ioctl kprobes by which device the fd points
 *    at (e.g., /dev/mediadrm* has major 10 subdevice; /dev/sensor* varies).
 *    Returns 0 on failure so callers can early-exit. */
static unsigned int kpm_fd_to_rdev(int fd)
{
    struct fd f = fdget(fd);
    unsigned int dev = 0;
    if (!f.file) return 0;
    if (f.file->f_inode && S_ISCHR(f.file->f_inode->i_mode))
        dev = (unsigned int)f.file->f_inode->i_rdev;
    fdput(f);
    return dev;
}

/* -- uprobe infra: identical wrap/slot pattern to kprobes, so safe-remove
 *    and KCFI gotchas carry straight through.
 *
 * Why uprobe_register's same deadlock class as unregister_kprobe applies
 * here: uprobe_unregister() synchronizes via SRCU + delayed_uprobe_remove
 * work. On a hot symbol (__system_property_get fires tens of times per
 * app init), removing while traffic is in-flight queues a lot of pending
 * work; if ksud is the removing caller and ksud itself is triggering the
 * uprobe via its own libc calls (likely), same quiescence trap as
 * [[luke-stack-wiki::kpm_kprobe_remove]]. So we apply the same fix:
 * kpm_uprobe_remove nulls user_pre, never calls uprobe_unregister.
 */
struct kpm_uprobe_wrap {
    struct uprobe_consumer uc;      /* kernel-visible consumer */
    kpm_kprobe_pre_t user_pre;      /* KPM-provided handler */
    kpm_kprobe_post_t user_post;    /* ret-handler if non-null */
    struct inode *inode;            /* held via ihold() for wrap lifetime */
    loff_t offset;
    struct kpm_uprobe_wrap *self;
};

#define KPM_MAX_UPROBES 32
static struct kpm_uprobe_wrap *kpm_uprobe_slots[KPM_MAX_UPROBES];
static DEFINE_SPINLOCK(kpm_uprobe_lock);

static int kpm_uprobe_dispatch_handler(struct uprobe_consumer *uc,
                                        struct pt_regs *regs)
{
    struct kpm_uprobe_wrap *w = container_of(uc, struct kpm_uprobe_wrap, uc);
    if (w && w->user_pre)
        return kpm_invoke_user_pre(w->user_pre, (void *)uc, (void *)regs);
    return 0;
}

static int kpm_uprobe_dispatch_ret_handler(struct uprobe_consumer *uc,
                                            unsigned long func,
                                            struct pt_regs *regs)
{
    struct kpm_uprobe_wrap *w = container_of(uc, struct kpm_uprobe_wrap, uc);
    if (w && w->user_post)
        kpm_invoke_user_post(w->user_post, (void *)uc, (void *)regs, func);
    return 0;
}

static __nocfi void *kpm_uprobe_install(const char *lib_path,
                                         unsigned long offset,
                                         kpm_kprobe_pre_t pre,
                                         kpm_kprobe_post_t post)
{
    struct kpm_uprobe_wrap *w;
    struct path p;
    struct inode *inode;
    int rc, i, slot = -1;
    unsigned long flags;

    if (!lib_path || !pre) return NULL;

    rc = kern_path(lib_path, LOOKUP_FOLLOW, &p);
    if (rc) {
        pr_err("kpm: kpm_uprobe_install(%s) kern_path rc=%d\n", lib_path, rc);
        return NULL;
    }
    inode = d_backing_inode(p.dentry);
    if (!inode) {
        pr_err("kpm: kpm_uprobe_install(%s) no backing inode\n", lib_path);
        path_put(&p);
        return NULL;
    }
    ihold(inode);
    path_put(&p);

    w = kzalloc(sizeof(*w), GFP_KERNEL);
    if (!w) { iput(inode); return NULL; }

    w->uc.handler = kpm_uprobe_dispatch_handler;
    if (post) w->uc.ret_handler = kpm_uprobe_dispatch_ret_handler;
    w->user_pre = pre;
    w->user_post = post;
    w->inode = inode;
    w->offset = offset;
    w->self = w;

    spin_lock_irqsave(&kpm_uprobe_lock, flags);
    for (i = 0; i < KPM_MAX_UPROBES; i++) {
        if (!kpm_uprobe_slots[i]) { kpm_uprobe_slots[i] = w; slot = i; break; }
    }
    spin_unlock_irqrestore(&kpm_uprobe_lock, flags);
    if (slot < 0) {
        pr_err("kpm: kpm_uprobe_install(%s) no free slots\n", lib_path);
        iput(inode); kfree(w);
        return NULL;
    }

    rc = uprobe_register(inode, offset, &w->uc);
    if (rc) {
        pr_err("kpm: uprobe_register(%s+0x%lx) rc=%d\n",
               lib_path, offset, rc);
        spin_lock_irqsave(&kpm_uprobe_lock, flags);
        kpm_uprobe_slots[slot] = NULL;
        spin_unlock_irqrestore(&kpm_uprobe_lock, flags);
        iput(inode); kfree(w);
        return NULL;
    }
    pr_info("kpm: kpm_uprobe_install(%s+0x%lx) slot=%d ok\n",
            lib_path, offset, slot);
    return w;
}

/* Same safe-remove pattern as kpm_kprobe_remove: null the user callbacks,
 * leave the uprobe registered. Removing a hot uprobe from ksud context
 * would deadlock on the same uprobe-SRCU/quiescence class as kprobes.
 * The wrap stays reachable so late uprobe hits see a valid (w, NULL) pair
 * and return 0. inode ref is kept for the KPM module's lifetime. */
static void kpm_uprobe_remove(void *handle)
{
    struct kpm_uprobe_wrap *w = handle;
    unsigned long flags;
    if (!w) return;
    spin_lock_irqsave(&kpm_uprobe_lock, flags);
    w->user_pre = NULL;
    w->user_post = NULL;
    spin_unlock_irqrestore(&kpm_uprobe_lock, flags);
    /* Deliberately NOT: uprobe_unregister, iput(inode), kfree(w). */
}

struct CompactAddressSymbol {
    const char *symbol_name;
    void *addr;
};

unsigned long sukisu_compact_find_symbol(const char *name);

static struct CompactAddressSymbol address_symbol[] = {
    { "kallsyms_lookup_name", &kallsyms_lookup_name },
    { "compact_find_symbol", &sukisu_compact_find_symbol },
    { "is_run_in_sukisu_ultra", (void *)1 },
    { "is_su_allow_uid", &sukisu_is_su_allow_uid },
    { "get_ap_mod_exclude", &sukisu_get_ap_mod_exclude },
    { "is_uid_should_umount", &sukisu_is_uid_should_umount },
    { "is_current_uid_manager", &sukisu_is_current_uid_manager },
    { "get_manager_uid", &sukisu_get_manager_uid },
    { "sukisu_set_manager_uid", &sukisu_set_manager_uid },
    { "kpver", &kpm_kpver },
    { "kf_strncat", &kpm_kf_strncat },
    { "compat_copy_to_user", &kpm_compat_copy_to_user },
    /* Luke-stack additions: KPM-safe kernel helpers (kprobes, current task) */
    { "kpm_kprobe_install", &kpm_kprobe_install },
    { "kpm_kprobe_remove", &kpm_kprobe_remove },
    { "kpm_pt_regs_arg", &kpm_pt_regs_arg },
    { "kpm_get_current_task", &kpm_get_current_task },
    { "kpm_get_current_comm", &kpm_get_current_comm },
    { "kpm_strncpy_from_user_safe", &kpm_strncpy_from_user_safe },
    /* Luke-stack round 2 (2026-12-28): uid/gid, uprobe, fd->rdev */
    { "kpm_current_uid", &kpm_current_uid },
    { "kpm_current_gid", &kpm_current_gid },
    { "kpm_fd_to_rdev", &kpm_fd_to_rdev },
    { "kpm_uprobe_install", &kpm_uprobe_install },
    { "kpm_uprobe_remove", &kpm_uprobe_remove }
};

unsigned long sukisu_compact_find_symbol(const char *name)
{
    int i;
    unsigned long addr;

    for (i = 0;
         i < (sizeof(address_symbol) / sizeof(struct CompactAddressSymbol));
         i++) {
        struct CompactAddressSymbol *symbol = &address_symbol[i];

        if (strcmp(name, symbol->symbol_name) == 0)
            return (unsigned long)symbol->addr;
    }

    addr = find_kernel_symbol_exact(name);
    if (addr)
        return addr;

    return 0;
}
// EXPORT_SYMBOL(sukisu_compact_find_symbol);
