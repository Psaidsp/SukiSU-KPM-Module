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

struct kpm_kprobe_wrap {
    struct kprobe kp;
    kpm_kprobe_pre_t  user_pre;
    kpm_kprobe_post_t user_post;
};

static int kpm_kprobe_dispatch_pre(struct kprobe *p, struct pt_regs *regs)
{
    struct kpm_kprobe_wrap *w = container_of(p, struct kpm_kprobe_wrap, kp);
    if (w->user_pre) return w->user_pre((void *)p, (void *)regs);
    return 0;
}

static void kpm_kprobe_dispatch_post(struct kprobe *p, struct pt_regs *regs, unsigned long flags)
{
    struct kpm_kprobe_wrap *w = container_of(p, struct kpm_kprobe_wrap, kp);
    if (w->user_post) w->user_post((void *)p, (void *)regs, flags);
}

static void *kpm_kprobe_install(const char *symbol, kpm_kprobe_pre_t pre, kpm_kprobe_post_t post)
{
    struct kpm_kprobe_wrap *w;
    int rc;
    if (!symbol || !pre) return NULL;
    w = kzalloc(sizeof(*w), GFP_KERNEL);
    if (!w) return NULL;
    w->kp.symbol_name = symbol;
    w->kp.pre_handler = kpm_kprobe_dispatch_pre;
    if (post) w->kp.post_handler = kpm_kprobe_dispatch_post;
    w->user_pre = pre;
    w->user_post = post;
    rc = register_kprobe(&w->kp);
    if (rc) {
        pr_err("kpm: kpm_kprobe_install(%s) failed rc=%d\n", symbol, rc);
        kfree(w);
        return NULL;
    }
    pr_info("kpm: kpm_kprobe_install(%s) ok\n", symbol);
    return w;
}

static void kpm_kprobe_remove(void *handle)
{
    struct kpm_kprobe_wrap *w = handle;
    if (!w) return;
    unregister_kprobe(&w->kp);
    kfree(w);
}

/* Pull pt_regs register access into a helper so KPMs don't depend on the
 * pt_regs layout. On arm64 the first N syscall args live in regs->regs[0..N]. */
static unsigned long kpm_pt_regs_arg(void *regs, int n)
{
    struct pt_regs *r = regs;
    if (n < 0 || n > 7) return 0;
    return r->regs[n];
}

/* current task helper — avoids each KPM reading sp_el0 in inline asm. */
static void *kpm_get_current_task(void)
{
    return (void *)current;
}

/* Fetch current task's comm (16-byte TASK_COMM_LEN string). */
static void kpm_get_current_comm(char *out, int out_len)
{
    if (!out || out_len <= 0) return;
    strncpy(out, current->comm, out_len);
    if (out_len > 0) out[out_len - 1] = 0;
}

static long kpm_strncpy_from_user_safe(char *dst, const void __user *src, long max)
{
    return strncpy_from_user(dst, src, max);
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
    { "kpm_strncpy_from_user_safe", &kpm_strncpy_from_user_safe }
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
