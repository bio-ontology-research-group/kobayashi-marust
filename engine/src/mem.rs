//! Process-level allocator hints shared by the supervisor, the in-process
//! classifiers, and the worker binaries.
//!
//! glibc's malloc keeps freed chunks resident. The main arena returns memory
//! to the kernel only when its top chunk exceeds the trim threshold, and that
//! threshold grows dynamically once a large buffer has been freed, so parse
//! trees, normalisation intermediates, and wire buffers usually stay resident
//! after they are dropped. Every worker thread's arena additionally retains
//! the largest state that thread ever built. The ORE harness measures resident
//! set size (sampled over the whole process tree and maxed with the direct
//! child's high-water mark), not live bytes, so garbage from one finished phase
//! stays inside the measured peak of the next one.
//!
//! [`release_transient_heap`] makes the resident set track live data again at
//! a phase boundary. It never touches a live allocation, changes no reasoner
//! state, and is a no-op outside glibc. `KM_HEAP_TRIM=1` enables the calls on
//! measured routes; `KM_NO_HEAP_TRIM=1` remains a diagnostic override.

use std::ffi::OsStr;
fn switched_on(value: Option<&OsStr>) -> bool {
    matches!(value.and_then(OsStr::to_str), Some(value) if !value.is_empty() && value != "0")
}

fn heap_trim_enabled() -> bool {
    switched_on(std::env::var_os("KM_HEAP_TRIM").as_deref())
        && !switched_on(std::env::var_os("KM_NO_HEAP_TRIM").as_deref())
}

/// Return every free page of every malloc arena to the kernel.
///
/// This is `malloc_trim(0)` on glibc: free chunks inside each heap are
/// released with `madvise(MADV_DONTNEED)` and each heap top is shrunk. Live
/// allocations are untouched, so this is invisible to every reasoner; only the
/// resident-set accounting of pages that nobody reads any more changes.
#[inline]
pub fn release_transient_heap() {
    release_before_worker_wait();
}

/// Return freed pages to the kernel before the supervisor idles on a worker
/// (E5). Unlike [`release_transient_heap`] this is not gated: the
/// supervisor's resident set counts beside the worker's for the worker's
/// whole lifetime, and one trim per worker start costs microseconds. glibc
/// `malloc_trim(0)`; mimalloc `mi_collect(true)`. Live allocations are
/// untouched.
#[inline]
pub fn release_before_worker_wait() {
    if switched_on(std::env::var_os("KM_NO_HEAP_TRIM").as_deref()) {
        return;
    }
    #[cfg(all(target_os = "linux", target_env = "gnu", not(feature = "mimalloc")))]
    unsafe {
        libc::malloc_trim(0);
    }
    #[cfg(feature = "mimalloc")]
    {
        extern "C" {
            fn mi_collect(force: bool);
        }
        unsafe { mi_collect(true) };
    }
}

/// The `r-x` mapping of this program's own code: the mapping in
/// `/proc/self/maps` that contains this function. Read once.
#[cfg(target_os = "linux")]
fn own_code_mapping() -> Option<(usize, usize)> {
    static RANGE: std::sync::OnceLock<Option<(usize, usize)>> = std::sync::OnceLock::new();
    *RANGE.get_or_init(|| {
        let here = own_code_mapping as fn() -> Option<(usize, usize)> as usize;
        let maps = std::fs::read_to_string("/proc/self/maps").ok()?;
        maps.lines().find_map(|line| {
            let mut fields = line.split_whitespace();
            let (start, end) = fields.next()?.split_once('-')?;
            let perms = fields.next()?;
            let (start, end) = (usize::from_str_radix(start, 16).ok()?, usize::from_str_radix(end, 16).ok()?);
            // Only a read-only, executable, private file mapping: its pages
            // are never written, so the file always holds their contents.
            (start <= here && here < end && perms == "r-xp").then_some((start, end))
        })
    })
}

/// Opt-in switch for [`release_code_pages`]: `KM_CODE_RELEASE=1`.
fn code_release_enabled() -> bool {
    switched_on(std::env::var_os("KM_CODE_RELEASE").as_deref())
}

/// Opt-in (`KM_CODE_RELEASE=1`; off by default): unmap the resident pages of
/// this program's code before the supervisor starts a worker and waits.
///
/// What it does: the code is a private, read-only mapping of the `km` file.
/// `madvise(MADV_DONTNEED)` drops the supervisor's page-table entries for it;
/// the pages stay in the page cache, and code the supervisor runs later is
/// mapped again on first use (a minor fault). No data mapping is touched, so
/// no state changes.
///
/// What it does not do: it frees almost no physical memory. The worker runs
/// the same binary and maps many of the same cached pages, and the dropped
/// pages stay cached. Its main effect is on a process-tree RSS sum, which
/// counts shared code pages once per process (10 to 11 MiB of the
/// supervisor's 12 MiB on small inputs). It is off by default so that a
/// reported memory figure does not rest on that accounting effect.
/// Linux only.
pub fn release_code_pages() {
    #[cfg(target_os = "linux")]
    {
        if !code_release_enabled() {
            return;
        }
        if let Some((start, end)) = own_code_mapping() {
            unsafe {
                libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_DONTNEED);
            }
        }
    }
}

/// Resident set size of this process in KiB, read from `/proc/self/statm`
/// field 2 (resident pages × OS page size / 1024). Returns `None` outside
/// Linux or if `/proc/self/statm` is unreadable.
pub(crate) fn current_rss_kib() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        static PAGE_KIB: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
        let page_kib = *PAGE_KIB.get_or_init(|| {
            let bytes = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
            if bytes > 0 {
                (bytes as u64 / 1024).max(1)
            } else {
                4
            }
        });
        let statm = std::fs::read_to_string("/proc/self/statm").ok()?;
        let resident_pages: u64 = statm.split_whitespace().nth(1)?.parse().ok()?;
        Some(resident_pages.saturating_mul(page_kib))
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

/// The memory this process may use, in bytes: the physical memory, or the
/// limit of its control group (v2 `memory.max`, v1 `memory.limit_in_bytes`,
/// on the group or one above it) when that is less.
pub(crate) fn usable_memory_bytes() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        use std::path::Path;
        let meminfo = std::fs::read_to_string("/proc/meminfo").ok()?;
        let total_kib: u64 = meminfo
            .lines()
            .find_map(|line| line.strip_prefix("MemTotal:"))?
            .split_whitespace()
            .next()?
            .parse()
            .ok()?;
        let mut usable = total_kib.saturating_mul(1024);
        let groups = std::fs::read_to_string("/proc/self/cgroup").unwrap_or_default();
        for line in groups.lines() {
            let mut fields = line.splitn(3, ':');
            let (Some(_), Some(controllers), Some(group)) =
                (fields.next(), fields.next(), fields.next())
            else {
                continue;
            };
            let (root, file) = match controllers {
                "" => ("/sys/fs/cgroup", "memory.max"),
                c if c.split(',').any(|c| c == "memory") => {
                    ("/sys/fs/cgroup/memory", "memory.limit_in_bytes")
                }
                _ => continue,
            };
            let mut dir = Path::new(root).join(group.trim_start_matches('/'));
            while dir.starts_with(root) {
                let limit = std::fs::read_to_string(dir.join(file))
                    .ok()
                    .and_then(|s| s.trim().parse::<u64>().ok());
                usable = usable.min(limit.unwrap_or(u64::MAX));
                if !dir.pop() {
                    break;
                }
            }
        }
        Some(usable)
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

/// Default memory budget for a single cardinality expansion (clausal
/// normalization or completion distinct-successor materialization) when no
/// tighter process memory limit is in force: 6.5 GiB (6,656 MiB), keeping
/// peak process RSS safely below 8 GiB while allowing every expansion that
/// fits within 8 GiB.
pub const DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES: u64 = 6_656 * 1024 * 1024;

/// Tightest explicit or physical memory limit applicable to this process, in
/// bytes: minimum of `RLIMIT_AS`, `RLIMIT_DATA`, cgroup `memory.max` /
/// `memory.limit_in_bytes`, and host `MemTotal`.
pub fn process_memory_limit_bytes() -> Option<u64> {
    let mut limit = usable_memory_bytes();
    #[cfg(unix)]
    {
        for resource in [libc::RLIMIT_AS, libc::RLIMIT_DATA] {
            let mut rl = libc::rlimit {
                rlim_cur: 0,
                rlim_max: 0,
            };
            if unsafe { libc::getrlimit(resource, &mut rl) } == 0
                && rl.rlim_cur != libc::RLIM_INFINITY
                && rl.rlim_cur > 0
            {
                let cur = rl.rlim_cur as u64;
                limit = Some(limit.map_or(cur, |prev| prev.min(cur)));
            }
        }
    }
    limit
}

/// Memory budget in bytes for pre-allocation expansion guards.
///
/// Honors `KM_EXPANSION_BUDGET_MB` when explicitly set to a positive integer;
/// otherwise takes 70% of [`process_memory_limit_bytes`] (leaving headroom for
/// allocator growth, stack, code, and sibling structures), capped at
/// [`DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES`].
pub fn expansion_memory_budget_bytes() -> u64 {
    static BUDGET: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *BUDGET.get_or_init(|| {
        if let Some(mb) = std::env::var("KM_EXPANSION_BUDGET_MB")
            .ok()
            .and_then(|v| v.trim().parse::<u64>().ok())
            .filter(|&v| v > 0)
        {
            return mb.saturating_mul(1024 * 1024);
        }
        match process_memory_limit_bytes() {
            Some(limit) => (limit.saturating_mul(7) / 10).min(DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES),
            None => DEFAULT_EXPANSION_MEMORY_BUDGET_BYTES,
        }
    })
}

/// Ceiling megabytes (MiB) for human-readable budget/estimate messages.
#[inline]
pub fn bytes_to_mib_ceil(bytes: u64) -> u64 {
    bytes.div_ceil(1024 * 1024)
}

/// Turn transparent huge pages off for this process and every process it
/// starts (E4). With THP `always`, mimalloc's sparse 64 KiB pages each pull
/// in a 2 MiB huge page and every km process carries 20 to 30 MiB of extra
/// resident memory (docs/V1.7.0-P1-MEMORY.md). The flag is inherited across
/// fork and exec. `KM_KEEP_THP=1` keeps the system setting (measurement).
/// Linux only; a no-op elsewhere. Allocation hint only: no answer depends on
/// it.
pub fn disable_transparent_huge_pages() {
    #[cfg(target_os = "linux")]
    {
        if switched_on(std::env::var_os("KM_KEEP_THP").as_deref()) {
            return;
        }
        unsafe {
            libc::prctl(libc::PR_SET_THP_DISABLE, 1, 0, 0, 0);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{release_transient_heap, switched_on};
    use std::ffi::OsStr;

    #[test]
    fn heap_trim_requires_an_explicit_nonzero_switch() {
        let _test_env = crate::test_env::write();
        assert!(!switched_on(None));
        assert!(!switched_on(Some(OsStr::new(""))));
        assert!(!switched_on(Some(OsStr::new("0"))));
        assert!(switched_on(Some(OsStr::new("1"))));
        assert!(switched_on(Some(OsStr::new("yes"))));
    }

    #[test]
    fn releasing_the_heap_preserves_live_allocations() {
        let _test_env = crate::test_env::write();
        // A trim must only affect freed pages: live data survives byte for byte.
        let live: Vec<Vec<u8>> = (0..64u8).map(|i| vec![i; 64 << 10]).collect();
        let garbage: Vec<Vec<u8>> = (0..64u8).map(|i| vec![i; 256 << 10]).collect();
        drop(garbage);
        release_transient_heap();
        for (i, block) in live.iter().enumerate() {
            assert!(block.iter().all(|&b| b as usize == i));
        }
        release_transient_heap();
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn released_code_pages_fault_back_in() {
        let _test_env = crate::test_env::write();
        let previous = std::env::var_os("KM_CODE_RELEASE");
        // Off by default.
        std::env::remove_var("KM_CODE_RELEASE");
        assert!(!super::code_release_enabled());
        std::env::set_var("KM_CODE_RELEASE", "0");
        assert!(!super::code_release_enabled());
        std::env::set_var("KM_CODE_RELEASE", "1");
        assert!(super::code_release_enabled());
        let (start, end) = super::own_code_mapping().expect("km code mapping");
        assert!(start < end);
        fn work(n: u64) -> u64 {
            (0..n).fold(0u64, |acc, x| acc.wrapping_mul(31).wrapping_add(x))
        }
        let before = work(std::hint::black_box(10_000));
        super::release_code_pages();
        // Code runs again after its pages were dropped, with the same result.
        assert_eq!(work(std::hint::black_box(10_000)), before);
        let live: Vec<u8> = vec![7; 1 << 20];
        super::release_code_pages();
        assert!(live.iter().all(|&b| b == 7));
        match previous {
            Some(value) => std::env::set_var("KM_CODE_RELEASE", value),
            None => std::env::remove_var("KM_CODE_RELEASE"),
        }
    }
}
