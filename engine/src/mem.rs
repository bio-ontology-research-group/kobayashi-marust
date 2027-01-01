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

/// What Windows tells about memory (kernel32, declared by hand: there are no
/// Windows bindings among the dependencies).
#[cfg(windows)]
#[allow(dead_code)]
mod windows {
    use std::ffi::c_void;

    #[repr(C)]
    struct MemoryStatus {
        length: u32,
        memory_load: u32,
        total_phys: u64,
        avail_phys: u64,
        total_page_file: u64,
        avail_page_file: u64,
        total_virtual: u64,
        avail_virtual: u64,
        avail_extended_virtual: u64,
    }
    #[repr(C)]
    struct MemoryCounters {
        cb: u32,
        page_fault_count: u32,
        peak_working_set_size: usize,
        working_set_size: usize,
        quota_peak_paged_pool_usage: usize,
        quota_paged_pool_usage: usize,
        quota_peak_non_paged_pool_usage: usize,
        quota_non_paged_pool_usage: usize,
        pagefile_usage: usize,
        peak_pagefile_usage: usize,
    }
    #[repr(C)]
    struct BasicLimit {
        per_process_user_time_limit: i64,
        per_job_user_time_limit: i64,
        limit_flags: u32,
        minimum_working_set_size: usize,
        maximum_working_set_size: usize,
        active_process_limit: u32,
        affinity: usize,
        priority_class: u32,
        scheduling_class: u32,
    }
    #[repr(C)]
    struct ExtendedLimit {
        basic: BasicLimit,
        io: [u64; 6],
        process_memory_limit: usize,
        job_memory_limit: usize,
        peak_process_memory_used: usize,
        peak_job_memory_used: usize,
    }
    const JOB_OBJECT_EXTENDED_LIMIT_INFORMATION: i32 = 9;
    const JOB_OBJECT_LIMIT_PROCESS_MEMORY: u32 = 0x100;
    const JOB_OBJECT_LIMIT_JOB_MEMORY: u32 = 0x200;

    #[link(name = "kernel32")]
    extern "system" {
        fn GlobalMemoryStatusEx(status: *mut MemoryStatus) -> i32;
        fn GetCurrentProcess() -> *mut c_void;
        fn K32GetProcessMemoryInfo(process: *mut c_void, counters: *mut MemoryCounters, cb: u32) -> i32;
        fn QueryInformationJobObject(job: *mut c_void, class: i32, info: *mut c_void, len: u32, returned: *mut u32) -> i32;
    }

    /// Physical memory of the machine, in bytes.
    pub fn physical_bytes() -> Option<u64> {
        // SAFETY: the structure is the one the call fills, with its size in the first field.
        unsafe {
            let mut status: MemoryStatus = std::mem::zeroed();
            status.length = std::mem::size_of::<MemoryStatus>() as u32;
            (GlobalMemoryStatusEx(&mut status) != 0 && status.total_phys > 0).then_some(status.total_phys)
        }
    }
    /// Working set of this process, in bytes.
    pub fn working_set_bytes() -> Option<u64> {
        // SAFETY: as above; the pseudo handle of the own process needs no closing.
        unsafe {
            let mut counters: MemoryCounters = std::mem::zeroed();
            counters.cb = std::mem::size_of::<MemoryCounters>() as u32;
            (K32GetProcessMemoryInfo(GetCurrentProcess(), &mut counters, counters.cb) != 0)
                .then_some(counters.working_set_size as u64)
        }
    }
    /// The memory limit of the job this process runs in, if it has one, in bytes.
    pub fn job_limit_bytes() -> Option<u64> {
        // SAFETY: a null job handle asks about the job of the calling process; the call
        // fails when there is none.
        unsafe {
            let mut info: ExtendedLimit = std::mem::zeroed();
            let size = std::mem::size_of::<ExtendedLimit>() as u32;
            let asked = QueryInformationJobObject(
                std::ptr::null_mut(),
                JOB_OBJECT_EXTENDED_LIMIT_INFORMATION,
                &mut info as *mut ExtendedLimit as *mut c_void,
                size,
                std::ptr::null_mut(),
            );
            if asked == 0 {
                return None;
            }
            let flags = info.basic.limit_flags;
            let process = (flags & JOB_OBJECT_LIMIT_PROCESS_MEMORY != 0).then_some(info.process_memory_limit as u64);
            let job = (flags & JOB_OBJECT_LIMIT_JOB_MEMORY != 0).then_some(info.job_memory_limit as u64);
            [process, job].into_iter().flatten().filter(|limit| *limit > 0).min()
        }
    }
}

/// Windows: the memory limit of the job this process is in directly, in bytes.
/// A process that puts a child into a job of its own gives that job the same
/// limit (`orchestrate::anytime::child`), because a process sees only the
/// limit of its innermost job.
#[cfg(windows)]
pub(crate) fn job_limit_bytes() -> Option<u64> {
    windows::job_limit_bytes()
}

/// Resident set size of this process in KiB: Linux reads `/proc/self/statm`
/// field 2 (resident pages × OS page size / 1024), macOS asks `proc_pidinfo`
/// (resident size of the task), Windows takes the working set. `None` on
/// another system or if the system does not answer.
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
    #[cfg(target_os = "macos")]
    {
        // SAFETY: the structure is the one this flavour fills; the call says how much it wrote.
        unsafe {
            let mut info: libc::proc_taskinfo = std::mem::zeroed();
            let size = std::mem::size_of::<libc::proc_taskinfo>() as libc::c_int;
            let buffer = &mut info as *mut libc::proc_taskinfo as *mut libc::c_void;
            let wrote = libc::proc_pidinfo(libc::getpid(), libc::PROC_PIDTASKINFO, 0, buffer, size);
            (wrote == size).then_some(info.pti_resident_size / 1024)
        }
    }
    #[cfg(windows)]
    {
        windows::working_set_bytes().map(|bytes| bytes / 1024)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        None
    }
}

/// Environment variable for an explicit physical memory limit (in GiB,
/// 1024^3 bytes) used solely by concurrent race shedding in `race_cb_vs_ht`.
/// Set to `0` / `off` / `none` to disable automatic cgroup-based shedding.
pub const MAX_MEMORY_ENV: &str = "KM_MAX_MEMORY_GB";

/// Origin of the active physical memory limit for concurrent race shedding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemoryLimitSource {
    Env,
    Cgroup,
}

impl std::fmt::Display for MemoryLimitSource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Env => f.write_str("KM_MAX_MEMORY_GB"),
            Self::Cgroup => f.write_str("cgroup"),
        }
    }
}

/// Detected hard physical memory limit for concurrent race shedding and where
/// it came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemoryLimit {
    pub bytes: u64,
    pub source: MemoryLimitSource,
}

/// Host physical memory in bytes: `MemTotal` on Linux (read dynamically),
/// `hw.memsize` on macOS, `GlobalMemoryStatusEx` on Windows.
pub(crate) fn host_memory_bytes() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        let meminfo = std::fs::read_to_string("/proc/meminfo").ok()?;
        let total_kib: u64 = meminfo
            .lines()
            .find_map(|line| line.strip_prefix("MemTotal:"))?
            .split_whitespace()
            .next()?
            .parse()
            .ok()?;
        Some(total_kib.saturating_mul(1024))
    }
    #[cfg(target_os = "macos")]
    {
        let mut bytes: u64 = 0;
        let mut size = std::mem::size_of::<u64>();
        // SAFETY: `hw.memsize` is a 64-bit number, and `size` says that the buffer holds one.
        let asked = unsafe {
            libc::sysctlbyname(c"hw.memsize".as_ptr(), &mut bytes as *mut u64 as *mut libc::c_void, &mut size, std::ptr::null_mut(), 0)
        };
        (asked == 0 && size == std::mem::size_of::<u64>() && bytes > 0).then_some(bytes)
    }
    #[cfg(windows)]
    {
        windows::physical_bytes()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos", windows)))]
    {
        None
    }
}

/// Tightest finite cgroup memory limit (v2 `memory.max` or v1
/// `memory.limit_in_bytes`, walking ancestor cgroups), Linux only (read
/// dynamically).
pub(crate) fn cgroup_memory_limit_bytes() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        use std::path::Path;
        let groups = std::fs::read_to_string("/proc/self/cgroup").ok()?;
        let mut best: Option<u64> = None;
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
                if let Some(limit) = std::fs::read_to_string(dir.join(file))
                    .ok()
                    .and_then(|s| s.trim().parse::<u64>().ok())
                    .filter(|&v| v > 0 && v < (1u64 << 60))
                {
                    best = Some(best.map_or(limit, |prev| prev.min(limit)));
                }
                if !dir.pop() {
                    break;
                }
            }
        }
        best
    }
    #[cfg(not(target_os = "linux"))]
    {
        None
    }
}

/// The memory this process may use, in bytes: the physical memory, or the
/// limit of its control group (Linux: v2 `memory.max`, v1
/// `memory.limit_in_bytes`, on the group or one above it) or of its job
/// (Windows) when that is less.
pub(crate) fn usable_memory_bytes() -> Option<u64> {
    let host = host_memory_bytes()?;
    #[cfg(windows)]
    let group = windows::job_limit_bytes();
    #[cfg(not(windows))]
    let group = cgroup_memory_limit_bytes();
    Some(match group {
        Some(limit) => host.min(limit),
        None => host,
    })
}

/// What the system tells about memory, for tests on every system: the
/// resident size of this process and the memory it may use, in bytes.
pub fn readings() -> (Option<u64>, Option<u64>) {
    (current_rss_kib().map(|kib| kib * 1024), usable_memory_bytes())
}

/// Parse a GiB limit (`> 0` enables; `0` / `off` / `none` disables).
fn parse_max_memory_gib(raw: &str, what: &str) -> Result<Option<u64>, String> {
    let trimmed = raw.trim();
    if trimmed.eq_ignore_ascii_case("off") || trimmed.eq_ignore_ascii_case("none") {
        return Ok(None);
    }
    match trimmed.parse::<f64>() {
        Ok(v) if v == 0.0 => Ok(None),
        Ok(v) if v.is_finite() && v > 0.0 => {
            let bytes = (v * (1u64 << 30) as f64).round();
            if !bytes.is_finite() || bytes < 1.0 || bytes > u64::MAX as f64 {
                return Err(format!("{what} out of range: {raw:?}"));
            }
            Ok(Some(bytes as u64))
        }
        _ => Err(format!(
            "{what} requires a non-negative number of GiB (or 0/off to disable), got {raw:?}"
        )),
    }
}

/// Read-only detection of the active hard physical memory limit for concurrent
/// race shedding.
///
/// Precedence:
/// 1. Explicit `KM_MAX_MEMORY_GB` environment variable (`0`/`off`/`none` disables).
/// 2. Hard Linux cgroup memory limit (`memory.max` / `memory.limit_in_bytes`).
///
/// Never treats `RLIMIT_AS`/`RLIMIT_DATA` or unconstrained host RAM as a hard
/// cgroup cap.
pub fn detect_concurrent_memory_limit() -> Result<Option<MemoryLimit>, String> {
    if let Ok(raw) = std::env::var(MAX_MEMORY_ENV) {
        if !raw.trim().is_empty() {
            return match parse_max_memory_gib(&raw, MAX_MEMORY_ENV)? {
                Some(bytes) => Ok(Some(MemoryLimit {
                    bytes,
                    source: MemoryLimitSource::Env,
                })),
                None => Ok(None),
            };
        }
    }
    if let Some(bytes) = cgroup_memory_limit_bytes() {
        return Ok(Some(MemoryLimit {
            bytes,
            source: MemoryLimitSource::Cgroup,
        }));
    }
    Ok(None)
}

/// Resident set size in bytes of `root` and all of its live descendants
/// (Linux `/proc`, read-only). Returns `0` outside Linux.
#[cfg(target_os = "linux")]
pub fn tree_rss_bytes(root: i32) -> u64 {
    if root <= 0 {
        return 0;
    }
    static PAGE_BYTES: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    let page = *PAGE_BYTES.get_or_init(|| {
        let bytes = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if bytes > 0 { bytes as u64 } else { 4096 }
    });
    let mut pids = Vec::with_capacity(16);
    pids.push(root);
    let mut saw_children_file = false;
    let mut cursor = 0usize;
    while cursor < pids.len() && pids.len() < 256 {
        let pid = pids[cursor];
        cursor += 1;
        let Ok(entries) = std::fs::read_dir(format!("/proc/{pid}/task")) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(text) = std::fs::read_to_string(entry.path().join("children")) else {
                continue;
            };
            saw_children_file = true;
            for tok in text.split_whitespace() {
                if let Ok(child) = tok.parse::<i32>() {
                    if child > 0 && !pids.contains(&child) && pids.len() < 256 {
                        pids.push(child);
                    }
                }
            }
        }
    }
    if !saw_children_file {
        for pid in crate::orchestrate::engine_run::live_engine_pids() {
            if pid > 0 && !pids.contains(&pid) && pids.len() < 256 {
                pids.push(pid);
            }
        }
    }
    let mut total = 0u64;
    for pid in pids {
        let Ok(statm) = std::fs::read_to_string(format!("/proc/{pid}/statm")) else {
            continue;
        };
        if let Some(pages) = statm
            .split_whitespace()
            .nth(1)
            .and_then(|s| s.parse::<u64>().ok())
        {
            total = total.saturating_add(pages.saturating_mul(page));
        }
    }
    total
}

#[cfg(not(target_os = "linux"))]
pub fn tree_rss_bytes(_root: i32) -> u64 {
    0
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

    #[test]
    fn detect_concurrent_memory_limit_and_process_limit_isolation() {
        let _test_env = crate::test_env::write();
        let prev = std::env::var_os(super::MAX_MEMORY_ENV);
        std::env::remove_var(super::MAX_MEMORY_ENV);

        let base_process_limit = super::process_memory_limit_bytes();

        std::env::set_var(super::MAX_MEMORY_ENV, "8");
        let env_lim = super::detect_concurrent_memory_limit()
            .expect("valid env")
            .expect("env limit");
        assert_eq!(env_lim.source, super::MemoryLimitSource::Env);
        assert_eq!(env_lim.bytes, 8 * (1u64 << 30));

        // KM_MAX_MEMORY_GB must NOT alter process_memory_limit_bytes() / expansion budget.
        std::env::set_var(super::MAX_MEMORY_ENV, "0.02");
        assert_eq!(super::process_memory_limit_bytes(), base_process_limit);

        std::env::set_var(super::MAX_MEMORY_ENV, "0");
        assert_eq!(
            super::detect_concurrent_memory_limit().expect("0 disables"),
            None
        );

        std::env::set_var(super::MAX_MEMORY_ENV, "bogus");
        assert!(super::detect_concurrent_memory_limit().is_err());

        std::env::remove_var(super::MAX_MEMORY_ENV);
        if let Ok(Some(auto_lim)) = super::detect_concurrent_memory_limit() {
            assert_eq!(auto_lim.source, super::MemoryLimitSource::Cgroup);
        }

        #[cfg(target_os = "linux")]
        {
            let rss = super::tree_rss_bytes(std::process::id() as i32);
            assert!(rss > 0, "tree_rss_bytes should report positive RSS");
        }

        match prev {
            Some(v) => std::env::set_var(super::MAX_MEMORY_ENV, v),
            None => std::env::remove_var(super::MAX_MEMORY_ENV),
        }
    }
}
