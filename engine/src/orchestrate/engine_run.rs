//! Worker (engine / elc) invocation with the RSS + wall-clock watchdog and the
//! adaptive single-threaded retry. Port of `owl_classify._run_engine` and
//! `_run_engine_adaptive`.
//!
//! Process isolation is the whole point: a parallel attempt that blows past the
//! RSS cap is `SIGKILL`ed (`Child::kill`) and reaped (`Child::wait`), and the
//! orchestrator retries single-threaded — impossible to do safely in-process.
//! Child stdout goes to a temp file (parsed with `from_reader`, so the giants'
//! hundreds-of-MB output never lands in a `String` nor deadlocks an undrained
//! pipe); stderr (small) is captured to a temp file too.

use std::fs::File;
#[cfg(target_os = "linux")]
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

use super::tmpfile::TempPath;
use super::{Config, OrchestrateError};

// Engine children currently alive + a race-won flag — the analogue of
// owl_classify's `_LIVE_ENGINES` / `_RACE_WON`. A race winner (tableau/HT/elc)
// calls `cancel_and_kill_engines`, which SIGKILLs every live engine child and
// stops any subsequent spawn (e.g. the adaptive single-threaded retry) from
// starting. Sequential library classifications reset this flag at entry after
// the preceding race has joined all its arms. Concurrent calls are unsupported:
// routing also uses process-global environment settings.
static LIVE: Mutex<Vec<u32>> = Mutex::new(Vec::new());
static CANCEL: AtomicBool = AtomicBool::new(false);

#[cfg(target_os = "linux")]
pub(crate) fn open_pidfd(pid: u32) -> Option<OwnedFd> {
    let fd = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) as libc::c_int };
    if fd < 0 {
        None
    } else {
        Some(unsafe { OwnedFd::from_raw_fd(fd) })
    }
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn open_pidfd(_pid: u32) -> Option<()> {
    None
}

#[cfg(target_os = "linux")]
pub(crate) fn wait_for_exit_or_interval(pidfd: Option<&OwnedFd>, interval: Duration) {
    let Some(pidfd) = pidfd else {
        std::thread::sleep(interval);
        return;
    };
    let mut pollfd = libc::pollfd {
        fd: pidfd.as_raw_fd(),
        events: libc::POLLIN,
        revents: 0,
    };
    let timeout_ms = interval.as_millis().min(libc::c_int::MAX as u128) as libc::c_int;
    if unsafe { libc::poll(&mut pollfd, 1, timeout_ms) } < 0 {
        std::thread::sleep(interval);
    }
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn wait_for_exit_or_interval(_pidfd: Option<&()>, interval: Duration) {
    std::thread::sleep(interval);
}

/// Wake-up channel between a race scheduler and its arms.
///
/// The race loops in `race.rs` inspect every arm, then sleep for an
/// exponentially growing interval (1 ms doubling to 50-100 ms). That interval
/// is the only thing bounding how late a finished arm is noticed: a CB worker
/// that exits 16 ms into the race is harvested at the 31 ms wake-up, and the
/// enclosing HT race notices that harvest at ITS next wake-up (63 ms). On the
/// small-ontology band the whole classification is shorter than one such
/// quantum, so the sleep ladder, not reasoning, set the wall clock. Arms now
/// bump this event when they finish and waiters block on the condition
/// variable instead of an unconditional sleep. Waiters read the epoch BEFORE
/// inspecting the arms and wait only while it is unchanged, so a completion
/// that lands between the inspection and the wait is never slept through.
///
/// The decision logic of every race is untouched: the same checks run in the
/// same order on every wake-up, and the interval ladder still bounds the RSS
/// watchdog and budget cadence exactly as before.
pub(crate) struct ArmEvent {
    epoch: Mutex<u64>,
    changed: Condvar,
}

impl ArmEvent {
    pub(crate) fn new() -> Arc<ArmEvent> {
        Arc::new(ArmEvent {
            epoch: Mutex::new(0),
            changed: Condvar::new(),
        })
    }

    /// Current completion epoch; pass it to `wait_past` after inspecting arms.
    pub(crate) fn epoch(&self) -> u64 {
        *self
            .epoch
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    /// An arm finished (or changed state): wake every waiter.
    pub(crate) fn notify(&self) {
        let mut epoch = self
            .epoch
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        *epoch = epoch.wrapping_add(1);
        self.changed.notify_all();
    }

    /// Block until the epoch moves past `seen` or `timeout` elapses, whichever
    /// comes first. Returns immediately when a notification already happened
    /// after `seen` was read.
    pub(crate) fn wait_past(&self, seen: u64, timeout: Duration) {
        let deadline = Instant::now() + timeout;
        let mut epoch = self
            .epoch
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        while *epoch == seen {
            let now = Instant::now();
            if now >= deadline {
                return;
            }
            epoch = self
                .changed
                .wait_timeout(epoch, deadline - now)
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .0;
        }
    }
}

/// Notify `event` as soon as the child process `pid` exits.
///
/// Linux: a detached thread blocks on the child's pidfd, which becomes
/// readable on exit (also after the child has been reaped by the owner of the
/// `Child`), so the thread always terminates. The watcher only wakes the race
/// loop; the loop still reaps and inspects the child itself through
/// `try_wait`, exactly as before. Other platforms keep the interval poll.
#[cfg(target_os = "linux")]
pub(crate) fn notify_on_exit(pid: u32, event: Arc<ArmEvent>) {
    let Some(pidfd) = open_pidfd(pid) else {
        // Already gone (or pidfd unsupported): the loop's own poll proceeds.
        event.notify();
        return;
    };
    let watcher_event = event.clone();
    let spawned = std::thread::Builder::new()
        .name("arm-exit".into())
        .spawn(move || {
            let mut pollfd = libc::pollfd {
                fd: pidfd.as_raw_fd(),
                events: libc::POLLIN,
                revents: 0,
            };
            loop {
                let rc = unsafe { libc::poll(&mut pollfd, 1, -1) };
                if rc >= 0 {
                    break;
                }
                if std::io::Error::last_os_error().kind() != std::io::ErrorKind::Interrupted {
                    break;
                }
            }
            watcher_event.notify();
        });
    if spawned.is_err() {
        // No watcher thread: the caller's interval poll remains the wake source.
        event.notify();
    }
}

#[cfg(not(target_os = "linux"))]
pub(crate) fn notify_on_exit(_pid: u32, _event: Arc<ArmEvent>) {}

/// A race was won elsewhere: SIGKILL every live engine child and block new spawns.
pub fn cancel_and_kill_engines() {
    let pids = {
        let g = LIVE.lock().unwrap();
        CANCEL.store(true, Ordering::SeqCst);
        g.clone()
    };
    for pid in pids {
        #[cfg(unix)]
        unsafe {
            libc::kill(pid as i32, libc::SIGKILL);
        }
        // Windows has no signals: ask the system to end the process.
        #[cfg(windows)]
        let _ = std::process::Command::new("taskkill")
            .args(["/F", "/PID", &pid.to_string()])
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status();
    }
}
/// Clear the race-won flag (mirrors `_RACE_WON.clear()` before residue resolution).
pub fn reset_cancel() {
    let _g = LIVE.lock().unwrap();
    CANCEL.store(false, Ordering::SeqCst);
}
/// Whether a concurrent race has already cancelled the CB engine stack.
pub(crate) fn is_cancelled() -> bool {
    CANCEL.load(Ordering::SeqCst)
}
/// Atomically register `pid` in `LIVE` if `CANCEL` is not set; otherwise
/// return `false` so the caller immediately kills and reaps the child. Because
/// `cancel_and_kill_engines` sets `CANCEL` and snapshots `LIVE` under the same
/// mutex, no spawned child can slip past a concurrent cancellation.
fn register_or_cancel(pid: u32) -> bool {
    let mut g = LIVE.lock().unwrap();
    if CANCEL.load(Ordering::SeqCst) {
        return false;
    }
    g.push(pid);
    true
}
fn deregister(pid: u32) {
    let mut g = LIVE.lock().unwrap();
    if let Some(i) = g.iter().position(|&p| p == pid) {
        g.remove(i);
    }
}
/// Snapshot of registered live engine PIDs (fallback for `tree_rss_bytes` when
/// `/proc/<pid>/task/*/children` is unavailable).
#[cfg(target_os = "linux")]
pub(crate) fn live_engine_pids() -> Vec<i32> {
    LIVE.lock()
        .unwrap()
        .iter()
        .filter_map(|&pid| i32::try_from(pid).ok().filter(|&p| p > 0))
        .collect()
}

/// Run a helper subprocess of a race arm (not an engine) under the same
/// cancellation set as the engines: it is not started once a race has been
/// won, and a winner's `cancel_and_kill_engines` SIGKILLs it. Returns `None`
/// when the spawn was skipped or failed. Cancellation only ever happens after
/// the winning answer has been fixed, so the losing arm's result that this
/// shortens is discarded either way.
pub(crate) fn status_cancellable(cmd: &mut std::process::Command) -> Option<std::process::ExitStatus> {
    if CANCEL.load(Ordering::SeqCst) {
        return None;
    }
    crate::mem::release_code_pages();
    let mut child = cmd.spawn().ok()?;
    let pid = child.id();
    // Atomically register or honour a concurrent cancellation with zero TOCTOU.
    if !register_or_cancel(pid) {
        let _ = child.kill();
        let _ = child.wait();
        return None;
    }
    let status = child.wait();
    deregister(pid);
    status.ok()
}

/// Preserve Unix signal termination instead of collapsing every signal to -1.
pub(crate) fn exit_status_code(status: &std::process::ExitStatus) -> i32 {
    status.code().unwrap_or_else(|| {
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            -status.signal().unwrap_or(1)
        }
        #[cfg(not(unix))]
        {
            -1
        }
    })
}

pub struct EngineResult {
    pub code: i32,
    /// temp file holding the worker's stdout; parse with `serde_json::from_reader`
    pub stdout: TempPath,
    pub stderr: String,
    pub oom: bool,
    pub timed_out: bool,
}

impl EngineResult {
    pub(crate) fn worker_error(&self, bin: &str) -> OrchestrateError {
        let bin = bin.to_owned();
        let stderr = self.stderr.clone();
        if self.timed_out {
            OrchestrateError::WorkerTimeout { bin, stderr }
        } else if self.oom {
            OrchestrateError::WorkerMemoryLimit { bin, stderr }
        } else {
            OrchestrateError::Worker {
                bin,
                code: self.code,
                stderr,
            }
        }
    }
}

/// Resident set size of `pid` in bytes, from `/proc/<pid>/statm` field 2 (pages)
/// × 4096. The page size is hardcoded to 4096 to match `owl_classify` exactly
/// (the kill decision must be bit-for-bit reproducible).
pub(crate) fn read_rss(pid: u32) -> Option<u64> {
    let s = std::fs::read_to_string(format!("/proc/{}/statm", pid)).ok()?;
    let resident: u64 = s.split_whitespace().nth(1)?.parse().ok()?;
    Some(resident * 4096)
}

/// The memory this process may use, in bytes: delegates to the shared
/// cgroup-aware helper in [`crate::mem::usable_memory_bytes`].
pub(crate) fn usable_memory_bytes() -> Option<u64> {
    crate::mem::usable_memory_bytes()
}

/// The resident-memory cap of the HT worker, in bytes: `KM_HT_MEM_GB`
/// (default 12), or 60 % of the usable memory when that is more. The routed
/// 18 GB fits a 20-GiB process tree; on mondo the saturation graph alone
/// holds 36 GB, and no other arm answers there.
pub(crate) fn ht_memory_cap_bytes() -> u64 {
    let gb = std::env::var("KM_HT_MEM_GB").ok().and_then(|v| v.parse::<f64>().ok()).unwrap_or(12.0);
    let routed = (gb * (1u64 << 30) as f64) as u64;
    routed.max(usable_memory_bytes().map_or(0, |usable| usable / 5 * 3))
}

/// A worker `Command` for `program prefix...`, as `nice -n <nice> program
/// prefix...` would run it but without the `nice` process: the increment is
/// applied in the child before `exec` (`bigstack::prepare_worker_command`).
/// `deep_stack` marks a `km tableau` worker, which then starts with the
/// stack limit its own re-execution would install. An increment that is not
/// an integer keeps the `nice` program, which reports it as before.
pub(crate) fn worker_command(
    program: &Path,
    prefix: &[String],
    nice: Option<&str>,
    deep_stack: bool,
) -> Command {
    let stack = deep_stack.then(crate::bigstack::tableau_worker_stack_bytes);
    let mut cmd = match nice.map(|value| (value, value.trim().parse::<i32>())) {
        Some((value, Err(_))) => {
            let mut c = Command::new("nice");
            c.arg("-n").arg(value).arg(program).args(prefix);
            crate::bigstack::prepare_worker_command(&mut c, stack, None);
            c
        }
        parsed => {
            let mut c = Command::new(program);
            c.args(prefix);
            let increment = parsed.and_then(|(_, n)| n.ok());
            crate::bigstack::prepare_worker_command(&mut c, stack, increment);
            c
        }
    };
    crate::frontend::synthetic::attach_to_command(&mut cmd);
    cmd
}

#[allow(clippy::too_many_arguments)]
pub fn run_engine(
    program: &Path,
    prefix: &[String],
    clauses_path: &Path,
    threads: Option<&str>,
    rss_cap_gb: Option<f64>,
    time_cap_s: Option<f64>,
    extra_env: &[(&str, &str)],
    nice: bool,
) -> Result<EngineResult, OrchestrateError> {
    run_engine_with_context(None, program, prefix, clauses_path, threads, rss_cap_gb, time_cap_s, extra_env, nice)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn run_engine_supervised(
    cfg: &Config,
    program: &Path,
    prefix: &[String],
    clauses_path: &Path,
    threads: Option<&str>,
    rss_cap_gb: Option<f64>,
    time_cap_s: Option<f64>,
    extra_env: &[(&str, &str)],
    nice: bool,
) -> Result<EngineResult, OrchestrateError> {
    run_engine_with_context(Some(cfg), program, prefix, clauses_path, threads, rss_cap_gb, time_cap_s, extra_env, nice)
}

#[allow(clippy::too_many_arguments)]
fn run_engine_with_context(
    cfg: Option<&Config>,
    program: &Path,
    prefix: &[String],
    clauses_path: &Path,
    threads: Option<&str>,
    rss_cap_gb: Option<f64>,
    time_cap_s: Option<f64>,
    extra_env: &[(&str, &str)],
    nice: bool,
) -> Result<EngineResult, OrchestrateError> {
    let bin_name = program
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "worker".into());

    // a race already answered: do not spawn (the racing thread may still be
    // unwinding its adaptive retry). Mirrors `_RACE_WON.is_set()` -> -9.
    if CANCEL.load(Ordering::SeqCst) {
        return Ok(EngineResult {
            code: -9,
            stdout: TempPath::new(".cancelled"),
            stderr: "race won: skip spawn".into(),
            oom: false,
            timed_out: false,
        });
    }

    let stdout_tmp = TempPath::new(".out.json");
    let stderr_tmp = TempPath::new(".err");

    // the niced racer only consumes cores the primary leaves idle.
    let mut cmd = worker_command(program, prefix, nice.then_some("19"), false);
    cmd.stdin(File::open(clauses_path)?)
        .stdout(File::create(stdout_tmp.path())?)
        .stderr(File::create(stderr_tmp.path())?);
    if let Some(t) = threads {
        cmd.env("KM_THREADS", t);
    }
    for (k, v) in extra_env {
        cmd.env(k, v);
    }
    if let Some(cfg) = cfg {
        cfg.prepare_classification_worker(&mut cmd);
    }
    if std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some() {
        let mut model_out = stdout_tmp.path().as_os_str().to_os_string();
        model_out.push(".model");
        cmd.env("KM_WORKER_MODEL_OUT", model_out);
    }

    crate::mem::release_code_pages();
    let mut child = cmd.spawn().map_err(|e| OrchestrateError::Spawn {
        bin: bin_name.clone(),
        source: e,
    })?;
    let pid = child.id();
    // Atomically register or honour a concurrent cancellation so no worker
    // spawned during `cancel_and_kill_engines()` can survive and hang a scope join.
    if !register_or_cancel(pid) {
        let _ = child.kill();
        let status = child.wait()?;
        return Ok(EngineResult {
            code: exit_status_code(&status),
            stdout: stdout_tmp,
            stderr: "race won: killed after spawn".into(),
            oom: false,
            timed_out: false,
        });
    }
    let pidfd = open_pidfd(pid);
    // This process now idles until the worker exits, and the harness sums
    // resident pages over the whole process tree. Freed frontend and
    // conversion garbage left here would otherwise stay resident beside the
    // worker's own peak for its entire lifetime (see `crate::mem`).
    crate::mem::release_before_worker_wait();

    let cap_bytes = rss_cap_gb.map(|g| (g * (1u64 << 30) as f64) as u64);
    let deadline = time_cap_s.map(|s| Instant::now() + Duration::from_secs_f64(s));
    let mut oom = false;
    let mut timed_out = false;

    let status = if cap_bytes.is_none() && deadline.is_none() {
        child.wait()?
    } else {
        // Poll the resident set and wall clock; SIGKILL on breach. The poll
        // interval starts at 1 ms and doubles up to 100 ms: a worker that
        // exits in ~10 ms is noticed in ~10 ms (the old fixed 100 ms sleep
        // put a ~0.1 s latency floor under EVERY subprocess stage, which
        // dominated km classify wall on small ontologies), while long runs
        // converge to the same 100 ms watchdog cadence as before.
        let mut interval = Duration::from_millis(1);
        loop {
            if let Some(st) = child.try_wait()? {
                break st;
            }
            if let Some(cap) = cap_bytes {
                if let Some(rss) = read_rss(pid) {
                    if rss > cap {
                        oom = true;
                        let _ = child.kill();
                        break child.wait()?;
                    }
                }
            }
            if let Some(d) = deadline {
                if Instant::now() > d {
                    timed_out = true;
                    let _ = child.kill();
                    break child.wait()?;
                }
            }
            // Linux pidfds become readable when the child exits, avoiding up
            // to one full watchdog interval of latency. RSS and deadline
            // checks retain the same cadence; unsupported kernels use sleep.
            wait_for_exit_or_interval(pidfd.as_ref(), interval);
            interval = (interval * 2).min(Duration::from_millis(100));
        }
    };

    deregister(pid);
    let code = exit_status_code(&status);
    let stderr = std::fs::read_to_string(stderr_tmp.path()).unwrap_or_default();
    Ok(EngineResult {
        code,
        stdout: stdout_tmp,
        stderr,
        oom,
        timed_out,
    })
}

/// Parallel attempt under the RSS+time watchdog; on overflow/timeout/failure,
/// fall back to a single-threaded legacy (per-`f`) run. Port of
/// `_run_engine_adaptive`. `queries`, when set, is passed as `KM_QUERIES`
/// (residue resolution) — never by mutating the global environment. `threads`
/// overrides the first-attempt thread count (the racers' core reservation);
/// `None` inherits the ambient `KM_THREADS` (`cfg.threads`), exactly like
/// Python's `first = str(threads) if threads is not None else env[KM_THREADS]`.
pub fn run_engine_adaptive(
    cfg: &Config,
    clauses_path: &Path,
    queries: Option<&str>,
    threads: Option<usize>,
) -> Result<EngineResult, OrchestrateError> {
    let (engine, engine_pre) = cfg.engine_cmd();
    let central_on = !cfg.no_central;

    // first-attempt thread count: explicit override, else the ambient KM_THREADS.
    let first: Option<String> = match threads {
        Some(t) => Some(t.to_string()),
        None => cfg.threads.map(|t| t.to_string()),
    };

    let mut env1: Vec<(&str, &str)> = Vec::new();
    if let Some(q) = queries {
        env1.push(("KM_QUERIES", q));
    }
    // First attempt: the resolved thread count, RSS cap, and a wall cap only
    // when the central strategy is active.
    let mut proc = run_engine_supervised(
        cfg,
        &engine,
        &engine_pre,
        clauses_path,
        first.as_deref(),
        Some(cfg.par_mem_gb),
        if central_on {
            Some(cfg.central_time_cap)
        } else {
            None
        },
        &env1,
        false,
    )?;

    let failed = proc.oom || proc.timed_out || proc.code != 0;
    if failed && !cfg.no_retry {
        if central_on {
            // central blew up: legacy per-`f` strategy is the complete fallback;
            // single-threaded, uncapped (the harness budget + external memcap bound it).
            let mut env2: Vec<(&str, &str)> = vec![("KM_NO_CENTRAL", "1")];
            if let Some(q) = queries {
                env2.push(("KM_QUERIES", q));
            }
            proc = run_engine_supervised(
                cfg,
                &engine,
                &engine_pre,
                clauses_path,
                Some("1"),
                None,
                None,
                &env2,
                false,
            )?;
        } else if first.as_deref() != Some("1") {
            // explicit legacy run: single-threaded retry
            proc = run_engine_supervised(
                cfg,
                &engine,
                &engine_pre,
                clauses_path,
                Some("1"),
                None,
                None,
                &env1,
                false,
            )?;
        }
    }
    Ok(proc)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn empty_input() -> TempPath {
        let path = TempPath::new(".watchdog-input");
        File::create(path.path()).unwrap();
        path
    }

    #[test]
    fn exit_notification_preserves_normal_completion() {
        let _test_env = crate::test_env::write();
        let input = empty_input();
        let result = run_engine(
            Path::new("/bin/sh"),
            &["-c".into(), "exit 0".into()],
            input.path(),
            None,
            Some(1.0),
            Some(1.0),
            &[],
            false,
        )
        .unwrap();
        assert_eq!(result.code, 0);
        assert!(!result.oom);
        assert!(!result.timed_out);
    }

    #[test]
    fn exit_notification_preserves_timeout_kill() {
        let _test_env = crate::test_env::write();
        let input = empty_input();
        let result = run_engine(
            Path::new("/bin/sh"),
            &["-c".into(), "sleep 1".into()],
            input.path(),
            None,
            None,
            Some(0.02),
            &[],
            false,
        )
        .unwrap();
        assert!(result.timed_out);
        assert!(!result.oom);
        assert_eq!(result.code, -libc::SIGKILL);
        let error = result.worker_error("engine");
        assert!(matches!(error, OrchestrateError::WorkerTimeout { .. }));
        assert_eq!(error.exit_code(), 124);
    }

    #[test]
    fn signal_death_is_not_reported_as_a_timeout() {
        let _test_env = crate::test_env::write();
        let input = empty_input();
        let result = run_engine(
            Path::new("/bin/sh"),
            &["-c".into(), "kill -TERM $$".into()],
            input.path(),
            None,
            None,
            Some(1.0),
            &[],
            false,
        )
        .unwrap();
        assert_eq!(result.code, -libc::SIGTERM);
        assert!(!result.timed_out && !result.oom);
        let error = result.worker_error("engine");
        assert_eq!(error.exit_code(), 1);
        assert!(error.to_string().contains("terminated by signal 15"));
    }

    #[test]
    fn arm_event_wakes_waiter_before_its_timeout() {
        let _test_env = crate::test_env::write();
        let event = ArmEvent::new();
        let seen = event.epoch();
        let notifier = event.clone();
        let handle = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(20));
            notifier.notify();
        });
        let started = Instant::now();
        event.wait_past(seen, Duration::from_secs(5));
        assert!(started.elapsed() < Duration::from_secs(2));
        assert_ne!(event.epoch(), seen);
        handle.join().unwrap();
    }

    #[test]
    fn arm_event_does_not_sleep_through_an_earlier_notification() {
        let _test_env = crate::test_env::write();
        let event = ArmEvent::new();
        let seen = event.epoch();
        event.notify();
        let started = Instant::now();
        event.wait_past(seen, Duration::from_secs(5));
        assert!(started.elapsed() < Duration::from_secs(1));
    }

    #[test]
    fn arm_event_times_out_without_a_notification() {
        let _test_env = crate::test_env::write();
        let event = ArmEvent::new();
        let seen = event.epoch();
        let started = Instant::now();
        event.wait_past(seen, Duration::from_millis(30));
        assert!(started.elapsed() >= Duration::from_millis(30));
        assert_eq!(event.epoch(), seen);
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn exit_notifier_wakes_on_child_exit() {
        let _test_env = crate::test_env::write();
        let mut child = std::process::Command::new("/bin/sh")
            .arg("-c")
            .arg("sleep 0.05")
            .stdout(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let event = ArmEvent::new();
        let seen = event.epoch();
        notify_on_exit(child.id(), event.clone());
        let started = Instant::now();
        event.wait_past(seen, Duration::from_secs(10));
        assert!(started.elapsed() < Duration::from_secs(5));
        assert!(child.wait().unwrap().success());
    }

    #[test]
    fn exit_notification_preserves_rss_kill() {
        let _test_env = crate::test_env::write();
        let input = empty_input();
        let result = run_engine(
            Path::new("/bin/sh"),
            &["-c".into(), "while :; do :; done".into()],
            input.path(),
            None,
            Some(1.0 / (1u64 << 30) as f64),
            Some(1.0),
            &[],
            false,
        )
        .unwrap();
        assert!(result.oom);
        assert!(!result.timed_out);
        let error = result.worker_error("engine");
        assert!(matches!(error, OrchestrateError::WorkerMemoryLimit { .. }));
        assert_eq!(error.exit_code(), 1);
    }
}
