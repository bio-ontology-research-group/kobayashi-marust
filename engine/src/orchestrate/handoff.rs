//! The default route hands an input it cannot do to the Horn-contexts method
//! (docs/LARGE-ONTOLOGIES.md).
//!
//! `km classify` without special options runs the ordinary route first. When
//! that route sees that the input is beyond its default settings (its main
//! saturation stopped at the memory ceiling, or a class test of the first round
//! ended without a result; `konclude_ht::saturation`), the worker ASKS before
//! it does anything else: it creates the file named by [`REQUEST_ENV`] and
//! waits for the verdict. The thread started by [`arm`] answers:
//!
//! * the method refuses the source for a reason that can be read from the
//!   source text (`horn_contexts::handoff_precheck`): `<file>.declined`, and
//!   the worker goes on exactly as it would have without this module;
//! * otherwise `<file>.accepted`, and this process is REPLACED (`execve`) by a
//!   new `km classify` with the arguments and the environment it was started
//!   with, plus [`STAGE_ENV`]. That run tries the method before the ordinary
//!   route (`horn_contexts::attempt`), and if the method gives no answer it
//!   runs the ordinary route with nothing of this module in force.
//!
//! Nothing was written to standard output before, so the answer is the one a
//! fresh `KM_HORN_STAGE=1 km classify ...` gives. A new process, because the
//! ordinary route holds tens of GiB at that point and changes the environment
//! of its process as it goes; replacing the process gives both back.
//!
//! Linux and macOS replace the process. Windows cannot: there the
//! classification is a child from the beginning ([`launch`]), and the process
//! the caller started only waits. A child that hands over says so in a file
//! and holds still; the waiting process starts the second child and then
//! stops the first with its workers. Input, output and the exit code pass
//! through, and the waiting process prints nothing of its own. If the second
//! child cannot be started (the program file was moved meanwhile), the
//! waiting process says so and the first child goes on as if nobody had
//! listened, as it does where a process cannot be replaced.
//! `KM_LARGE_HANDOFF_FORM=launcher` takes this form on the other systems too
//! (tests; `launcher-no-restart` lets the second start fail).
//!
//! A process is the first child of a waiting process only if that process
//! says so in a way a caller's environment cannot ([`launched_child`]): a
//! variable of that name set by anyone else changes nothing, and a plain
//! `km classify` always answers.

use std::ffi::OsString;
use std::path::{Path, PathBuf};

/// Path of the file a worker creates to ask (set by [`arm`] only).
pub const REQUEST_ENV: &str = "KM_LARGE_HANDOFF";
/// Set in the process that replaced the first one: the method is tried first.
pub const STAGE_ENV: &str = "KM_HORN_STAGE";
/// The run directory of the replaced process, for the new one to remove.
const OLD_DIR_ENV: &str = "KM_HORN_STAGE_OLD_DIR";
/// Set in the first child of a waiting process ([`launch`]): the file the
/// child creates to say that it hands over ([`SAID`] in the run directory of
/// the waiting process).
const LAUNCHED_ENV: &str = "KM_LARGE_HANDOFF_LAUNCHED";
const SAID: &str = "large-handoff-launched";
/// File next to [`SAID`], made by the waiting process before it starts its
/// first child: its process id.
const WAITING: &str = "large-handoff-waiting";
/// `launcher`: the form of a system that cannot replace a process (tests).
const FORM_ENV: &str = "KM_LARGE_HANDOFF_FORM";
/// The answers of the waiting process to [`SAID`], as endings of that file's
/// name: the second child runs (the workers of the first end by themselves
/// if nobody stops them), or it could not be started (the first goes on).
const STARTED: &str = "started";
const GO_ON: &str = "go-on";
/// [`SAID`] under the name the waiting process gives it when it takes the
/// hand-over, and under the name the child gives it when it takes its word
/// back because nobody took it. Both are renames of the one file, so exactly
/// one of the two happens.
const TAKEN: &str = "taken";
const WITHDRAWN: &str = "withdrawn";
/// How long a child that said it hands over waits to be taken before it goes
/// on by itself, and how long after that for a waiting process that took the
/// hand-over to act. A waiting process looks every few milliseconds.
const TAKE_WITHIN: std::time::Duration = std::time::Duration::from_secs(20);
const ACT_WITHIN: std::time::Duration = std::time::Duration::from_secs(600);

/// Does this process hand over through a waiting process ([`launch`])?
fn by_launcher() -> bool {
    !cfg!(unix) || std::env::var(FORM_ENV).is_ok_and(|form| form == "launcher" || form == "launcher-no-restart")
}

/// The file in which this process says that it hands over, if it is the first
/// child of a waiting process. The variable alone does not count, since any
/// caller can have it in its environment: the file must be the one a waiting
/// process names, in a directory in which that process has left its mark,
/// nothing may have been said yet, and where the system tells the parent of a
/// process, the mark must name this process's parent.
fn launched_child(value: &std::ffi::OsStr) -> Option<PathBuf> {
    let said = PathBuf::from(value);
    let waiting = std::fs::read_to_string(said.parent()?.join(WAITING)).ok()?;
    #[cfg(unix)]
    if waiting.trim().parse::<u32>().ok()? != std::os::unix::process::parent_id() {
        return None;
    }
    (!waiting.is_empty() && said.file_name()? == SAID && !said.exists()).then_some(said)
}

pub fn stage() -> bool {
    std::env::var_os(STAGE_ENV).is_some()
}

/// Whether a `km classify` started with `environment` may hand over at all:
/// the caller chose none of the settings involved. `KM_HORN_CONTEXTS=0`
/// switches it off.
pub fn allowed(environment: &[(OsString, OsString)]) -> bool {
    const CHOSEN: &[&str] =
        &["KM_HORN_CONTEXTS", "KM_LARGE", "KM_ROUTE", "KM_HT_SATURATION_RSS_GB", "KM_HT_FREE_DISJUNCT", REQUEST_ENV, STAGE_ENV];
    let system = cfg!(any(target_os = "linux", target_os = "macos", windows));
    system && !environment.iter().any(|(key, _)| key.to_str().is_some_and(|key| CHOSEN.contains(&key)))
}

/// The waiting process of a system that cannot replace a process: runs
/// `km classify` with `arguments` and `environment` as a child and ends with
/// the child's exit code. If that child hands over, the same once more with
/// [`STAGE_ENV`], and the first child is stopped once the second runs; if the
/// second cannot be started, the first is told to go on. Returns only if the
/// first child could not be started, and then nothing has happened.
fn launch(environment: &[(OsString, OsString)], arguments: &[OsString]) {
    use super::anytime::child;
    let Ok(program) = std::env::current_exe() else { return };
    let said = super::tmpfile::run_dir().join(SAID);
    if std::fs::write(said.with_file_name(WAITING), std::process::id().to_string()).is_err() {
        return;
    }
    let no_restart = std::env::var(FORM_ENV).is_ok_and(|form| form == "launcher-no-restart");
    let start = |stage: bool| {
        if stage && no_restart {
            return Err(std::io::Error::other("switched off by the test switch"));
        }
        let mut command = std::process::Command::new(&program);
        command.args(arguments.iter().skip(1)).env_clear().envs(environment.iter().cloned());
        match stage {
            true => command.env(STAGE_ENV, "1"),
            false => command.env(LAUNCHED_ENV, &said),
        };
        child::prepare(&mut command);
        let spawned = command.spawn()?;
        let handle = child::adopt(&spawned);
        Ok::<_, std::io::Error>((spawned, handle))
    };
    let code = |status: std::io::Result<std::process::ExitStatus>| match status {
        Ok(status) => status.code().unwrap_or_else(|| 128 + child::signal_of(&status).unwrap_or(1)),
        Err(_) => 1,
    };
    let Ok((mut first, handle)) = start(false) else { return };
    // Until the child ends, or says that it hands over (the file appears
    // complete, by a rename). A child that has said so writes no answer and
    // does not end by itself.
    let begun = std::time::Instant::now();
    let taken = verdict(&said, TAKEN);
    loop {
        // Taken by a rename: a child that has waited too long withdraws by a
        // rename of the same file, and only one of the two can happen.
        if said.exists() && std::fs::rename(&said, &taken).is_ok() {
            break;
        }
        match first.try_wait() {
            Ok(None) => {}
            ended => std::process::exit(code(ended.map(|status| status.unwrap_or_default()))),
        }
        let long = begun.elapsed() > std::time::Duration::from_secs(2);
        std::thread::sleep(std::time::Duration::from_millis(if long { 20 } else { 2 }));
    }
    let old = PathBuf::from(String::from_utf8_lossy(&std::fs::read(&taken).unwrap_or_default()).into_owned());
    match start(true) {
        Ok((mut second, _handle)) => {
            let _ = std::fs::write(verdict(&said, STARTED), "");
            // The first child with its workers, and what it cannot remove
            // now. Not everything this process started: the second child is
            // among that. A worker outside the group or job ends by itself
            // (`offer`, `cli::die_with_supervisor`).
            child::stop_group(&handle, &mut first);
            let _ = first.wait();
            let prefix = format!("km-run-{}-", first.id());
            if old.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(&prefix)) {
                let _ = std::fs::remove_dir_all(&old);
            }
            std::process::exit(code(second.wait()))
        }
        // The answer is still owed: the first child, which holds everything
        // it has computed, gives it with the usual settings.
        Err(error) => {
            eprintln!("km: the classification could not be started again ({error}); going on with the usual settings");
            let _ = std::fs::write(verdict(&said, GO_ON), "");
            std::process::exit(code(first.wait()))
        }
    }
}

/// Start listening for a worker that asks. `environment` and `arguments` are
/// those this process was started with (before it changed anything).
pub fn arm(environment: Vec<(OsString, OsString)>, arguments: Vec<OsString>) {
    let launched = match (by_launcher(), std::env::var_os(LAUNCHED_ENV)) {
        // A system that replaces the process: the variable means nothing.
        (false, _) => None,
        (true, None) => {
            launch(&environment, &arguments);
            // No child: this process classifies, and does not hand over.
            return;
        }
        (true, Some(value)) => match launched_child(&value) {
            Some(said) => Some(said),
            // Not from a waiting process: a plain run, which does not hand
            // over (a waiting process of its own could start another without end).
            None => {
                std::env::remove_var(LAUNCHED_ENV);
                return;
            }
        },
    };
    if launched.is_none() {
        // The workers of this process read it as the word of a waiting process (`offer`).
        std::env::remove_var(LAUNCHED_ENV);
    }
    let request = super::tmpfile::run_dir().join("large-handoff");
    std::env::set_var(REQUEST_ENV, &request);
    let spawned = std::thread::Builder::new().name("km-handoff".into()).stack_size(256 << 20).spawn(move || {
        loop {
            std::thread::sleep(std::time::Duration::from_millis(50));
            if request.exists() {
                break;
            }
        }
        let reason = std::fs::read_to_string(&request).unwrap_or_default();
        if let Err(why) = super::horn_contexts::handoff_precheck() {
            super::timing_mark(&format!("horn contexts: not tried ({why})"));
            let _ = std::fs::write(verdict(&request, "declined"), why);
            return;
        }
        // Held until the process is replaced: the main thread cannot start to
        // answer in between ([`finished`]).
        let closed = GATE.lock().unwrap_or_else(|e| e.into_inner());
        if *closed {
            let _ = std::fs::write(verdict(&request, "declined"), "the classification has ended");
            return;
        }
        eprintln!(
            "km: the default settings {}; starting again with the method for very large ontologies \
             (docs/LARGE-ONTOLOGIES.md)",
            reason.trim()
        );
        let _ = std::fs::write(verdict(&request, "accepted"), "");
        if let Some(said) = launched {
            // The waiting process goes on from here ([`launch`]): it starts
            // the second child and stops this process, or it says that this
            // process is to go on. This thread holds the gate, so nothing of
            // an answer is written meanwhile.
            let unfinished = verdict(&said, "unfinished");
            let written = std::fs::write(&unfinished, super::tmpfile::run_dir().to_string_lossy().as_bytes());
            if written.and_then(|()| std::fs::rename(&unfinished, &said)).is_ok() {
                if std::env::var_os("KM_TIMING").is_some() {
                    eprintln!("KM_TIMING mark: horn contexts: handed to the waiting process");
                }
                #[cfg(unix)]
                let parent = std::os::unix::process::parent_id();
                let (taken, begun) = (verdict(&said, TAKEN), std::time::Instant::now());
                while !verdict(&said, GO_ON).exists() {
                    std::thread::sleep(std::time::Duration::from_millis(20));
                    // Without the waiting process nobody takes the answer.
                    #[cfg(unix)]
                    if std::os::unix::process::parent_id() != parent {
                        std::process::exit(1);
                    }
                    // This process never waits without end, whoever made its
                    // environment. Not taken in time: it takes its word back
                    // and goes on (if that rename works, no waiting process
                    // can take the hand-over any more). Taken, but then
                    // neither stopped nor told to go on: a second child may
                    // be answering, so this one ends without an answer.
                    let waited = begun.elapsed();
                    if waited > TAKE_WITHIN && !taken.exists() {
                        let withdrawn = std::fs::rename(&said, verdict(&said, WITHDRAWN)).is_ok();
                        if withdrawn || (!said.exists() && !taken.exists()) {
                            eprintln!("km: nobody took the classification over; going on with the usual settings");
                            break;
                        }
                    }
                    if waited > TAKE_WITHIN + ACT_WITHIN {
                        eprintln!("km: the waiting process did not go on with the classification");
                        std::process::exit(1);
                    }
                }
            }
        } else {
            replace_process(environment, arguments);
        }
        // Not replaced: the worker goes on as if nobody had listened.
        let _ = std::fs::remove_file(verdict(&request, "accepted"));
        let _ = std::fs::write(verdict(&request, "declined"), "no new process");
        drop(closed);
    });
    if spawned.is_err() {
        std::env::remove_var(REQUEST_ENV);
    }
}

/// Whether the classification of this process has ended (with an answer or
/// with an error). Either the watcher replaces the process or the main thread
/// reports, never both: a racing engine can end at the moment another asks for
/// the hand-over, and the answer was then printed by this process and again by
/// the one that replaced it (one of 4,492 test-bed inputs with the hand-over
/// forced, 2.1.5 candidate b5).
static GATE: std::sync::Mutex<bool> = std::sync::Mutex::new(false);

/// Called by `km classify` when the classification has returned, before
/// anything of its result is written: from here on the process is not replaced.
/// Does not return while a replacement is under way.
pub fn finished() {
    *GATE.lock().unwrap_or_else(|e| e.into_inner()) = true;
}

fn verdict(request: &Path, word: &str) -> PathBuf {
    let mut name = request.as_os_str().to_os_string();
    name.push(".");
    name.push(word);
    PathBuf::from(name)
}

#[cfg(unix)]
fn replace_process(environment: Vec<(OsString, OsString)>, arguments: Vec<OsString>) {
    use std::os::unix::process::CommandExt;
    let Ok(program) = std::env::current_exe() else { return };
    let mut command = std::process::Command::new(program);
    command.args(arguments.iter().skip(1)).env_clear().envs(environment).env(STAGE_ENV, "1");
    command.env(OLD_DIR_ENV, super::tmpfile::run_dir());
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("KM_TIMING mark: horn contexts: process replaced");
    }
    // Returns only if the new program could not be started.
    let _ = command.exec();
}
#[cfg(not(unix))]
fn replace_process(_: Vec<(OsString, OsString)>, _: Vec<OsString>) {}

/// The process ids of the children of this process, as far as the system
/// tells: Linux from `/proc`, macOS from `proc_listchildpids`; none elsewhere.
pub fn children_of_this_process() -> Vec<i32> {
    #[cfg(target_os = "linux")]
    {
        let me = std::process::id();
        let mut children = Vec::new();
        for entry in std::fs::read_dir("/proc").into_iter().flatten().flatten() {
            let Some(pid) = entry.file_name().to_str().and_then(|n| n.parse::<i32>().ok()) else { continue };
            let Ok(stat) = std::fs::read_to_string(entry.path().join("stat")) else { continue };
            // pid (comm) state ppid ...; comm may contain spaces and brackets.
            let parent = stat.rsplit_once(')').and_then(|(_, rest)| rest.split_whitespace().nth(1)?.parse::<u32>().ok());
            if parent == Some(me) {
                children.push(pid);
            }
        }
        children
    }
    #[cfg(target_os = "macos")]
    {
        // The call fills the buffer with process ids. What it returns has been
        // a number of ids and a number of bytes in different releases, so the
        // buffer starts as zeros and every other entry is an id.
        let mut pids = vec![0 as libc::pid_t; 1 << 14];
        let bytes = (pids.len() * std::mem::size_of::<libc::pid_t>()) as libc::c_int;
        // SAFETY: the buffer is `bytes` long.
        let filled = unsafe { libc::proc_listchildpids(libc::getpid(), pids.as_mut_ptr() as *mut libc::c_void, bytes) };
        if filled <= 0 {
            return Vec::new();
        }
        pids.into_iter().filter(|pid| *pid > 0).collect()
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        Vec::new()
    }
}

/// First thing in the process that replaced another: the workers of the
/// replaced program are still its children, and its run directory is still
/// there. Stops the first and removes the second.
pub fn clean_up_after_replacement() {
    let Some(old) = std::env::var_os(OLD_DIR_ENV).map(PathBuf::from) else { return };
    std::env::remove_var(OLD_DIR_ENV);
    // SAFETY: plain system calls on the ids of this process's own children.
    #[cfg(unix)]
    {
        let children = children_of_this_process();
        for pid in &children {
            unsafe { libc::kill(*pid, libc::SIGKILL) };
        }
        for pid in children {
            let mut status = 0;
            unsafe { libc::waitpid(pid, &mut status, 0) };
        }
    }
    let prefix = format!("km-run-{}-", std::process::id());
    if old.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(&prefix)) {
        let _ = std::fs::remove_dir_all(&old);
    }
}

/// Worker side: ask once per run, and wait for the verdict. Returns when the
/// worker is to go on (nobody listens, somebody asked before, or declined).
/// It does not return when the process is being replaced.
pub(crate) fn offer(reason: &str) {
    let Some(request) = std::env::var_os(REQUEST_ENV).map(PathBuf::from) else { return };
    let created = std::fs::OpenOptions::new().write(true).create_new(true).open(&request);
    let Ok(mut file) = created else { return };
    {
        use std::io::Write;
        let _ = file.write_all(reason.as_bytes());
    }
    drop(file);
    let (declined, accepted) = (verdict(&request, "declined"), verdict(&request, "accepted"));
    let asked = std::time::Instant::now();
    // Reading the source text takes seconds; a listener that is gone is not waited for.
    while asked.elapsed() < std::time::Duration::from_secs(600) {
        std::thread::sleep(std::time::Duration::from_millis(20));
        if declined.exists() {
            return;
        }
        if accepted.exists() {
            // The supervisor is being replaced; the new program stops this worker
            // (or this thread ends with its process). Only a failed start comes back.
            loop {
                std::thread::sleep(std::time::Duration::from_millis(200));
                if declined.exists() {
                    return;
                }
                // Outside Linux the worker may not be stopped from outside
                // (the new program does not see it, or it is in no job). The
                // run directory is removed, or a waiting process has started
                // the second child: then the worker ends by itself, with the
                // memory it holds.
                let handed = std::env::var_os(LAUNCHED_ENV).is_some_and(|said| verdict(Path::new(&said), STARTED).exists());
                if !cfg!(target_os = "linux") && (handed || !request.parent().is_some_and(Path::is_dir)) {
                    std::process::exit(1);
                }
            }
        }
    }
}
