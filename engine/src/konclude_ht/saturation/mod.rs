//! `saturation` — the approximate-saturation pre-pass
//! (Konclude `Source/Reasoner/Kernel/Algorithm/`
//! `CCalculationTableauApproximationSaturationTaskHandleAlgorithm.{h,cpp}`).
//!
//! The cheap, non-branching, deterministic tableau-style saturation that runs
//! BEFORE the full backtracking completion: it applies the expansion rules but
//! never case-splits (disjunctions fold into a common-disjunct over-approximation,
//! successors merge rather than branch), and per concept/individual computes a
//! saturated label plus insufficiency / criticality flags marking where the cheap
//! over-approximation is unsound (the spots a real completion must revisit). See
//! `manifest/03-saturation-calc.md`.
//!
//! W4 ports the STRUCT DEFINITION (member fields) here; the ~195 method bodies
//! land later as the `SAT u01..u12` batches (see `manifest/03-saturation-calc.md`).
//!
//! KONCLUDE-PORT-NOTE[ownership]: like the `completion/` layer, the saturation
//! task-handle algorithm is NOT arena-allocated — Konclude holds exactly one PER
//! WORKER THREAD (built by the `CTaskHandleAlgorithmBuilder` injection seam). It
//! is therefore a plain owned Rust struct, not an `Id<T>`-addressed arena element;
//! there are no saturation-layer id aliases.

pub mod algorithm;
pub mod satellites; // W4.5: saturation-layer per-test satellites (linkers/descriptors/label-set)
pub mod stubs; // W4: saturation-layer not-yet-ported placeholder markers // W4: CCalculationTableauApproximationSaturationTaskHandleAlgorithm — fields

/// Cached `KM_SAT_CLASH_TRACE=1` gate for the per-site clash / implication
/// diagnostics (env looked up once — several of the sites are hot-path).
pub(crate) fn sat_clash_trace_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("KM_SAT_CLASH_TRACE").is_some())
}

/// Effective wall budget for the synchronous saturation pass. Named routes
/// install their validated default in `KM_HT_SATURATION_BUDGET_S`. A caller
/// performing a diagnostic can bound that value with an independent floor or
/// cap without replacing the selected route and its other normalization
/// settings. A large ontology gets one second per 500 concepts when that is
/// more than the routed value: on mondo (363,646 concepts) one pass takes 290
/// to 430 s and finishes, and the completion probes cannot replace it.
pub(crate) fn saturation_budget_seconds(concepts: i64) -> u64 {
    let routed = std::env::var("KM_HT_SATURATION_BUDGET_S")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(120)
        .max(concepts.max(0) as u64 / 500);
    let floor = std::env::var("KM_HT_SATURATION_BUDGET_FLOOR_S")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(0);
    let cap = std::env::var("KM_HT_SATURATION_BUDGET_CAP_S")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(u64::MAX);
    routed.max(floor).min(cap)
}

/// Default ceiling on the saturation worker's resident memory (KiB) when
/// `KM_HT_SATURATION_RSS_GB` is unset: 56% of the process's cgroup/physical
/// usable memory, capped at 38 GiB. Keeping this strictly below the race
/// supervisor's `ht_memory_cap_bytes` (60% of usable memory: 42 GiB on a
/// 70 GiB Slurm job, 38.4 GiB on a 64 GiB cgroup, 12 GiB on a 20 GiB cgroup)
/// ensures unbounded saturation growth (e.g. `phipo` after `idle_rules`
/// removes its rules and enters `race.rs`) aborts cleanly inside the HT worker,
/// frees its arenas, and falls back to exact completion before `race.rs` kills
/// the HT worker, while leaving headroom above `mondo`'s ~34.3 GiB saturation
/// peak on 64 GiB+ allocations.
const DEFAULT_SATURATION_RSS_CAP_KIB: u64 = 38 * 1024 * 1024;

pub(crate) fn compute_saturation_rss_limit_kib(
    env_gb: Option<&str>,
    usable_bytes: Option<u64>,
) -> Option<u64> {
    if let Some(raw) = env_gb {
        if let Ok(value) = raw.trim().parse::<f64>() {
            if value.is_finite() {
                if value <= 0.0 {
                    return None;
                }
                return Some((value * 1024.0 * 1024.0) as u64);
            }
        }
    }
    let usable = usable_bytes?;
    let share_kib = ((u128::from(usable) * 56 / 100) / 1024) as u64;
    if share_kib == 0 {
        return None;
    }
    Some(share_kib.min(DEFAULT_SATURATION_RSS_CAP_KIB))
}

/// Effective resident-memory ceiling (KiB) for one saturation pass.
/// `KM_HT_SATURATION_RSS_GB` overrides the default (`<= 0` disables the check).
pub(crate) fn saturation_rss_limit_kib() -> Option<u64> {
    let env_gb = std::env::var("KM_HT_SATURATION_RSS_GB").ok();
    compute_saturation_rss_limit_kib(env_gb.as_deref(), crate::mem::usable_memory_bytes())
}

/// The large settings start by themselves only when their memory ceiling is
/// at least this many times the default one (numerator, denominator): a new
/// start throws the work done so far away, and pays only for a ceiling that
/// is clearly higher. With the default ceiling of 38 GiB and the 56 % share
/// this means a machine or job of about 102 GiB or more.
const LARGE_RESTART_GAIN: (u64, u64) = (3, 2);

/// What to do when the main saturation of a classification stopped at its
/// memory ceiling (docs/LARGE-ONTOLOGIES.md).
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum LargeDecision {
    /// Nothing new: the ceiling was set by the caller or by a route, the
    /// automatic start is switched off (`KM_LARGE=0`), or the memory is unknown.
    Keep,
    /// Start the classification again with the large settings.
    Restart,
    /// The large settings would not raise the ceiling enough on this
    /// machine; they need about `need_gib` GiB of usable memory.
    NoRoom { need_gib: u64, have_gib: u64 },
    /// The large settings are in force and their ceiling was reached too.
    Exhausted { have_gib: u64 },
}

/// Pure form of [`large_decision`]. `limit_kib`: the ceiling that was reached.
pub(crate) fn compute_large_decision(
    limit_kib: u64,
    usable_bytes: Option<u64>,
    km_large: Option<&str>,
    large_active: bool,
    ceiling_set_by_caller: bool,
) -> LargeDecision {
    let Some(usable) = usable_bytes else {
        return LargeDecision::Keep;
    };
    let have_gib = usable >> 30;
    if large_active || km_large == Some("1") {
        return LargeDecision::Exhausted { have_gib };
    }
    if km_large == Some("0") || ceiling_set_by_caller {
        return LargeDecision::Keep;
    }
    let large_kib = (u128::from(usable) * 56 / 100 / 1024) as u64;
    let (num, den) = LARGE_RESTART_GAIN;
    if u128::from(large_kib) * u128::from(den) >= u128::from(limit_kib) * u128::from(num) {
        return LargeDecision::Restart;
    }
    // Smallest usable memory whose 56 % share is `num/den` times the ceiling.
    // On a machine of that size the default ceiling is the full 38 GiB.
    let ceiling_kib = limit_kib.max(DEFAULT_SATURATION_RSS_CAP_KIB);
    let need_kib = (u128::from(ceiling_kib) * u128::from(num) * 100).div_ceil(u128::from(den) * 56);
    LargeDecision::NoRoom { need_gib: need_kib.div_ceil(1 << 20) as u64, have_gib }
}

thread_local! {
    /// The ceiling (KiB) at which a saturation pass of this thread stopped.
    static RSS_LIMIT_HIT: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
    /// Set where the classification gives up for a new start with the large settings.
    static LARGE_RESTART_NOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static LARGE_RESTART_REASON: std::cell::Cell<&'static str> = const { std::cell::Cell::new("") };
}

/// Called by the saturation loop when it stops at its memory ceiling.
pub(crate) fn note_rss_limit_hit(limit_kib: u64) {
    RSS_LIMIT_HIT.with(|hit| hit.set(Some(limit_kib)));
}

pub(crate) fn clear_rss_limit_hit() {
    RSS_LIMIT_HIT.with(|hit| hit.set(None));
}

/// Whether the large settings are in force in this process.
pub(crate) fn large_settings_active() -> bool {
    std::env::var_os("KM_LARGE_ACTIVE").is_some() || std::env::var("KM_LARGE").is_ok_and(|v| v == "1")
}

/// A line for the person who started `km classify`. The worker's own standard
/// error is discarded unless `KM_TIMING` is set, so the line goes to the
/// standard error of the supervising process.
fn tell_user(line: &str) {
    if std::env::var_os("KM_TIMING").is_some() {
        eprintln!("BRIDGE-LARGE: {line}");
        return;
    }
    use std::io::Write;
    let supervisor = std::env::var(crate::cli::SUPERVISOR_PID_ENV).ok();
    let written = supervisor.and_then(|pid| {
        let mut file = std::fs::OpenOptions::new().append(true).open(format!("/proc/{pid}/fd/2")).ok()?;
        writeln!(file, "km: {line}").ok()
    });
    if written.is_none() {
        eprintln!("km: {line}");
    }
}

/// After the main saturation of a classification returned: `stopped` says
/// that it did not finish. Returns `true` when the classification must give
/// up now so that it is started again with the large settings
/// ([`take_large_restart`]). Otherwise it says once, where there is something
/// to say, why the large settings do not help on this machine.
/// `KM_LARGE_RESTART_TEST=1` (tests only) takes the new start after every
/// first main saturation, whatever its result.
pub(crate) fn large_restart_after_main_saturation(stopped: bool) -> bool {
    let hit = RSS_LIMIT_HIT.with(|hit| hit.take());
    let active = large_settings_active();
    if !active && std::env::var("KM_LARGE_HANDOFF_TEST").is_ok_and(|v| v == "1") {
        crate::orchestrate::handoff::offer("were left by the test switch");
    }
    if !active && std::env::var("KM_LARGE_RESTART_TEST").is_ok_and(|v| v == "1") {
        LARGE_RESTART_NOW.with(|now| now.set(true));
        return true;
    }
    let (true, Some(limit_kib)) = (stopped, hit) else {
        return false;
    };
    let usable = crate::mem::usable_memory_bytes();
    let gib = |kib: u64| kib as f64 / (1u64 << 20) as f64;
    let decision = compute_large_decision(
        limit_kib,
        usable,
        std::env::var("KM_LARGE").ok().as_deref(),
        active,
        std::env::var_os("KM_HT_SATURATION_RSS_GB").is_some(),
    );
    if matches!(decision, LargeDecision::Restart | LargeDecision::NoRoom { .. }) {
        // First the method for very large ontologies, which needs less memory
        // (`orchestrate::handoff`). Comes back if it is not tried.
        crate::orchestrate::handoff::offer(&format!("reached their memory ceiling ({:.1} GiB)", gib(limit_kib)));
    }
    match decision {
        LargeDecision::Keep => false,
        LargeDecision::Restart => {
            LARGE_RESTART_NOW.with(|now| now.set(true));
            true
        }
        LargeDecision::NoRoom { need_gib, have_gib } => {
            static TOLD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
            if !TOLD.swap(true, std::sync::atomic::Ordering::Relaxed) {
                tell_user(&format!(
                    "this ontology is too large for the first phase of the classification on this machine: it stopped at its \
                     memory ceiling of {:.1} GiB. With about {need_gib} GiB of memory or more KM classifies such an ontology much \
                     faster; this machine or job has {have_gib} GiB. Continuing without the result of that phase, which may \
                     take many times longer or not finish (docs/LARGE-ONTOLOGIES.md)",
                    gib(limit_kib)
                ));
            }
            false
        }
        LargeDecision::Exhausted { have_gib } => {
            static TOLD: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
            if !TOLD.swap(true, std::sync::atomic::Ordering::Relaxed) {
                tell_user(&format!(
                    "not enough memory: with the settings for large ontologies the first phase needs more than {:.1} GiB, that is a machine or job with more than {:.0} GiB; this one has {have_gib} GiB. Continuing without the result of that phase, which may take many times longer or not finish (docs/LARGE-ONTOLOGIES.md)",
                    gib(limit_kib),
                    (gib(limit_kib) / 0.56).ceil()
                ));
            }
            false
        }
    }
}

/// A class test of the first round ended without a result (its time budget,
/// as a rule) under the default settings. Returns `true` when the
/// classification must give up now and start again with the large settings:
/// they are not in force yet and not switched off (`KM_LARGE=0`), and the
/// caller set none of the two that matter for class tests. No memory
/// condition: these settings need no more memory than the default ones.
pub(crate) fn large_restart_after_unfinished_class_test() -> bool {
    if large_settings_active()
        || std::env::var("KM_LARGE").is_ok_and(|v| v == "0")
        || std::env::var_os("KM_HT_FREE_DISJUNCT").is_some()
        || std::env::var_os("KM_EXPORT_MODEL_ACTIVE").is_some()
    {
        return false;
    }
    crate::orchestrate::handoff::offer("gave up on a class test");
    LARGE_RESTART_REASON.with(|reason| reason.set("gave up on a class test"));
    LARGE_RESTART_NOW.with(|now| now.set(true));
    true
}

/// Whether the classification gave up for a new start; clears the mark, sets
/// the large settings ([`crate::routing::apply_large_ontology_settings`]) and
/// tells the user.
pub(crate) fn take_large_restart() -> bool {
    if !LARGE_RESTART_NOW.with(|now| now.replace(false)) {
        return false;
    }
    let reason = LARGE_RESTART_REASON.with(|reason| reason.replace(""));
    let before = saturation_rss_limit_kib();
    crate::routing::apply_large_ontology_settings();
    std::env::set_var("KM_LARGE_ACTIVE", "1");
    let gib = |kib: Option<u64>| kib.map_or(0.0, |kib| kib as f64 / (1u64 << 20) as f64);
    let reason = if reason.is_empty() {
        format!("reached their memory ceiling ({:.1} GiB)", gib(before))
    } else {
        reason.to_string()
    };
    tell_user(&format!(
        "the default settings {reason}; starting again with the settings for large ontologies \
         (memory ceiling of the first phase {:.1} GiB; docs/LARGE-ONTOLOGIES.md)",
        gib(saturation_rss_limit_kib())
    ));
    true
}

/// Cached `KM_SAT_ADD_TRACE=<concept index>` watch target (`None` = off).
pub(crate) fn sat_add_trace_watch() -> Option<usize> {
    static WATCH: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *WATCH.get_or_init(|| {
        std::env::var_os("KM_SAT_ADD_TRACE")
            .and_then(|value| value.to_string_lossy().parse::<usize>().ok())
    })
}

// These diagnostics sit in rule-application and label-insertion hot paths.
// Read each immutable CLI environment setting once: ore_ont_3215 performs
// roughly 187 million insertion attempts, so even a disabled `getenv` per
// attempt dominates the actual Konclude rule work.
macro_rules! cached_sat_debug_tag {
    ($function:ident, $variable:literal) => {
        pub(crate) fn $function() -> Option<i64> {
            static TAG: std::sync::OnceLock<Option<i64>> = std::sync::OnceLock::new();
            *TAG.get_or_init(|| {
                std::env::var_os($variable)
                    .and_then(|value| value.to_string_lossy().parse::<i64>().ok())
            })
        }
    };
}

cached_sat_debug_tag!(sat_add_trace_tag, "KM_SAT_ADD_TRACE_TAG");
cached_sat_debug_tag!(sat_copy_debug_tag, "KM_SAT_COPY_DEBUG_TAG");
cached_sat_debug_tag!(sat_final_debug_tag, "KM_SAT_FINAL_DEBUG_TAG");
cached_sat_debug_tag!(sat_init_debug_tag, "KM_SAT_INIT_DEBUG_TAG");
cached_sat_debug_tag!(sat_link_debug_tag, "KM_SAT_LINK_DEBUG_TAG");
cached_sat_debug_tag!(sat_or_debug_tag, "KM_SAT_OR_DEBUG_TAG");
cached_sat_debug_tag!(sat_status_debug_tag, "KM_SAT_STATUS_DEBUG_TAG");
cached_sat_debug_tag!(sat_common_debug_tag, "KM_SAT_COMMON_DEBUG_TAG");

pub(crate) fn sat_common_debug_operands() -> &'static std::collections::BTreeSet<i64> {
    static OPERANDS: std::sync::OnceLock<std::collections::BTreeSet<i64>> =
        std::sync::OnceLock::new();
    OPERANDS.get_or_init(|| {
        std::env::var_os("KM_SAT_COMMON_DEBUG_OPERANDS")
            .into_iter()
            .flat_map(|value| {
                value
                    .to_string_lossy()
                    .split(',')
                    .filter_map(|part| part.trim().parse::<i64>().ok())
                    .collect::<Vec<_>>()
            })
            .collect()
    })
}

pub(crate) fn sat_clash_backtrace_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("KM_SAT_CLASH_BT").is_some())
}

// W4 method-batch units SAT u01..u12 (the ~195 apply*Rule / driver / node-init /
// ATMOST-merging / critical-concept / extension-propagation / cache-handoff
// method bodies — see manifest/03-saturation-calc.md). Reconciled in W4-reconcile.
pub mod s01;
pub mod s02;
pub mod s03;
pub mod s04;
pub mod s05;
pub mod s06;
pub mod s07;
pub mod s08;
pub mod s09;
pub mod s10;
pub mod s11;
pub mod s12;
pub mod w6_lane; // w6: whole automaton sets move along edges (lane mode 3)
pub mod w4_sets; // w4: hash-consed automaton-state sets (measurement prototype)

// W4-RECONCILE: minimal PORT-PENDING sibling stubs (the cross-unit `self.foo(...)`
// calls defined in no s-unit). See completion/pending.rs for the W3 twin.
pub mod pending;

#[cfg(test)]
mod rss_limit_tests {
    use super::{compute_saturation_rss_limit_kib, DEFAULT_SATURATION_RSS_CAP_KIB};

    #[test]
    fn large_settings_start_only_with_a_clearly_higher_ceiling() {
        use super::{compute_large_decision as decide, LargeDecision::*};
        let gib = 1u64 << 30;
        let cap = DEFAULT_SATURATION_RSS_CAP_KIB;
        let default_limit = |usable: u64| compute_saturation_rss_limit_kib(None, Some(usable)).unwrap();
        // The benchmark sizes: nothing changes.
        assert_eq!(decide(default_limit(20 * gib), Some(20 * gib), None, false, false), NoRoom { need_gib: 102, have_gib: 20 });
        assert_eq!(decide(default_limit(64 * gib), Some(64 * gib), None, false, false), NoRoom { need_gib: 102, have_gib: 64 });
        assert_eq!(decide(cap, Some(70 * gib), None, false, false), NoRoom { need_gib: 102, have_gib: 70 });
        assert_eq!(decide(cap, Some(96 * gib), None, false, false), NoRoom { need_gib: 102, have_gib: 96 });
        // Enough memory: a new start.
        for usable in [102 * gib, 128 * gib, 200 * gib, 1024 * gib] {
            assert_eq!(decide(cap, Some(usable), None, false, false), Restart, "{usable}");
        }
        // Switched off, a ceiling of the caller or of a route, memory unknown.
        assert_eq!(decide(cap, Some(200 * gib), Some("0"), false, false), Keep);
        assert_eq!(decide(14 << 20, Some(200 * gib), None, false, true), Keep);
        assert_eq!(decide(cap, None, None, false, false), Keep);
        // Never a second new start.
        assert_eq!(decide(112 << 20, Some(200 * gib), None, true, false), Exhausted { have_gib: 200 });
        assert_eq!(decide(35 << 20, Some(64 * gib), Some("1"), false, false), Exhausted { have_gib: 64 });
    }

    #[test]
    fn default_rss_limit_scales_below_ht_race_cap_and_caps_at_38_gib() {
        let gib = 1024u64 * 1024 * 1024;
        // 20 GiB container -> 56% = 11.2 GiB (< 12 GiB HT race cap)
        assert_eq!(
            compute_saturation_rss_limit_kib(None, Some(20 * gib)),
            Some((20u64 * 1024 * 1024 * 56) / 100)
        );
        // 64 GiB container -> 56% = 35.84 GiB (> 34.3 GiB mondo, < 38.4 GiB HT race cap)
        assert_eq!(
            compute_saturation_rss_limit_kib(None, Some(64 * gib)),
            Some((64u64 * 1024 * 1024 * 56) / 100)
        );
        // 70 GiB Slurm allocation (56% = 39.2 GiB) and 512 GiB uncapped node both cap at 38 GiB
        // (< 42 GiB HT race cap on 70 GiB)
        assert_eq!(
            compute_saturation_rss_limit_kib(None, Some(70 * gib)),
            Some(DEFAULT_SATURATION_RSS_CAP_KIB)
        );
        assert_eq!(
            compute_saturation_rss_limit_kib(None, Some(512 * gib)),
            Some(DEFAULT_SATURATION_RSS_CAP_KIB)
        );
        assert_eq!(compute_saturation_rss_limit_kib(None, None), None);
    }

    #[test]
    fn env_override_accepts_positive_or_disables_with_zero() {
        let gib = 1024u64 * 1024 * 1024;
        assert_eq!(
            compute_saturation_rss_limit_kib(Some("12.5"), Some(70 * gib)),
            Some((12.5 * 1024.0 * 1024.0) as u64)
        );
        assert_eq!(compute_saturation_rss_limit_kib(Some("0"), Some(70 * gib)), None);
        assert_eq!(compute_saturation_rss_limit_kib(Some("-1"), Some(70 * gib)), None);
    }
}
