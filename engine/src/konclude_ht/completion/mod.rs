//! `completion` — the SROIQ hypertableau completion engine
//! (Konclude `Source/Reasoner/Kernel/Algorithm/`).
//!
//! Layer 7 of the type-dependency DAG (`manifest/00-type-dag.md`): the per-thread
//! algorithm context (`CCalculationAlgorithmContext` /
//! `CCalculationAlgorithmContextBase`) and the completion task-handle algorithm
//! (`CCalculationTableauCompletionTaskHandleAlgorithm`) that drives every
//! `apply*Rule` over the `process/` completion-graph data model.
//!
//! W3 ports the STRUCT DEFINITIONS (member fields) here; the ~450 method bodies
//! land later as the `u01..u36` batches (see `manifest/01-completion-methods.md`).
//!
//! KONCLUDE-PORT-NOTE[ownership]: unlike the `model/` and `process/` layers, the
//! context and the algorithm are NOT arena-allocated — Konclude holds exactly one
//! of each PER WORKER THREAD (created in `createCalculationAlgorithmContext`).
//! They are therefore plain owned Rust structs, not `Id<T>`-addressed arena
//! elements; there are no completion-layer id aliases.

pub(crate) mod branch_census;
pub mod algorithm; // W3: CCalculationTableauCompletionTaskHandleAlgorithm — fields
pub mod clash; // W3c: clash/stop propagation (CCalculation{Clash,Stop}ProcessingException)
pub mod computed_cons_handler; // W129: CComputedConsequencesCacheHandler type-write queueing
pub mod context; // W3: CCalculationAlgorithmContext{,Base} — the per-thread context
pub mod dependency_factory;
pub mod grounding; // W44: CConceptNominalSchemaGroundingHandler helper methods
pub mod native_rules; // Lazy/semi-naive DL-safe rule execution over live nominals
pub mod satexp_absorb; // satisfiable-cached absorption gates (docs/HYBRID-CB-HT.md section 23)
pub mod satexp_trace; // diagnostic: KM_HT_SATEXP_TRACE (docs/HYBRID-CB-HT.md section 23)
pub mod sat_node_exp_handler; // W128: CSaturationNodeExpansionCacheHandler concept-unsat queueing
pub mod strategy; // W3: Strategy/ rule-application priority + cache-retrieval policies
pub mod stubs; // W3: Algorithm-layer not-yet-ported placeholder markers // W3c: the create*Dependency allocator (CDependencyFactory)
pub mod unsat_handler; // W120: CUnsatisfiableCacheHandler memo/precheck slices

// W3 method-batch units u01..u36 (the apply*Rule engine bodies). Wired by the
// W3-RECONCILE integrator; cross-unit disagreements reconciled in pending.rs.
pub mod pending;
pub mod u01;
pub mod u02;
pub mod u03;
pub mod u04;
pub mod u05;
pub mod u06;
pub mod u07;
pub mod u08;
pub mod u09;
pub mod u10;
pub mod u11;
pub mod u12;
pub mod u13;
pub mod u14;
pub mod u15;
pub mod u16;
pub mod u17;
pub mod u18;
pub mod u19;
pub mod u20;
pub mod u21;
pub mod u22;
pub mod u23;
pub mod u24;
pub mod u25;
pub mod u26;
pub mod u27;
pub mod u28;
pub mod u29;
pub mod u30;
pub mod u31;
pub mod u32;
pub mod u33;
pub mod u34;
pub mod u35;
pub mod u36; // W3-RECONCILE: minimal PORT-PENDING sibling stubs (api gaps)

// ---------------------------------------------------------------------------
// Cached diagnostic environment gates.
//
// The `apply*Rule` / label-insertion bodies below are the completion hot path:
// `add_concept_to_individual*`, `insert_concepts_to_individual_concept_set`,
// `create_successor_individual` and the clash/OR sites run once per concept
// addition. A CLI-only diagnostic must not cost a `getenv` there.
// `std::env::var` additionally takes the process-wide environment lock and
// allocates a `String` on every call, and the KPSet classification phase makes
// hundreds of millions of those additions (ore_ont_3215: 18,323 satisfiability
// jobs over a 54,974-class terminology). The environment is immutable for the
// life of a worker, so read each setting once — the same treatment
// `saturation/mod.rs` already gives its own hot-path gates.
//
// Semantics are unchanged: every accessor returns exactly what the inline
// `std::env::var*` call returned, only without repeating the lookup.
// ---------------------------------------------------------------------------

macro_rules! cached_completion_flag {
    ($function:ident, $variable:literal) => {
        /// Cached `is_some()` gate for the identically named environment
        /// variable (looked up once — the call sites are hot-path).
        pub(crate) fn $function() -> bool {
            static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            *ON.get_or_init(|| std::env::var_os($variable).is_some())
        }
    };
}

cached_completion_flag!(bridge_progress_enabled, "KM_BRIDGE_PROGRESS");
cached_completion_flag!(automat_rest_link_disabled, "KM_HT_NO_AUTOMAT_REST_LINK");
/// Opt-in for the certificate writer: graphs without satisfiable-cache
/// blocking (`KM_HT_CERT_NO_SATCACHE_BLOCKING`).
cached_completion_flag!(cert_no_satcache_blocking, "KM_HT_CERT_NO_SATCACHE_BLOCKING");
/// Konclude's restricted automaton re-fire (cpp 9662-9700): a state re-fired
/// for one freshly installed link propagates over that link only. On by
/// default since 2026-11-02 (docs/HYBRID-CB-HT.md section 17 argues it
/// derives the same closure as the all-successors arm);
/// `KM_HT_NO_AUTOMAT_REST_LINK=1` restores the all-successors re-fire.
pub(crate) fn automat_rest_link_enabled() -> bool {
    !automat_rest_link_disabled()
}
cached_completion_flag!(stop_trace_enabled, "KM_HT_STOP_TRACE");
cached_completion_flag!(blocking_scan_trace_enabled, "KM_HT_BLOCKING_SCAN_TRACE");
cached_completion_flag!(automat_rest_link_audit_enabled, "KM_HT_AUTOMAT_REST_LINK_AUDIT");
cached_completion_flag!(automat_rest_link_drop_enabled, "KM_HT_AUTOMAT_REST_LINK_DROP");
cached_completion_flag!(automat_closure_audit_enabled, "KM_HT_AUTOMAT_CLOSURE_AUDIT");
cached_completion_flag!(graph_dump_enabled, "KM_HT_GRAPH_DUMP");
// Diagnostic: print every blocking test (pair, labels, result).
cached_completion_flag!(block_test_trace_enabled, "KM_HT_BLOCK_TEST_TRACE");
// Diagnostic (docs/KONCLUDE-RUST-REFINEMENT.md, stale blocks): retest the
// blocked status of a node at every check, as if its blocker had changed.
cached_completion_flag!(block_retest_always_enabled, "KM_HT_BLOCK_RETEST_ALWAYS");
/// Bits of the blocker candidate search repair (u20.rs). All on by default;
/// `KM_HT_BLOCK_SEARCH_FIX=<mask>` selects bits, `0` restores the 2.1.2 search.
///  1 = the testing node is always entered into the lazy candidate map;
///  2 = the "unchanged since my last search" filter is used only when every
///      earlier rejection was a label-only one;
///  4 = the node-switch lower bound of the lazy map update also covers the
///      switch period in which the previous update ran.
pub(crate) const BLOCK_FIX_INSERT_TESTING: u32 = 1;
pub(crate) const BLOCK_FIX_FILTER_VALIDITY: u32 = 2;
pub(crate) const BLOCK_FIX_SWITCH_BOUND: u32 = 4;
/// 8 = a map update for a testing node below the valid range also rescans the
///     nodes above it (the stored tag covers the whole map) and does not raise
///     the valid range over a node it has not scanned.
pub(crate) const BLOCK_FIX_SCAN_TOP: u32 = 8;
/// 16 = the former blocker is left out of a candidate search only if the
///      continue test evaluated the blocking predicate on it.
pub(crate) const BLOCK_FIX_FORMER_BLOCKER: u32 = 16;
pub(crate) fn block_search_fix(bit: u32) -> bool {
    static MASK: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    *MASK.get_or_init(|| {
        std::env::var("KM_HT_BLOCK_SEARCH_FIX")
            .ok()
            .and_then(|v| v.trim().parse::<u32>().ok())
            .unwrap_or(u32::MAX)
    }) & bit
        != 0
}
// Diagnostic: after every candidate search that finds no blocker, test ALL
// earlier nodes and report a blocker the search did not offer (`BLOCK-MISS`).
cached_completion_flag!(block_search_verify_enabled, "KM_HT_BLOCK_SEARCH_VERIFY");
// Diagnostic: counters of the candidate search, printed at powers of two.
cached_completion_flag!(block_search_stats_enabled, "KM_HT_BLOCK_SEARCH_STATS");
pub(crate) static BLOCK_SEARCH_STATS: [std::sync::atomic::AtomicU64; 8] = [
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
];
/// 0 searches (initialization-concept path), 1 candidates iterated,
/// 2 predicate calls, 3 skipped by the filter, 4 searches with the filter
/// usable, 5 map updates, 6 nodes scanned by map updates, 7 linked searches.
pub(crate) fn block_search_stat(slot: usize, n: u64) {
    if !block_search_stats_enabled() {
        return;
    }
    use std::sync::atomic::Ordering::Relaxed;
    let v = BLOCK_SEARCH_STATS[slot].fetch_add(n, Relaxed) + n;
    if slot == 0 && (v.is_power_of_two() || v % 1_000_000 == 0) {
        let g = |i: usize| BLOCK_SEARCH_STATS[i].load(Relaxed);
        eprintln!(
            "BLOCK-SEARCH-STATS init_searches={} iterated={} tested={} filtered={} filter_usable={} map_updates={} map_scanned={} linked_searches={}",
            g(0), g(1), g(2), g(3), g(4), g(5), g(6), g(7)
        );
    }
}
cached_completion_flag!(satexp_trace_enabled, "KM_HT_SATEXP_TRACE");
cached_completion_flag!(atmost_rearm_disabled, "KM_HT_DIAG_NO_ATMOST_REARM");
cached_completion_flag!(automat_rest_link_audit_detail, "KM_HT_AUTOMAT_REST_LINK_AUDIT_DETAIL");

/// One operand the all-successors arm adds outside a restricted link
/// (`KM_HT_AUTOMAT_REST_LINK_AUDIT`). Printed at the first miss and at exit
/// of the worker through [`automat_rest_link_audit_report`].
pub(crate) fn automat_rest_link_audit_miss() {
    let n = AUTOMAT_REST_LINK_AUDIT_MISSES.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
    if n == 1 || n.is_power_of_two() {
        eprintln!("AUTOMAT-REST-LINK-AUDIT misses={n}");
    }
}
/// One automaton re-fire restricted to a link (counted under
/// `KM_HT_AUTOMAT_REST_LINK_AUDIT` only, printed at powers of two).
pub(crate) fn automat_rest_link_refire() {
    if !automat_rest_link_audit_enabled() {
        return;
    }
    let n = AUTOMAT_REST_LINK_REFIRES.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1;
    if n.is_power_of_two() {
        eprintln!("AUTOMAT-REST-LINK-AUDIT refires={n} misses={}",
            AUTOMAT_REST_LINK_AUDIT_MISSES.load(std::sync::atomic::Ordering::Relaxed));
    }
}
/// `KM_HT_BRANCH_CENSUS=<n>` (diagnostic, off by default): report the branches
/// and node states of every class probe with at least `n` nodes.
pub(crate) fn branch_census_limit() -> Option<usize> {
    static LIMIT: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *LIMIT.get_or_init(|| std::env::var("KM_HT_BRANCH_CENSUS").ok()?.trim().parse().ok())
}

pub(crate) static AUTOMAT_REST_LINK_REFIRES: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
pub(crate) static AUTOMAT_REST_LINK_AUDIT_MISSES: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);
cached_completion_flag!(bridge_phase_timing_enabled, "KM_BRIDGE_PHASE_TIMING");

/// Cap on the drive iterations of one completion run (`u02.rs`), looked up
/// once. `KM_HT_MAX_DRIVE_ITERATIONS` raises it for measurement; an overrun
/// still stops the drive, so the value never changes an answer.
pub(crate) fn max_drive_iterations() -> u64 {
    static CAP: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *CAP.get_or_init(|| {
        std::env::var("KM_HT_MAX_DRIVE_ITERATIONS")
            .ok()
            .and_then(|value| value.parse().ok())
            .unwrap_or(25_000_000)
    })
}
/// Number of applied rules between two pauses of the saturation loop, 80 as in
/// Konclude. `KM_HT_TASK_SLICE_RULES` changes it for tests: a pause only
/// publishes the caches, so its position must never change an answer.
pub(crate) fn task_slice_rules() -> i64 {
    static RULES: std::sync::OnceLock<i64> = std::sync::OnceLock::new();
    *RULES.get_or_init(|| {
        std::env::var("KM_HT_TASK_SLICE_RULES")
            .ok()
            .and_then(|value| value.parse().ok())
            .filter(|rules| *rules > 0)
            .unwrap_or(80)
    })
}
cached_completion_flag!(ht_singleton_scan_after_merge_enabled, "KM_HT_SINGLETON_SCAN_AFTER_MERGE");
cached_completion_flag!(bridge_base_audit_enabled, "KM_BRIDGE_BASE_AUDIT");
cached_completion_flag!(bridge_search_log_enabled, "KM_BRIDGE_SEARCH_LOG");
cached_completion_flag!(bridge_dump_clash_enabled, "KM_BRIDGE_DUMP_CLASH");
cached_completion_flag!(bridge_dump_dep_chain_enabled, "KM_BRIDGE_DUMP_DEP_CHAIN");
cached_completion_flag!(bridge_watch_merge_enabled, "KM_BRIDGE_WATCH_MERGE");
cached_completion_flag!(bridge_watch_singleton_enabled, "KM_BRIDGE_WATCH_SINGLETON");
cached_completion_flag!(bridge_watch_atmost_enabled, "KM_BRIDGE_WATCH_ATMOST");
cached_completion_flag!(bridge_cache_debug_enabled, "KM_BRIDGE_CACHE_DEBUG");
cached_completion_flag!(sat_absorb_debug_enabled, "KM_SAT_ABSORB_DEBUG");
cached_completion_flag!(sat_no_root_initialization, "KM_HT_NO_SAT_ROOT_INITIALIZATION");
cached_completion_flag!(sat_no_successor_label_replay, "KM_HT_NO_SAT_SUCCESSOR_LABEL_REPLAY");
cached_completion_flag!(ht_or_trace_enabled, "KM_HT_OR_TRACE");
cached_completion_flag!(ht_ddb_no_skip_enabled, "KM_HT_DDB_NO_SKIP");
cached_completion_flag!(ht_atmost_rest_enabled, "KM_HT_ATMOST_REST");
cached_completion_flag!(atmost_all_pairs_enabled, "KM_HT_ATMOST_ALL_PAIRS");
cached_completion_flag!(ht_no_nn_rule, "KM_HT_NO_NN_RULE");
// The two changes of docs/HYBRID-CB-HT.md section 25 to optimized blocking
// (`u19.rs`), each with its own negative-control switch;
// `KM_HT_NO_SAT578_FIX=1` turns both off.
cached_completion_flag!(no_sat578_fix, "KM_HT_NO_SAT578_FIX");
/// `KM_HT_SAT578_GUARD_TRACE=PATH`: create the file PATH (and print
/// `KM-SAT578-GUARD-FIRED` to stderr) once per process when a section 25
/// guard refuses something that the base accepted: a c-block in B6, a
/// nominal neighbour or a merged ghost in B4a. A file, because the automatic
/// route runs the bridge in worker processes whose stderr is not kept. A run
/// that never fires computes what the base computes.
pub(crate) fn sat578_guard_fired() {
    static ONCE: std::sync::Once = std::sync::Once::new();
    static PATH: std::sync::OnceLock<Option<std::ffi::OsString>> = std::sync::OnceLock::new();
    if let Some(path) = PATH.get_or_init(|| std::env::var_os("KM_HT_SAT578_GUARD_TRACE")) {
        ONCE.call_once(|| {
            eprintln!("KM-SAT578-GUARD-FIRED");
            let _ = std::fs::write(path, b"fired\n");
        });
    }
}
/// `KM_CLASH_SET_COMPARE=<file>`, read once: the report file of the clash
/// explanation compare mode (`u08::clash_set_compare`).
pub(crate) fn clash_set_compare_path() -> Option<&'static std::ffi::OsStr> {
    static PATH: std::sync::OnceLock<Option<std::ffi::OsString>> = std::sync::OnceLock::new();
    PATH.get_or_init(|| std::env::var_os("KM_CLASH_SET_COMPARE")).as_deref()
}
cached_completion_flag!(no_b6_collision_guard, "KM_HT_NO_B6_COLLISION_GUARD");
cached_completion_flag!(no_b4a_nominal_guard, "KM_HT_NO_B4A_NOMINAL_GUARD");
/// `KM_HT_NO_B6_COLLISION_GUARD=1`: B6 keeps a successor in `C` c-blocked
/// under `not (<=n R.C)` at the parent without the collision test, as
/// Konclude does.
pub(crate) fn ht_no_b6_collision_guard() -> bool {
    no_sat578_fix() || no_b6_collision_guard()
}
/// `KM_HT_NO_B4A_NOMINAL_GUARD=1`: no test of the number restrictions of
/// nominals next to the blocker (`nominals_allow_block`, u19), and B4a counts
/// ghosts of nodes merged into a nominal, as Konclude does.
pub(crate) fn ht_no_b4a_nominal_guard() -> bool {
    no_sat578_fix() || no_b4a_nominal_guard()
}
cached_completion_flag!(ht_nn_trace_enabled, "KM_HT_NN_TRACE");
// Negative control: blocks are accepted without the conditions 1 and 2 of
// `nominals_allow_block` (u19) on c-blocks and a-blocks.
cached_completion_flag!(ht_no_nominal_block_test, "KM_HT_NO_NOMINAL_BLOCK_TEST");
// Runs the full test on every block that the retained-base shortcut skips
// (u19 `ht_refuse_invalid_blocks`) and aborts the process on a difference.
cached_completion_flag!(ht_verify_base_blocks, "KM_HT_VERIFY_BASE_BLOCKS");

/// File that receives the results of `KM_HT_VERIFY_BASE_BLOCKS` (`KM_HT_VERIFY_LOG`).
pub(crate) fn ht_verify_log() -> Option<&'static std::ffi::OsStr> {
    static LOG: std::sync::OnceLock<Option<std::ffi::OsString>> = std::sync::OnceLock::new();
    LOG.get_or_init(|| std::env::var_os("KM_HT_VERIFY_LOG")).as_deref()
}
cached_completion_flag!(ht_nn_distinct_first, "KM_HT_NN_DISTINCT_FIRST");

/// Shared O(n) all-different evidence for counted successor sets (`>= 128`).
/// Enabled by default (semantically equivalent to explicit pairwise
/// `DistinctEdge`s with lazy clash materialization). Set
/// `KM_NO_COMPACT_DISTINCT_GROUPS=1` or `KM_COMPACT_DISTINCT_GROUPS=0` to
/// force explicit pairwise edges.
pub(crate) fn compact_distinct_groups_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        if std::env::var_os("KM_NO_COMPACT_DISTINCT_GROUPS")
            .is_some_and(|v| !v.is_empty() && v != "0")
        {
            return false;
        }
        if std::env::var_os("KM_COMPACT_DISTINCT_GROUPS").is_some_and(|v| v == "0") {
            return false;
        }
        true
    })
}

/// `KM_HT_SATEXP_EXACT=0` restores the entry handling of Konclude 0.7.0 and
/// KM 2.1.2 in the satisfiable expander cache (negative control; it loses
/// subsumptions). Default: marks and extensions only for the exact label.
pub(crate) fn satexp_exact_entries_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| !std::env::var_os("KM_HT_SATEXP_EXACT").is_some_and(|v| v == "0"))
}

/// Cached value of `KM_HT_SATEXP_ABSORB_LEGACY` (diagnostic, read by
/// `satexp_absorb`; docs/HYBRID-CB-HT.md section 23), looked up once: its
/// readers sit on the at-most, existential and replay rule paths.
pub(crate) fn satexp_absorb_legacy_value() -> Option<&'static str> {
    static VALUE: std::sync::OnceLock<Option<String>> = std::sync::OnceLock::new();
    VALUE
        .get_or_init(|| std::env::var("KM_HT_SATEXP_ABSORB_LEGACY").ok())
        .as_deref()
}

macro_rules! cached_completion_i64 {
    ($function:ident, $variable:literal) => {
        /// Cached numeric watch target for the identically named environment
        /// variable (`None` = unset or unparsable), looked up once.
        pub(crate) fn $function() -> Option<crate::konclude_ht::model::Cint64> {
            static VALUE: std::sync::OnceLock<Option<crate::konclude_ht::model::Cint64>> =
                std::sync::OnceLock::new();
            *VALUE.get_or_init(|| {
                std::env::var_os($variable).and_then(|value| {
                    value
                        .to_string_lossy()
                        .parse::<crate::konclude_ht::model::Cint64>()
                        .ok()
                })
            })
        }
    };
}

cached_completion_i64!(bridge_watch_tag, "KM_BRIDGE_WATCH_TAG");
cached_completion_i64!(bridge_watch_negtag, "KM_BRIDGE_WATCH_NEGTAG");
cached_completion_i64!(bridge_watch_node, "KM_BRIDGE_WATCH_NODE");
cached_completion_i64!(bridge_ddb_trace_limit, "KM_BRIDGE_DDB_TRACE");
cached_completion_i64!(sat_label_debug_tag, "KM_SAT_LABEL_DEBUG_TAG");

macro_rules! cached_completion_u64 {
    ($function:ident, $variable:literal, $default:expr) => {
        /// Cached numeric limit for the identically named environment variable
        /// (`$default` when unset or unparsable), looked up once.
        pub(crate) fn $function() -> u64 {
            static VALUE: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
            *VALUE.get_or_init(|| {
                std::env::var_os($variable)
                    .and_then(|value| value.to_string_lossy().parse::<u64>().ok())
                    .unwrap_or($default)
            })
        }
    };
}

cached_completion_u64!(bridge_max_drives, "KM_BRIDGE_MAX_DRIVES", u64::MAX);
cached_completion_u64!(bridge_search_log_limit, "KM_BRIDGE_SEARCH_LOG", 0);
cached_completion_u64!(bridge_dump_clash_limit, "KM_BRIDGE_DUMP_CLASH_LIMIT", 8);

/// Cached `KM_SAT_CACHE_TRACE_TAG=<tag>[,<tag>...]` watch list (empty = off).
pub(crate) fn sat_cache_trace_tags() -> &'static [crate::konclude_ht::model::Cint64] {
    static TAGS: std::sync::OnceLock<Vec<crate::konclude_ht::model::Cint64>> =
        std::sync::OnceLock::new();
    TAGS.get_or_init(|| {
        std::env::var_os("KM_SAT_CACHE_TRACE_TAG")
            .map(|spec| {
                spec.to_string_lossy()
                    .split(',')
                    .filter_map(|tag| tag.parse::<crate::konclude_ht::model::Cint64>().ok())
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default()
    })
}

#[cfg(test)]
mod cached_gate_test {
    /// The diagnostics are opt-in, so an unconfigured run must take the cheap
    /// path at every gate the rule bodies now consult.
    #[test]
    fn cached_gates_are_off_without_the_environment() {
        let _test_env = crate::test_env::read();
        assert!(!super::bridge_progress_enabled());
        assert!(!super::bridge_search_log_enabled());
        assert!(!super::bridge_dump_clash_enabled());
        assert!(!super::bridge_dump_dep_chain_enabled());
        assert!(!super::bridge_watch_merge_enabled());
        assert!(!super::bridge_watch_singleton_enabled());
        assert!(!super::bridge_watch_atmost_enabled());
        assert!(!super::bridge_cache_debug_enabled());
        assert!(!super::sat_absorb_debug_enabled());
        assert!(!super::ht_or_trace_enabled());
        assert!(!super::ht_ddb_no_skip_enabled());
        assert!(!super::ht_atmost_rest_enabled());
        assert_eq!(super::bridge_watch_tag(), None);
        assert_eq!(super::bridge_watch_negtag(), None);
        assert_eq!(super::bridge_watch_node(), None);
        assert_eq!(super::sat_label_debug_tag(), None);
        assert!(super::sat_cache_trace_tags().is_empty());
        assert_eq!(super::bridge_max_drives(), u64::MAX);
        assert_eq!(super::bridge_search_log_limit(), 0);
    }
}

#[cfg(test)]
mod classify_test;
#[cfg(test)]
mod selftest; // W5: the first behavioural run — trivial consistency verdicts // W13: classification via consistency (subsumption = unsat probe)
