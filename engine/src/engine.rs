//! The disjunctive context calculus engine (single-threaded), a faithful port
//! of Sequoia's `context/Context.scala`, `context/Rules.scala`, and
//! `context/ContextState.scala`.
//!
//! Rules implemented: Core, Hyper, Pred, Succ, Eq, Ineq, Elim (redundancy).
//! Expansion strategy: a *pay-as-you-go* strategy — one successor context per
//! function symbol `f` (`successor_for`), instead of the trivial strategy's
//! single shared empty-core context for every anonymous successor.  Both are
//! sound and complete (the trivial one is Simančík et al.); the per-`f` variant
//! avoids piling every existential's successor into one context, which is what
//! blows up under disjunction (≈45× on a distinct-skolem disjunctive stress
//! test). Lean proves the abstract rule soundness, and generated validation
//! examples are accepted by the term-certificate checker. The production CB
//! worker does not yet have a mandatory checker boundary; that work is tracked
//! in `docs/CB-CERTIFICATION.md`. Abstract type-level completeness is developed
//! in `lean/ContextCalculus/CompletenessStrategy.lean`, but its representation
//! refinement to this context-clause implementation remains open. The flag-gated nominal
//! extension implements Join, r-Succ, r-Pred, and Nom; its soundness lemmas and
//! finite covering bound live in `lean/ContextCalculus/Nominals.lean`.

use std::collections::{BTreeSet, VecDeque};
use std::hash::{BuildHasher, BuildHasherDefault, Hasher};
use std::sync::Arc;

use serde::Serialize;
use smallvec::SmallVec;
use thin_vec::ThinVec;

use crate::calc::*;
use crate::clause::*;

// The CB state is dominated by maps and sets keyed by compact interned ids,
// predicates, terms, and small tuples of those values. SipHash's collision
// resistance is unnecessary for these trusted, internally generated keys and
// costs several rounds per lookup. Use the same deterministic FxHash-style
// multiply-rotate hasher as the EL completion engine.
#[derive(Default)]
struct FxHasher {
    hash: u64,
}

const FX_SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl FxHasher {
    #[inline]
    fn add(&mut self, value: u64) {
        self.hash = (self.hash.rotate_left(5) ^ value).wrapping_mul(FX_SEED);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.add(byte as u64);
        }
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.add(value as u64);
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.add(value);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.add(value as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.hash
    }
}

type FxBuild = BuildHasherDefault<FxHasher>;
type HashMap<K, V> = std::collections::HashMap<K, V, FxBuild>;
type HashSet<T> = std::collections::HashSet<T, FxBuild>;

/// Compact posting list for the per-context head indexes. Most keys resolve to
/// one or two clause ids. Keeping those ids beside a thin spill vector makes
/// the common posting 16 bytes, versus 24 bytes for `SmallVec<[u32; 2]>`.
/// `ThinVec` stores its length and capacity with its data, so wider postings
/// still need only one allocation.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Posting {
    inline: [u32; 2],
    spill: ThinVec<u32>,
}

impl Default for Posting {
    fn default() -> Self {
        Self {
            inline: [u32::MAX; 2],
            spill: ThinVec::new(),
        }
    }
}

impl Posting {
    #[inline]
    fn has_spill(&self) -> bool {
        self.inline[0] == u32::MAX && self.inline[1] != u32::MAX
    }

    #[inline]
    fn push(&mut self, value: u32) {
        debug_assert_ne!(value, u32::MAX);
        if self.has_spill() {
            self.spill.push(value);
        } else if self.inline[0] == u32::MAX {
            self.inline[0] = value;
        } else if self.inline[1] == u32::MAX {
            self.inline[1] = value;
        } else {
            self.spill.extend_from_slice(&self.inline);
            self.spill.push(value);
            self.inline = [u32::MAX, 0];
        }
    }

    #[inline]
    fn as_slice(&self) -> &[u32] {
        if self.inline[0] == u32::MAX {
            if self.inline[1] == u32::MAX {
                &self.inline[..0]
            } else {
                self.spill.as_slice()
            }
        } else if self.inline[1] == u32::MAX {
            &self.inline[..1]
        } else {
            &self.inline
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.as_slice().len()
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.inline == [u32::MAX; 2]
    }

    #[inline]
    fn heap_capacity(&self) -> usize {
        self.spill.capacity()
    }

    fn retain(&mut self, mut keep: impl FnMut(&u32) -> bool) {
        if self.has_spill() {
            self.spill.retain(&mut keep);
            if self.spill.len() <= 2 {
                self.inline = [u32::MAX; 2];
                for (slot, value) in self.inline.iter_mut().zip(self.spill.iter().copied()) {
                    *slot = value;
                }
                self.spill = ThinVec::new();
            }
            return;
        }
        let mut retained = [u32::MAX; 2];
        let mut len = 0;
        for value in self.inline.into_iter().take_while(|v| *v != u32::MAX) {
            if keep(&value) {
                retained[len] = value;
                len += 1;
            }
        }
        self.inline = retained;
    }
}

impl std::ops::Deref for Posting {
    type Target = [u32];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

/// Remove one clause id from a `worked_off` head-index posting, dropping the
/// key when its posting becomes empty.  This is the incremental inverse of the
/// per-key `.push(cid)` in `index_clause`: applied for every key that clause
/// would have been inserted under, it reproduces exactly the state a full
/// `rebuild_head_index` would leave (each surviving id kept once, in work-off
/// order, and no empty postings), at O(keys-of-one-clause) instead of
/// O(worked_off) cost.
fn posting_remove<K: std::hash::Hash + Eq>(map: &mut HashMap<K, Posting>, key: K, cid: u32) {
    if let Some(posting) = map.get_mut(&key) {
        posting.retain(|candidate| *candidate != cid);
        if posting.is_empty() {
            map.remove(&key);
        }
    }
}

/// Incoming heads up to this size use the unit, least-pair and least-triple
/// forward-subsumption postings (`ClauseLayer::active_min2_head_index`,
/// `active_min3_head_index`); larger heads scan the least-literal postings,
/// which need fewer lookups there.
const FWD_PAIR_HEAD_MAX: usize = 10;

/// Insert into a compact ordered set represented by a `Vec`.
///
/// Successor trigger sets are read in sorted order every time their central
/// core grows. Keeping that order incrementally avoids both a temporary sort
/// and the per-element allocation of a tree set. Duplicate insertion remains
/// a no-op, matching `BTreeSet::insert`.
#[inline]
fn sorted_pred_insert(set: &mut Vec<Pred>, pred: Pred) -> bool {
    match set.binary_search(&pred) {
        Ok(_) => false,
        Err(pos) => {
            set.insert(pos, pred);
            true
        }
    }
}

/// `posting_remove` for the `Vec<u32>`-valued indexes (`ground_body_index`,
/// `bridge_index`) — same incremental-inverse semantics as above.
fn vec_posting_remove<K: std::hash::Hash + Eq>(map: &mut HashMap<K, Vec<u32>>, key: K, cid: u32) {
    if let Some(posting) = map.get_mut(&key) {
        posting.retain(|candidate| *candidate != cid);
        if posting.is_empty() {
            map.remove(&key);
        }
    }
}

/// One component of Sequoia's context-clause redundancy-trie key.  Sequoia
/// encodes every head literal below every body predicate (by setting the sign
/// bit on head UIDs), then sorts the two regions.  Keeping the exact values in
/// an enum gives the same lexicographic key without relying on a collision-prone
/// numeric hash: `Head` is declared first, so all sorted head literals precede
/// all sorted body predicates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum RedundancyKey {
    Head(Lit),
    Body(Pred),
}

#[derive(Default)]
struct RedundancyTrieNode {
    value: Option<u32>,
    /// Children sorted by key: the iteration order of the former
    /// `BTreeMap`, kept in one contiguous vector. Pred result batches build
    /// and drop a trie per delivery, and almost every node has few children,
    /// so a sorted vector avoids the B-tree's node allocations and pointer
    /// chasing while every lookup, ordered scan and removal stays the same.
    children: Vec<(RedundancyKey, RedundancyTrieNode)>,
}

impl RedundancyTrieNode {
    #[inline]
    fn child(&self, key: &RedundancyKey) -> Option<&RedundancyTrieNode> {
        self.children
            .binary_search_by(|(k, _)| k.cmp(key))
            .ok()
            .map(|i| &self.children[i].1)
    }

    #[inline]
    fn child_or_default(&mut self, key: RedundancyKey) -> &mut RedundancyTrieNode {
        let i = match self.children.binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(i) => i,
            Err(i) => {
                self.children.insert(i, (key, RedundancyTrieNode::default()));
                i
            }
        };
        &mut self.children[i].1
    }
}

/// Faithful Rust port of Sequoia's `TrieContextClauseRedundancyIndex` and the
/// subset/superset operations of `TrieSearchTree`.  A context clause maps to
/// the sorted set key `head ++ body`; key inclusion is therefore exactly
/// `ContextClause::test_strengthening` in both components.
#[derive(Default)]
struct RedundancyTrie {
    root: RedundancyTrieNode,
}

impl RedundancyTrie {
    fn key(clause: &ContextClause) -> smallvec::SmallVec<[RedundancyKey; 12]> {
        let mut key = smallvec::SmallVec::with_capacity(clause.head.len() + clause.body.len());
        key.extend(clause.head.iter().copied().map(RedundancyKey::Head));
        key.extend(clause.body.iter().copied().map(RedundancyKey::Body));
        key
    }

    fn insert(&mut self, clause: &ContextClause, cid: u32) {
        self.insert_key(&Self::key(clause), cid);
    }

    fn insert_key(&mut self, key: &[RedundancyKey], cid: u32) {
        let mut node = &mut self.root;
        for &component in key {
            node = node.child_or_default(component);
        }
        debug_assert!(node.value.is_none() || node.value == Some(cid));
        node.value = Some(cid);
    }

    /// Does the trie contain a clause key that is a subset of `clause`'s key?
    /// `exclude` is used only by the work-off recheck: the queued clause itself
    /// is already in Sequoia's active redundancy index and must not subsume
    /// itself, while any different value on a shorter path is a true subsumer.
    fn contains_subset(&self, clause: &ContextClause, exclude: Option<u32>) -> bool {
        self.contains_subset_key(&Self::key(clause), exclude)
    }

    fn contains_subset_key(&self, key: &[RedundancyKey], exclude: Option<u32>) -> bool {
        // Context-clause keys are strictly increasing (sorted, duplicate-free
        // head and body regions); then a merge of the sorted children with
        // the pattern suffix visits exactly the matches the per-component
        // lookups find, in the same order. Any other key keeps the lookups.
        if key.windows(2).all(|w| w[0] < w[1]) {
            Self::contains_subset_from_sorted(&self.root, key, 0, exclude)
        } else {
            Self::contains_subset_from(&self.root, key, 0, exclude)
        }
    }

    fn contains_subset_from_sorted(
        node: &RedundancyTrieNode,
        pattern: &[RedundancyKey],
        start: usize,
        exclude: Option<u32>,
    ) -> bool {
        if node.value.is_some() && node.value != exclude {
            return true;
        }
        let children = &node.children;
        let (mut a, mut b) = (0usize, start);
        while a < children.len() && b < pattern.len() {
            match children[a].0.cmp(&pattern[b]) {
                std::cmp::Ordering::Less => a += 1,
                std::cmp::Ordering::Greater => b += 1,
                std::cmp::Ordering::Equal => {
                    if Self::contains_subset_from_sorted(&children[a].1, pattern, b + 1, exclude) {
                        return true;
                    }
                    a += 1;
                    b += 1;
                }
            }
        }
        false
    }

    fn contains_subset_from(
        node: &RedundancyTrieNode,
        pattern: &[RedundancyKey],
        start: usize,
        exclude: Option<u32>,
    ) -> bool {
        if node.value.is_some() && node.value != exclude {
            return true;
        }
        // A subset path can take only components present in the pattern, in
        // order. Iterating the (usually short) pattern and doing exact child
        // lookups is the same search as Sequoia's ordered-child traversal.
        for i in start..pattern.len() {
            if let Some(child) = node.child(&pattern[i]) {
                if Self::contains_subset_from(child, pattern, i + 1, exclude) {
                    return true;
                }
            }
        }
        false
    }

    /// Remove and return every clause whose key is a superset of `clause`'s
    /// key.  Extra components smaller than the next required component remain
    /// admissible; once a child component is larger, the sorted path can no
    /// longer contain that requirement.  This is Sequoia's
    /// `removeKeySuperset` traversal.
    fn remove_supersets(&mut self, clause: &ContextClause) -> Vec<u32> {
        self.remove_supersets_key(&Self::key(clause))
    }

    fn remove_supersets_key(&mut self, key: &[RedundancyKey]) -> Vec<u32> {
        let mut removed = Vec::new();
        Self::remove_supersets_from(&mut self.root, key, 0, &mut removed);
        removed
    }

    fn remove_supersets_from(
        node: &mut RedundancyTrieNode,
        pattern: &[RedundancyKey],
        pattern_index: usize,
        removed: &mut Vec<u32>,
    ) -> bool {
        if pattern_index == pattern.len() {
            Self::take_all(node, removed);
            return true;
        }
        let required = pattern[pattern_index];
        // Children with key <= required, in ascending key order (the former
        // `range(..=required)` scan); emptied children are removed in place.
        let mut i = 0;
        while i < node.children.len() && node.children[i].0 <= required {
            let component = node.children[i].0;
            let next_pattern = pattern_index + usize::from(component == required);
            if Self::remove_supersets_from(&mut node.children[i].1, pattern, next_pattern, removed) {
                node.children.remove(i);
            } else {
                i += 1;
            }
        }
        node.value.is_none() && node.children.is_empty()
    }

    fn take_all(node: &mut RedundancyTrieNode, removed: &mut Vec<u32>) {
        if let Some(cid) = node.value.take() {
            removed.push(cid);
        }
        let children = std::mem::take(&mut node.children);
        for (_, mut child) in children {
            Self::take_all(&mut child, removed);
        }
    }
}

/// Cooperative cancellation of an abandoned in-process saturation.
///
/// The in-process CB fast path (`orchestrate::try_inproc_engine`) runs the
/// engine on a helper thread with a time budget. When the budget expires the
/// supervisor falls through to the forked path, and the helper's answer is
/// discarded; without a stop signal the helper kept saturating to its own
/// fixpoint, taking CPU from the fallback for the rest of the run. A helper
/// thread installs a flag; the saturation and message loops drop their
/// remaining work as soon as it is raised. `ANY_CANCEL_ARMED` keeps the check
/// a single relaxed load for every other engine run.
static ANY_CANCEL_ARMED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

thread_local! {
    /// `KM_NO_ACTIVE_BODY_INDEX`: the full scans, for A/B checks.
    static ACTIVE_BODY_INDEX_OFF: bool = std::env::var_os("KM_NO_ACTIVE_BODY_INDEX").is_some();
    /// Layer size from which the empty-head subsumption scans read the body
    /// indexes (`active_body_index`, `empty_head_body_index`) instead of every
    /// candidate; `KM_ACTIVE_BODY_INDEX_MIN` overrides it (an A/B check with
    /// `1` runs the indexes everywhere).
    static ACTIVE_BODY_INDEX_MIN_CELL: usize = std::env::var("KM_ACTIVE_BODY_INDEX_MIN")
        .ok().and_then(|v| v.parse().ok()).unwrap_or(4096);
}

#[inline]
fn active_body_index_min() -> usize {
    ACTIVE_BODY_INDEX_MIN_CELL.with(|min| *min)
}

thread_local! {
    static THREAD_CANCEL: std::cell::RefCell<Option<std::sync::Arc<std::sync::atomic::AtomicBool>>> =
        const { std::cell::RefCell::new(None) };
}

/// Install `flag` as the cancellation signal for engines run on this thread.
pub fn set_thread_cancel_flag(flag: std::sync::Arc<std::sync::atomic::AtomicBool>) {
    ANY_CANCEL_ARMED.store(true, std::sync::atomic::Ordering::Relaxed);
    THREAD_CANCEL.with(|slot| *slot.borrow_mut() = Some(flag));
}

/// The cancellation flag installed on the current thread, if any.  Read once
/// when an ontology is prepared, then shared by every engine (including
/// Rayon worker engines) built from that preparation.
fn thread_cancel_flag() -> Option<std::sync::Arc<std::sync::atomic::AtomicBool>> {
    if !ANY_CANCEL_ARMED.load(std::sync::atomic::Ordering::Relaxed) {
        return None;
    }
    THREAD_CANCEL.with(|slot| slot.borrow().clone())
}

thread_local! {
    /// Hyper-call counter (only read under KM_STATS). Thread-local because
    /// `hyper` takes `&self`; reset per Engine run via `reset_hyper_calls`.
    static HYPER_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Per-rule cumulative wall time (ns), populated only under `KM_PROF_TIME`.
    /// Splits the saturation loop's cost across its phases so CB-throughput
    /// optimisation (the beat-Konclude lever) can target the actual bottleneck
    /// instead of guessing. Reset per Engine run via `reset_hyper_calls`.
    static SUBSUME_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static HYPER_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static ADDCLAUSE_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static PREDLOCAL_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static EQRULE_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static PROPAGATE_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Pred message delivery, split into the receiver-independent sender half
    /// (`pred_payload`: back-substitution + intern) and the receiver half
    /// (`apply_pred_payload`: dedup + the Pred Cartesian join + `add_clause`).
    /// The split says whether a broadcast hub's cost is the payload it rebuilds
    /// per predecessor or the join each predecessor runs.
    static PREDPAYLOAD_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static PREDARRIVAL_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// `add_clause` split into its four phases, so the dominant clause-insertion
    /// cost can be attributed to interning, forward subsumption, back
    /// subsumption, or index maintenance.
    static ADD_LOOKUP_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static ADD_FWDSUB_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static ADD_BACKSUB_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static ADD_INDEX_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Whole-`saturate` wall time.  Subtracting the per-rule cells from it
    /// exposes the work-off loop's own overhead (todo pop, arena clause clone,
    /// maximal-literal decode), which no rule cell accounts for.
    static SATURATE_NS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Back-subsumption head-index maintenance (read under KM_PROF). `EVENTS`
    /// counts back-subsume calls that removed at least one worked-off clause
    /// (each such call previously triggered a full `rebuild_head_index`).
    /// `REINDEX_AVOIDED` sums the surviving worked-off clauses those rebuilds
    /// would have re-indexed but the incremental `unindex_clause` path skips.
    /// Together they quantify the rebuild work this optimisation removes on the
    /// disjunction-heavy contexts. Process-lifetime counters (KM runs one engine
    /// process per ontology), so they read as the per-ontology totals.
    static BACKSUB_UNINDEX_EVENTS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static BACKSUB_REINDEX_AVOIDED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Add `t.elapsed()` ns to a per-rule profiling cell (no-op cost is a branch on
/// the cached `prof_time` flag at the call site).
#[inline(always)]
fn prof_add(cell: &'static std::thread::LocalKey<std::cell::Cell<u64>>, t: std::time::Instant) {
    cell.with(|c| c.set(c.get() + t.elapsed().as_nanos() as u64));
}

/// `KM_PRED_PRODUCT=N`: print the first Pred Cartesian products with at least
/// N combinations. Gated diagnostic only; cached so normal reasoning pays one
/// predictable branch.
fn pred_product_threshold() -> Option<usize> {
    static THRESHOLD: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *THRESHOLD.get_or_init(|| {
        std::env::var("KM_PRED_PRODUCT")
            .ok()
            .map(|v| v.parse().unwrap_or(10_000))
    })
}

fn pred_join_wide_first() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var("KM_PRED_JOIN_ORDER").as_deref() == Ok("wide-first"))
}

fn order_pred_dimensions(candidates: &mut [Vec<(usize, Pred)>], wide_first: bool) {
    // Only permutation changes: unions and their strengthening relation are
    // independent of premise order. Retain every provider in every dimension.
    if wide_first {
        candidates.sort_by_key(|dimension| std::cmp::Reverse(dimension.len()));
    } else {
        candidates.sort_by_key(Vec::len);
    }
}

fn pred_join_trace_enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("KM_PRED_JOIN_TRACE").is_some())
}

fn trace_pred_join_progress(
    id: usize, stage: usize, width: usize, pairs: u64, buffer: &PredResultBuffer,
) {
    eprintln!(
        "KM_PRED_JOIN ctx={id} stage={stage} width={width} pairs={pairs} live={} slots={} free={}",
        buffer.clauses.len() - buffer.free.len(), buffer.clauses.len(), buffer.free.len(),
    );
}

fn trace_pred_product(
    phase: &str,
    id: usize,
    max: Option<Pred>,
    pc: &PredClause,
    ground: &[Pred],
    candidates: &[Vec<(usize, Pred)>],
) {
    let Some(threshold) = pred_product_threshold() else {
        return;
    };
    let product = candidates
        .iter()
        .fold(1usize, |n, c| n.saturating_mul(c.len()));
    if product < threshold {
        return;
    }
    static PRINTED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let serial = PRINTED.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    if serial >= 64 {
        return;
    }
    let widths: Vec<usize> = candidates.iter().map(Vec::len).collect();
    eprintln!(
        "KM_PRED_PRODUCT phase={} serial={} ctx={} max={:?} body_len={} ground_len={} widths={:?} product={} body={:?}",
        phase,
        serial,
        id,
        max,
        pc.body.len(),
        ground.len(),
        widths,
        product,
        pc.body,
    );
}

// ----------------------------- substitutions -------------------------------

/// Central substitution used by Hyper: maps ontology variables (x, z_i) to
/// context terms.  `x -> x` always; function terms map to themselves.
///
/// The bindings are stored as an inline association list rather than a
/// `HashMap`.  Body atoms are in DL normal form, so one Hyper match binds only
/// the central variable (under the `X` key) and the clause's few neighbour
/// variables — an inline `SmallVec` holds every real substitution without
/// touching the heap.  Keys stay unique by construction (`add` only pushes a
/// key it does not already hold), so the list is a faithful finite map:
/// `get`/`apply` return the same value for every queried key that the `HashMap`
/// returned, independent of insertion order.
///
/// Because `add` is strictly *append-only*, the list doubles as a backtracking
/// trail: Hyper's join (`hyper_join`) extends it in place for a candidate and
/// restores it with `mark`/`rollback` (a `truncate`) instead of cloning the
/// substitution once per candidate per depth.  Rolling back to a marked length
/// reproduces the exact prior bindings, so every resolvent Hyper builds is
/// byte-identical to the clone-per-candidate enumeration it replaces.
#[derive(Clone)]
struct CentralSubst {
    map: SmallVec<[(Term, Term); 4]>,
    /// Grounded Hyper (σ(x) ∈ Σo, arXiv:1805.01396): permitted only in the
    /// ground (nominal root) context — everywhere else the central variable
    /// maps to itself, as before. Binding x in one ground match and to X in
    /// another is rejected either way (a worked-off provider's residues are
    /// copied unsubstituted, so mixing the two would be unsound).
    allow_ground: bool,
}

/// Stable identity of one fully selected grounded Hyper firing that invokes
/// Nom. Distinct firings receive disjoint additional-nominal blocks; replaying
/// the exact same firing reuses its block so saturation remains finite.
#[derive(Clone, PartialEq, Eq, Hash)]
struct NomFiringKey {
    context: usize,
    source_body: Vec<Pred>,
    source_head: Vec<Lit>,
    side_body: Vec<Pred>,
    side_head: Vec<Lit>,
    selected: Vec<(usize, Pred)>,
    substitution: Vec<(Term, Term)>,
}

/// Recorded common cover for `Nominals.nom_shared_cover_sound`: any grounded
/// Hyper firing in `context` whose sorted `body` contains `body` and whose
/// sorted residual `kept_head` contains `kept_head` restricts the same
/// covered predecessor predicate `B(y)` under a weaker ground escape, so the
/// existing witness block `terms` already satisfies its obligation and yields
/// a clause syntactically subsumed by the covering clause.
#[derive(Clone)]
struct NomCover {
    context: usize,
    body: Vec<Pred>,
    kept_head: Vec<Lit>,
    terms: Vec<Term>,
}
impl CentralSubst {
    fn new(allow_ground: bool) -> Self {
        CentralSubst {
            map: SmallVec::new(),
            allow_ground,
        }
    }
    /// Look up the term bound to key `k` (the `X` slot holds the central
    /// binding).  Linear over the handful of bound variables.
    #[inline]
    fn lookup(&self, k: Term) -> Option<Term> {
        self.map.iter().find(|(key, _)| *key == k).map(|&(_, v)| v)
    }
    fn add(&mut self, i: Term, o: Term) -> bool {
        if is_central(i) {
            if o == X || (self.allow_ground && is_individual(o)) {
                return match self.lookup(X) {
                    Some(e) => e == o,
                    None => {
                        self.map.push((X, o));
                        true
                    }
                };
            }
            return false;
        }
        match self.lookup(i) {
            Some(existing) => existing == o,
            None => {
                self.map.push((i, o));
                true
            }
        }
    }
    fn apply(&self, v: Term) -> Term {
        if v == X {
            return self.lookup(X).unwrap_or(X);
        }
        if is_function(v) {
            // f(x) under a grounded central becomes the composite f(o).
            if let Some(b) = self.lookup(X) {
                if b != X {
                    return comp_term(v, b);
                }
            }
            return v;
        }
        self.lookup(v).unwrap_or(v)
    }
    fn get(&self, v: Term) -> Option<Term> {
        self.lookup(v)
    }
    /// Current binding count — the mark for a backtracking trail.  Paired with
    /// `rollback`, it lets Hyper's join extend and undo the substitution in
    /// place instead of cloning it per candidate.  This is sound because `add`
    /// is strictly *append-only*: it only ever `push`es a new `(key, value)`
    /// and never mutates or removes an existing entry, so the bindings present
    /// at a given length are exactly the first `len` entries, in order.
    #[inline]
    fn mark(&self) -> usize {
        self.map.len()
    }
    /// Undo every binding appended since `mark` was taken, restoring the exact
    /// prior substitution (same entries, same order).  Faithful because `add`
    /// only appends: truncating to the marked length is a byte-for-byte revert
    /// of the intervening `add`/`unify` calls, so the substitution passed to
    /// `build_hyper_resolvent` is identical to the clone-based join's.
    #[inline]
    fn rollback(&mut self, mark: usize) {
        self.map.truncate(mark);
    }
}

/// Symmetric-group pruning for the Hyper join: for each exchange-invariant
/// neighbour-variable group of `oc`, require the bound members' terms to be
/// sorted in group order (strictly when the head carries an equality for every
/// pair of the group — an equal-term assignment then makes some head equality
/// trivially true, a tautology `build_hyper_resolvent` would drop anyway).
/// Every pruned full assignment is a permutation of exactly one kept one and
/// produces the identical canonical resolvent, so the derived set is
/// unchanged; only duplicate (and tautological) enumeration is skipped.
/// Variables occurring in the side-clause body position are exempt: the side
/// clause is pinned to that position, so its binding is not interchangeable
/// with the worked-off candidates.
fn sym_groups_ok(oc: &OntologyClause, exempt: &[Term], sigma: &CentralSubst) -> bool {
    for (g, strict) in &oc.sym_groups {
        let mut prev: Option<Term> = None;
        for &v in g {
            if exempt.contains(&v) {
                continue;
            }
            let t = match sigma.get(v) {
                Some(t) => t,
                None => continue,
            };
            if let Some(p) = prev {
                if *strict {
                    // Ground context: an equal assignment to y is the Nom
                    // trigger (the head equality becomes y≈y, which the Nom
                    // rule replaces with the additional-nominal disjunction
                    // rather than dropping as a tautology), so the
                    // tautology-based strict pruning must not discard it.
                    if sigma.allow_ground && p == t && t == Y {
                        // keep
                    } else if p >= t {
                        return false;
                    }
                } else if p > t {
                    return false;
                }
            }
            prev = Some(t);
        }
    }
    true
}

/// Su^r detection (arXiv:1805.01396): a max-head atom about an individual —
/// `B(o)`, `S(x,o)`, `S(o,x)` — whose y-form (`B(o)`, `S(y,o)`, `S(o,y)`) is
/// pushed to the ground context by r-Succ, labelled by the individual.
fn root_succ_form(p: &Pred) -> Option<(Pred, Term)> {
    match *p {
        Pred::Concept { iri, t } if is_individual(t) => Some((Pred::Concept { iri, t }, t)),
        Pred::Role { iri, s, t } => {
            if is_central(s) && is_individual(t) {
                Some((Pred::Role { iri, s: Y, t }, t))
            } else if is_individual(s) && is_central(t) {
                Some((Pred::Role { iri, s, t: Y }, s))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// r-Succ extraction: maximal CENTRAL concept predicates contributed by
/// the clauses at arena ids `pool`, including ordinary class labels,
/// in first-occurrence order, WITHOUT cross-call dedup (the caller folds the
/// result into a persistent ordered-unique accumulator).  Shared by
/// `propagate_inner`'s semi-naive r-Succ scan and its invariance test, so the
/// test certifies the exact predicate production uses.
fn rsucc_reach_tail(arena: &[ContextClause], pool: &[u32], sig: &Sig) -> Vec<Pred> {
    let mut out: Vec<Pred> = Vec::new();
    for &ci in pool {
        for (p, _) in arena[ci as usize].max_head_predicates() {
            if let Pred::Concept { t, .. } = p {
                // Individual labels enter the pool only in the ground context
                // (`rsucc_pool_eligible`).
                // With `Sig::rsucc_labels_only` central labels stay out.
                if (is_central(t) && !sig.rsucc_labels_only) || is_individual(t) {
                    out.push(p);
                }
            }
        }
    }
    out
}

/// Whether the reach fact `p` is offered over the edge labelled `f`: a central
/// label over every edge, a label `B(o)` of an individual only over the
/// grounded edges `f(o)` of that individual, where it arrives as `B(y)`, and
/// only for a concept of `Sig::grounded_label` (`CBRSuccClosure.offeredOver`).
/// With `Sig::individual_labels_every_edge` a label `B(o)` goes over every
/// successor edge; over an edge whose parent is not `o` it arrives as `B(o)`
/// (`CBRSuccClosure.forwardPredicate_individual_label`).
fn rsucc_offered_over(sig: &Sig, f: Term, p: &Pred) -> bool {
    match *p {
        Pred::Concept { iri, t } if is_individual(t) => {
            (if sig.individual_labels_every_edge {
                is_function(f)
            } else {
                is_comp(f) && comp_parts(f).1 == t
            }) && sig.grounded_label.get(iri as usize).copied().unwrap_or(false)
        }
        _ => true,
    }
}

/// The concepts a source clause reads on a neighbour `v` that a role atom of
/// the same body joins to the centre along an edge that can lead from a
/// successor to its predecessor. Edge directions: a Skolem head `S(x, f(x))`
/// gives `S` from predecessor to successor, `S(f(x), x)` from successor to
/// predecessor; a clause `R(x, y) → R'(x, y)` keeps the direction and
/// `R(x, y) → R'(y, x)` turns it; a role head of any other clause gets both.
/// A label of such a concept is the only kind a successor can use as a
/// predecessor label (a body atom `B(v)` with `v` the predecessor), so the
/// ground context offers no other (a hypothesis nothing reads is inert).
///
/// With `every_edge` (`Sig::individual_labels_every_edge`) a label `B(o)` can
/// reach any element linked to `o`, so every concept a source clause reads on
/// a variable that a role atom of the same body touches counts, the centre
/// included and in either direction.
fn grounded_label_concepts(clauses: &[OntologyClause], concepts: usize, every_edge: bool) -> Vec<bool> {
    let mut out = vec![false; concepts];
    let mut dirs: HashSet<(Iri, bool)> = HashSet::default();
    let mut rules: Vec<(Iri, Iri, bool)> = Vec::new();
    for clause in clauses {
        let body_roles: Vec<(Iri, Term, Term)> = clause
            .body
            .iter()
            .filter_map(|p| match *p {
                Pred::Role { iri, s, t } => Some((iri, s, t)),
                _ => None,
            })
            .collect();
        for lit in &clause.head {
            let Lit::P(Pred::Role { iri, s, t }) = *lit else { continue };
            if is_central(s) && is_function(t) {
                dirs.insert((iri, true));
            } else if is_function(s) && is_central(t) {
                dirs.insert((iri, false));
            } else if let [(body, bs, bt)] = body_roles.as_slice() {
                if *bs == s && *bt == t {
                    rules.push((*body, iri, false));
                } else if *bs == t && *bt == s {
                    rules.push((*body, iri, true));
                } else {
                    dirs.insert((iri, true));
                    dirs.insert((iri, false));
                }
            } else if !body_roles.is_empty() {
                dirs.insert((iri, true));
                dirs.insert((iri, false));
            }
        }
    }
    loop {
        let before = dirs.len();
        for &(body, head, flip) in &rules {
            for forward in [true, false] {
                if dirs.contains(&(body, forward)) {
                    dirs.insert((head, forward != flip));
                }
            }
        }
        if dirs.len() == before {
            break;
        }
    }
    for clause in clauses {
        for p in &clause.body {
            let Pred::Concept { iri, t: v } = *p else { continue };
            if every_edge && !is_individual(v) && !is_function(v) {
                // A successor that holds `B(o)` and an edge to `o` matches a
                // body `B(v) ∧ R(v, w)` (or `R(w, v)`) with `v := o`, the
                // centre included (`B(x) ∧ R(x, y) → C(y)` applied at `o`).
                let joined = clause.body.iter().any(|q| {
                    matches!(*q, Pred::Role { s, t, .. } if s == v || t == v)
                });
                if joined {
                    if let Some(slot) = out.get_mut(iri as usize) {
                        *slot = true;
                    }
                }
                continue;
            }
            if is_central(v) || is_individual(v) || is_function(v) {
                continue;
            }
            let reads = clause.body.iter().any(|q| match *q {
                Pred::Role { iri: r, s, t } => {
                    (is_central(s) && t == v && (every_edge || dirs.contains(&(r, false))))
                        || (s == v && is_central(t) && (every_edge || dirs.contains(&(r, true))))
                }
                _ => false,
            });
            if reads {
                if let Some(slot) = out.get_mut(iri as usize) {
                    *slot = true;
                }
            }
        }
    }
    out
}

/// Fold a reach-tail (see [`rsucc_reach_tail`]) into a persistent ordered-unique
/// accumulator: append each predicate not already present, first occurrence
/// winning; `set` mirrors `acc` for O(1) membership.  Folding successive tails
/// of an append-only pool reproduces exactly the ordered-unique list a single
/// full rescan of the concatenated pool would build (the reach extraction never
/// consults `clause_keys`, so pool entries are effectively immutable once
/// appended) — the invariant the semi-naive r-Succ scan relies on.
fn fold_reach_unique(acc: &mut Vec<Pred>, set: &mut HashSet<Pred>, tail: Vec<Pred>) {
    for p in tail {
        if set.insert(p) {
            acc.push(p);
        }
    }
}

/// Semi-naive r-Succ cross-product for ONE `propagate` round: emit, for each
/// current successor edge `(f, target)`, the reach preds it has not yet been
/// offered (`reach[hwm(edge)..]`), gated by the persistent `pushed` dedup set;
/// then advance each visited edge's hwm to `reach.len()`.
///
/// `reach` is append-only (grown only by `fold_reach_unique`), so for any edge
/// the preds in `reach[..hwm(edge)]` were all offered to `pushed` in a prior
/// round the edge was visited — `pushed.insert` returned `false`/`true` for them
/// then and would return `false` now.  Skipping that prefix therefore drops only
/// work the gate already rejected: the fired triples (and their order:
/// successors outer, reach inner) are byte-for-byte what the former full
/// `successors × reach` rescan produced, so the emitted `Msg::Succ` set and
/// order — hence the saturation fixpoint — is identical.  Shared by
/// `propagate_inner` and its invariance test so the test certifies the exact
/// production the engine uses.
fn rsucc_cross_step(
    sig: &Sig,
    successors: &[(Term, usize)],
    reach: &[Pred],
    hwm: &mut HashMap<(Term, usize), usize>,
    pushed: &mut HashSet<(Term, usize, Pred)>,
    unit: &[bool],
) -> Vec<(Term, usize, Pred)> {
    let nreach = reach.len();
    let mut fired: Vec<(Term, usize, Pred)> = Vec::new();
    for &(f, target) in successors {
        let start = hwm.get(&(f, target)).copied().unwrap_or(0);
        for (i, &p) in reach[start..nreach].iter().enumerate() {
            if unit.get(start + i).copied().unwrap_or(false) {
                let grounded = matches!(p, Pred::Concept { t, .. } if is_comp(f) && comp_parts(f).1 == t);
                if !grounded {
                    continue;
                }
            }
            if rsucc_offered_over(sig, f, &p) && pushed.insert((f, target, p)) {
                fired.push((f, target, p));
            }
        }
        hwm.insert((f, target), nreach);
    }
    fired
}

/// Merge-form literal of the r-Succ side condition (*): `x ≈ o`, `y ≈ o`, or
/// `x ≈ y` (canonical `Lit::eq` puts the larger term first: individuals sit
/// above x above y).  A clause `Γ'' → Δ'' ∨ ⋁ L_i` of merge-form `L_i` with
/// `Γ'' ⊆ Γ`, `Δ'' ⊆ Δ` *blocks* the r-Succ push of `Γ → Δ ∨ Aσ`: the
/// context's element may itself be a nominal (or merge with its predecessor),
/// so the calculus defers to equality reasoning instead of creating the edge.
fn is_merge_lit(l: &Lit) -> bool {
    matches!(*l, Lit::Eq { s, t } if (is_individual(s) && (t == X || t == Y)) || (s == X && t == Y))
}

/// r-Succ side condition (*): the push of the maximal head atom `a` from
/// clause `c` (`Γ → Δ ∨ Aσ` with `Γ = c.body`, `Δ = c.head \ {Aσ}`) is
/// *blocked* when the context holds a clause `Γ'' → Δ'' ∨ ⋁ L_i` with
/// `Γ'' ⊆ Γ`, `Δ'' ⊆ Δ`, and every `L_i` a merge-form literal (≥ 1 of them) —
/// the element may itself be a nominal or merge with its predecessor, so the
/// calculus defers to equality reasoning instead of creating the edge.
fn rsucc_blocked(ctx: &Context, arena: &[ContextClause], c: &ContextClause, a: &Pred) -> bool {
    'cand: for mi in ctx.merge_clauses().iter() {
        let m = &arena[mi as usize];
        if !m.body.iter().all(|b| c.body.contains(b)) {
            continue;
        }
        let mut has_merge = false;
        for l in &m.head {
            if is_merge_lit(l) {
                has_merge = true;
                continue;
            }
            if *l == Lit::P(*a) || !c.head.contains(l) {
                continue 'cand;
            }
        }
        if has_merge {
            return true;
        }
    }
    false
}

/// `true` if the clause mentions the central variable x anywhere (such
/// ground-context clauses are instantiated per individual-labelled edge by the
/// Pred back-substitution, so they keep the per-edge propagation path).
/// `→ o ≈ o'` between two individuals: the only clause the v1.5.4 form of R3
/// delivered across the guard (diagnostic `KM_CONTEXT_UNIT_R3`).
fn ground_unit_equality(c: &ContextClause) -> bool {
    c.body.is_empty()
        && c.head.len() == 1
        && matches!(c.head[0], Lit::Eq { s, t } if is_individual(s) && is_individual(t))
}

/// R3 of the context regime (`calc::eq_announce`, docs/PER-CONTEXT-ORDERING.md
/// section 8): whether a ground-context clause lies inside the announced
/// interface of a context whose announced individuals satisfy `announced`
/// (additional nominals count as announced). A ground equality `o ≈ o'` or
/// inequality `o ≉ o'` between individuals lies inside when `o` or `o'` is
/// announced; every other literal when all its individuals are. The unit
/// `→ o ≈ o'` is the special case that R3 covered before; the disjunctive
/// form `→ Δ ∨ o ≈ o'` (`E(a) ∨ a ≈ d` from `≤1 r.B` on a third individual,
/// `tests/r3_disjunctive_equality.rs`) is the case it missed. The receiving
/// context rewrites `o` to `x`, so the clause becomes a merge clause
/// `→ Δ ∨ x ≈ o'` and its merge subscription announces `o'`. This is the
/// delivery condition of `lean/ContextCalculus/ExchangeEquality.lean`
/// (`InIface`, `exchangeCond_of_guard`).
fn in_announced_interface(
    c: &ContextClause,
    announced: impl Fn(Term) -> bool,
    rank_bound: Term,
) -> bool {
    let mut inds: Vec<Term> = Vec::new();
    for p in &c.body {
        inds.clear();
        pred_inds(p, &mut inds);
        if !inds.iter().all(|&o| announced(o)) {
            return false;
        }
    }
    for l in &c.head {
        match *l {
            Lit::Eq { s, t } | Lit::Ineq { s, t } if is_individual(s) && is_individual(t) => {
                // Ranked R3 (docs/PER-CONTEXT-ORDERING.md section 11): an
                // (in)equality lies in the interface when one side is
                // announced or its smaller individual is at most the largest
                // individual the receiver announced (`rank_bound`).
                let key = if r2_min_rank() { s.min(t) } else { s.max(t) };
                if !(announced(s) || announced(t) || key <= rank_bound) {
                    return false;
                }
            }
            _ => {
                inds.clear();
                lit_inds(l, &mut inds);
                if !inds.iter().all(|&o| announced(o)) {
                    return false;
                }
            }
        }
    }
    true
}

/// Predecessor labels over root edges (`Engine::offer_root_reach`) are on
/// unless the diagnostic `KM_NO_ROOT_REACH` is set (negative control; it
/// restores the incomplete behaviour of docs/NOMINALS-CB.md section 12).
fn root_reach_off() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_NO_ROOT_REACH").is_some())
}

/// Merge hypotheses (`Engine::merge_hypotheses`) are on unless the
/// diagnostic `KM_NO_MERGE_HYPOTHESES` is set (restores v1.5.4 behaviour).
fn merge_hypotheses_on() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_NO_MERGE_HYPOTHESES").is_none())
}

/// The exchange cut (`Engine::rsucc_covered`) is on unless the diagnostic
/// `KM_NO_EXCHANGE_CUT` is set.
fn diag_cut() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_DIAG_CUT").is_some())
}

/// `KM_DIAG_LOOP` (off by default): at the end of `run_for`, report how often
/// the exchange cut skipped an r-Succ push, how many of the covering ground
/// clauses were deleted later (the replaced-cover path of
/// docs/CB-ALGORITHM-PROOF.md section 4.34), and how many r-Succ hypotheses
/// `h -> h` are no longer in the ground context (the deleted-hypothesis path).
fn diag_loop() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_DIAG_LOOP").is_some())
}

thread_local! {
    static DIAG_CUT_COVERS: std::cell::RefCell<Vec<u32>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn exchange_cut_on() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_NO_EXCHANGE_CUT").is_none())
        && root_ordered_mode() == 0
        && !root_dependent_order()
}

fn cc_mentions_x(c: &ContextClause) -> bool {
    fn px(p: &Pred) -> bool {
        match *p {
            Pred::Concept { t, .. } => t == X,
            Pred::Role { s, t, .. } => s == X || t == X,
        }
    }
    c.body.iter().any(px)
        || c.head.iter().any(|l| match *l {
            Lit::P(p) => px(&p),
            Lit::Eq { s, t } | Lit::Ineq { s, t } => s == X || t == X,
        })
}

/// Collect the individuals mentioned by a predicate (decoding `f(o)`
/// composites) into `out`, deduplicated.
fn pred_inds(p: &Pred, out: &mut Vec<Term>) {
    fn push(t: Term, out: &mut Vec<Term>) {
        let t = if is_comp(t) { comp_parts(t).1 } else { t };
        if is_individual(t) && !out.contains(&t) {
            out.push(t);
        }
    }
    match *p {
        Pred::Concept { t, .. } => push(t, out),
        Pred::Role { s, t, .. } => {
            push(s, out);
            push(t, out);
        }
    }
}

fn lit_inds(l: &Lit, out: &mut Vec<Term>) {
    match l {
        Lit::P(p) => pred_inds(p, out),
        Lit::Eq { s, t } | Lit::Ineq { s, t } => {
            for &v in &[*s, *t] {
                let v = if is_comp(v) { comp_parts(v).1 } else { v };
                if is_individual(v) && !out.contains(&v) {
                    out.push(v);
                }
            }
        }
    }
}

/// Forward inter-context mapping for Succ: {f(x) -> x, x -> y}; for a
/// grounded edge labelled by a composite `f(o)` it is {f(o) -> x, o -> y}
/// (the parent of the `f(o)` element is the individual o, not the sender's
/// central element — arXiv:1805.01396 root-context Succ).
fn forwards(f: Term, v: Term) -> Term {
    if v == f {
        return X;
    }
    if is_comp(f) {
        let (_, o) = comp_parts(f);
        return if v == o { Y } else { v };
    }
    if v == X {
        Y
    } else {
        // neighbour/other terms do not occur in a succ trigger predicate
        v
    }
}
/// Backward inter-context substitution for Pred: {y -> x, x -> f(x)}; for a
/// grounded edge labelled `f(o)` it is {y -> o, x -> f(o)} — conclusions
/// about the parent are conclusions about the individual o, and they arrive
/// ground.
fn backwards(f: Term, v: Term) -> Term {
    if is_comp(f) {
        let (_, o) = comp_parts(f);
        return if v == Y {
            o
        } else if v == X {
            f
        } else {
            v
        };
    }
    if v == Y {
        X
    } else if v == X {
        f
    } else {
        v
    }
}

// ------------------------------- unification -------------------------------

/// Whether `term` has a fixed image under the substitution already supplied
/// by Hyper's side premise. In the ground context an unbound `x` is still a
/// wildcard over named individuals, and an unbound `f(x)` may become any
/// `f(o)`; elsewhere `x` and `f(x)` are syntactically fixed. Neighbour
/// variables are fixed only after an earlier premise binds them.
fn hyper_term_determined(term: Term, sigma: &CentralSubst) -> bool {
    if is_central(term) {
        return !sigma.allow_ground || sigma.get(X).is_some();
    }
    if is_neighbour(term) {
        return sigma.get(term).is_some();
    }
    if is_function(term) && !is_comp(term) {
        return !sigma.allow_ground || sigma.get(X).is_some();
    }
    true
}

/// Optional diagnostic threshold for logging Hyper's pre-join Cartesian upper
/// bound. Cached because Hyper is the hottest rule and reading the environment
/// per invocation would perturb the profile being measured.
/// `KM_PROF` progress interval of `saturate_inner` (diagnostic; default 200 000
/// work-off iterations, `KM_PROF_EVERY` overrides).
fn prof_every() -> u64 {
    static V: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *V.get_or_init(|| {
        std::env::var("KM_PROF_EVERY")
            .ok()
            .and_then(|v| v.parse().ok())
            .filter(|&v| v > 0)
            .unwrap_or(200_000)
    })
}

/// `KM_PROF_DUMP_AT=N` (diagnostic, with `KM_PROF`): dump the clauses of the
/// context being saturated when its work-off loop reaches iteration `N`.
fn prof_dump_at() -> u64 {
    static V: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *V.get_or_init(|| {
        std::env::var("KM_PROF_DUMP_AT")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(u64::MAX)
    })
}

fn hyper_product_trace_threshold() -> Option<u128> {
    static THRESHOLD: std::sync::OnceLock<Option<u128>> = std::sync::OnceLock::new();
    *THRESHOLD.get_or_init(|| {
        std::env::var("KM_TRACE_HYPER_PRODUCT")
            .ok()
            .and_then(|value| value.parse().ok())
    })
}

fn can_unify(body: &Pred, head_max: &Pred) -> bool {
    // A central body term must match a central head term or — grounded Hyper
    // of the nominal calculus — an individual; a neighbour body term (e.g.
    // C(y) in `R(x,y) ∧ C(y) -> D(x)`) may bind to any head term, including a
    // function term C(f(x)).  (Pure syntactic unification — sound regardless
    // of the body term's role.)
    fn central_ok(b: Term, h: Term) -> bool {
        !is_central(b) || is_central(h) || is_individual(h)
    }
    match (body, head_max) {
        (Pred::Concept { iri: i1, t: t1 }, Pred::Concept { iri: i2, t: t2 }) => {
            i1 == i2 && central_ok(*t1, *t2)
        }
        (
            Pred::Role {
                iri: i1,
                s: s1,
                t: t1,
            },
            Pred::Role {
                iri: i2,
                s: s2,
                t: t2,
            },
        ) => i1 == i2 && central_ok(*s1, *s2) && central_ok(*t1, *t2),
        _ => false,
    }
}

fn unify(sigma: &mut CentralSubst, body: &Pred, head: &Pred) -> bool {
    match (body, head) {
        (Pred::Concept { iri: i1, t: t1 }, Pred::Concept { iri: i2, t: t2 }) => {
            i1 == i2 && sigma.add(*t1, *t2)
        }
        (
            Pred::Role {
                iri: i1,
                s: s1,
                t: t1,
            },
            Pred::Role {
                iri: i2,
                s: s2,
                t: t2,
            },
        ) => i1 == i2 && sigma.add(*s1, *s2) && sigma.add(*t1, *t2),
        _ => false,
    }
}

// ------------------- Hyper join: exact candidate narrowing -------------------
//
// Qualified at-most cardinality clauses
//   `G(x) ∧ R(x,y1) ∧ C(y1) ∧ … ∧ R(x,yk) ∧ C(yk) → ⋁_{i<j} yi ≈ yj`
// are the worst shape for the generic Hyper join.  Each body position gets its
// own candidate posting — every maximal `C(·)` head for the fillers, every
// maximal `R(x,·)` head for the edges — and those postings are built
// INDEPENDENTLY: the filler position does not know which terms actually carry
// an R-edge, and the edge position does not know which targets actually carry
// C.  The backtracking join then binds `y1 … yk` from the (wide) concept
// postings before it ever consults an edge position, so the enumeration is
// `|C-postings|^k` even though only the R-successors that are C can appear in
// any resolvent.  Measured on ORE 1194: raw per-firing candidate-width products
// of 1M-12M, hundreds of firings during post-Pred context saturation.
//
// Two exact narrowings fix that, both of which preserve the resolvent multiset
// AND its enumeration order (see `reduce_hyper_candidates` and the determined
// fast path in `hyper_join`):
//
//   1. a *semijoin reduction* (relational arc consistency) over the candidate
//      lists: a candidate that binds a shared body variable to a term no other
//      position mentioning that variable can supply cannot occur in ANY
//      unifiable combination, so it is dropped before the join.  For the
//      cardinality shape this intersects the R-target postings with the
//      C-filler postings and leaves exactly the witnesses of `∃R.C`;
//   2. an *indexed lookup* at join positions whose body atom is already fully
//      determined by the bindings made so far, replacing the linear rescan of
//      the whole posting with a hash probe for the one instantiated predicate.
//
// Neither changes the calculus: the derived resolvents, the literal ordering,
// redundancy and the Nom/ground special cases are untouched, so no Lean
// re-certification is needed (this is candidate enumeration, not derivation).

/// Cap on semijoin-reduction rounds.  Each round strictly shrinks some
/// candidate list, so the loop terminates on its own; the cap only bounds the
/// worst-case rescan cost of a pathological clause.  Stopping early leaves
/// *more* candidates, never fewer, so the join result is unaffected.
const HYPER_REDUCE_MAX_ROUNDS: usize = 8;

/// Raw Cartesian width product below which the reduction is skipped: the pass
/// is linear in the total posting length, which is not worth paying for the
/// two- and three-candidate joins that dominate saturation.  Purely a cost
/// gate — running or skipping it yields the identical resolvent sequence.
const HYPER_REDUCE_MIN_PRODUCT: u128 = 1 << 10;

/// Candidate-list length from which a fully determined body position builds a
/// hash index instead of scanning the list for the instantiated predicate.
const HYPER_DETERMINED_INDEX_MIN: usize = 16;

/// `KM_NO_HYPER_NARROW`: restore the pre-patch generic Hyper join (no semijoin
/// reduction, no determined-position index).  Both narrowings are exact, so
/// this exists only as an A/B kill switch for corpus measurements.
fn hyper_narrow_default() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| std::env::var_os("KM_NO_HYPER_NARROW").is_none())
}

thread_local! {
    /// Per-thread narrowing state, seeded from the environment on first use.
    /// Thread-local (like `BRANCH_ORDERED`) so the differential tests can flip
    /// it around a single `hyper` call without an env race between tests.
    static HYPER_NARROW: std::cell::Cell<Option<bool>> = const { std::cell::Cell::new(None) };
}

#[inline]
fn hyper_narrow() -> bool {
    HYPER_NARROW.with(|flag| match flag.get() {
        Some(on) => on,
        None => {
            let on = hyper_narrow_default();
            flag.set(Some(on));
            on
        }
    })
}

/// Test hook for the on/off differential of the narrowing (see `hyper_narrow`).
#[cfg(test)]
fn set_hyper_narrow(on: bool) {
    HYPER_NARROW.with(|flag| flag.set(Some(on)));
}

/// The image `unify` would force on `term`, or `None` when `term` is still a
/// free join key (`unify` would bind it to whatever the candidate supplies).
///
/// This mirrors `CentralSubst::add` exactly, which is what the join tests:
/// the central variable is keyed under `X` and, outside the ground context,
/// is pinned to `X` even before any premise binds it; every other body term
/// (neighbour variable, individual, function symbol) is its own key and is
/// determined only once some premise has bound it.  Deliberately NOT
/// `sigma.apply`, which resolves an unbound `f(x)` to `f(o)` under a grounded
/// central — `add` does not, and the join follows `add`.
#[inline]
fn hyper_bound_image(term: Term, sigma: &CentralSubst) -> Option<Term> {
    if is_central(term) {
        return match sigma.get(X) {
            Some(image) => Some(image),
            // Non-ground contexts: `add(X, o)` accepts only `o == X`.
            None => (!sigma.allow_ground).then_some(X),
        };
    }
    sigma.get(term)
}

/// The single predicate a body atom can still match, when `sigma` already
/// determines every one of its terms.  `unify(sigma, body, p)` then succeeds
/// exactly for `p == hyper_determined_instance(body, sigma).unwrap()`, and
/// binds nothing new (both directions follow from `hyper_bound_image` mirroring
/// `CentralSubst::add`).  `None` when some term is still a free join key.
#[inline]
fn hyper_determined_instance(body: &Pred, sigma: &CentralSubst) -> Option<Pred> {
    Some(match *body {
        Pred::Concept { iri, t } => Pred::Concept {
            iri,
            t: hyper_bound_image(t, sigma)?,
        },
        Pred::Role { iri, s, t } => Pred::Role {
            iri,
            s: hyper_bound_image(s, sigma)?,
            t: hyper_bound_image(t, sigma)?,
        },
    })
}

/// The term `matched` forces on join key `key`, or `None` if this body atom
/// does not constrain that key.  A body atom mentioning the key twice
/// (`R(y,y)`) can only have been matched by a candidate that agrees on both
/// positions, so returning the first is exact.
#[inline]
fn hyper_induced_value(body: &Pred, matched: &Pred, key: Term) -> Option<Term> {
    match (body, matched) {
        (Pred::Concept { t, .. }, Pred::Concept { t: value, .. }) => (*t == key).then_some(*value),
        (
            Pred::Role { s, t, .. },
            Pred::Role {
                s: source,
                t: target,
                ..
            },
        ) => {
            if *s == key {
                Some(*source)
            } else if *t == key {
                Some(*target)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Exact semijoin reduction ("witness intersection") of Hyper's per-position
/// candidate lists.  Returns `false` when a position is emptied, i.e. the
/// clause provably has no resolvent at all for this side premise.
///
/// For every body term still free after the side unification, the candidates at
/// each position mentioning it induce a *domain* of possible images.  A
/// complete assignment must pick one image per key, consistent across every
/// position, so any candidate whose induced image lies outside the intersection
/// of those domains is in no unifiable combination and cannot contribute a
/// resolvent.  Dropping it is therefore result-preserving, not an
/// approximation; the removals are iterated because a removal can shrink a
/// domain and expose further dead candidates.
///
/// The lists are filtered in place and stay SUBSEQUENCES of the originals.
/// That, plus the caller keeping the position order keyed on the *raw* widths,
/// is what makes the narrowed join emit exactly the generic join's resolvents
/// in exactly the generic join's order (a dropped candidate contributes no
/// leaf, so it contributes nothing to the sequence either).
///
/// On the qualified at-most cardinality shape this is precisely the direct
/// enumeration of `(role target, filler concept)` witnesses: the filler
/// position keeps only terms carrying an R-edge from the (already bound)
/// central source, and the edge position keeps only edges whose target carries
/// the filler concept.
fn reduce_hyper_candidates(
    oc: &OntologyClause,
    candidates: &mut [Vec<(usize, Pred)>],
    sigma: &CentralSubst,
) -> bool {
    debug_assert_eq!(candidates.len(), oc.body.len());
    // Free join keys, with the body positions that constrain each.
    let mut keys: SmallVec<[Term; 4]> = SmallVec::new();
    let mut key_positions: SmallVec<[SmallVec<[usize; 4]>; 4]> = SmallVec::new();
    for (position, atom) in oc.body.iter().enumerate() {
        let terms: [Option<Term>; 2] = match *atom {
            Pred::Concept { t, .. } => [Some(t), None],
            Pred::Role { s, t, .. } => [Some(s), Some(t)],
        };
        for term in terms.into_iter().flatten() {
            // Terms the side premise already pinned need no cross-position
            // intersection: every candidate list was built by unifying against
            // that same substitution, so all of them already agree there.
            if hyper_bound_image(term, sigma).is_some() {
                continue;
            }
            match keys.iter().position(|&key| key == term) {
                Some(known) => {
                    if !key_positions[known].contains(&position) {
                        key_positions[known].push(position);
                    }
                }
                None => {
                    keys.push(term);
                    let mut positions: SmallVec<[usize; 4]> = SmallVec::new();
                    positions.push(position);
                    key_positions.push(positions);
                }
            }
        }
    }
    // A key confined to one position carries no cross-position information.
    if !key_positions.iter().any(|positions| positions.len() >= 2) {
        return true;
    }
    let mut live: SmallVec<[Vec<bool>; 8]> = candidates
        .iter()
        .map(|list| vec![true; list.len()])
        .collect();
    let mut counts: SmallVec<[usize; 8]> = candidates.iter().map(Vec::len).collect();
    let mut allowed: Vec<Term> = Vec::new();
    let mut domain: Vec<Term> = Vec::new();
    let mut narrowed = false;
    for _round in 0..HYPER_REDUCE_MAX_ROUNDS {
        let mut changed = false;
        for (key_index, positions) in key_positions.iter().enumerate() {
            if positions.len() < 2 {
                continue;
            }
            let key = keys[key_index];
            allowed.clear();
            for (slot, &position) in positions.iter().enumerate() {
                domain.clear();
                for (entry, &(_, matched)) in candidates[position].iter().enumerate() {
                    if !live[position][entry] {
                        continue;
                    }
                    if let Some(value) = hyper_induced_value(&oc.body[position], &matched, key) {
                        domain.push(value);
                    }
                }
                domain.sort_unstable();
                domain.dedup();
                if slot == 0 {
                    allowed.clone_from(&domain);
                } else {
                    // `allowed` stays sorted: `retain` preserves order.
                    allowed.retain(|value| domain.binary_search(value).is_ok());
                }
                if allowed.is_empty() {
                    break;
                }
            }
            for &position in positions.iter() {
                for (entry, &(_, matched)) in candidates[position].iter().enumerate() {
                    if !live[position][entry] {
                        continue;
                    }
                    if let Some(value) = hyper_induced_value(&oc.body[position], &matched, key) {
                        if allowed.binary_search(&value).is_err() {
                            live[position][entry] = false;
                            counts[position] -= 1;
                            changed = true;
                        }
                    }
                }
                if counts[position] == 0 {
                    return false;
                }
            }
        }
        narrowed |= changed;
        if !changed {
            break;
        }
    }
    if narrowed {
        for (position, list) in candidates.iter_mut().enumerate() {
            if counts[position] == list.len() {
                continue;
            }
            let keep = &live[position];
            let mut entry = 0usize;
            list.retain(|_| {
                let live_entry = keep[entry];
                entry += 1;
                live_entry
            });
        }
    }
    true
}

/// Lazily built per-position index from an instantiated predicate to the
/// entries of that position's candidate list carrying it, used by the join at
/// body positions whose terms `sigma` already determines.  Entry ids stay in
/// candidate-list order, so probing the index visits exactly the candidates a
/// linear rescan would accept, in the same order.
struct DeterminedIndex {
    enabled: bool,
    /// Per body position: how many times it has been probed, and its index once
    /// built.  Empty until a long list is probed (see `hits`).
    per_position: Vec<(u32, Option<HashMap<Pred, SmallVec<[u32; 2]>>>)>,
}

impl DeterminedIndex {
    /// Allocation-free when narrowing is off or no position is ever probed.
    fn new(enabled: bool) -> DeterminedIndex {
        DeterminedIndex {
            enabled,
            per_position: Vec::new(),
        }
    }

    /// Collect the entries of `candidates[position]` matching `wanted`.
    ///
    /// Short lists are scanned: an equality test per entry is cheaper than
    /// hashing, and still strictly less work than the generic join's `unify`
    /// per entry.  A long list is indexed, but only from its SECOND probe on —
    /// a position probed once (typically one bound from the exact-predicate
    /// posting, where every entry carries the same predicate anyway) would pay
    /// a full hash build to answer a single question.  Both branches return the
    /// same entries in the same order, so this is a pure cost choice.
    fn hits(
        &mut self,
        position: usize,
        candidates: &[Vec<(usize, Pred)>],
        wanted: &Pred,
        out: &mut SmallVec<[u32; 4]>,
    ) {
        let list = &candidates[position];
        let scan = |out: &mut SmallVec<[u32; 4]>| {
            for (entry, &(_, matched)) in list.iter().enumerate() {
                if matched == *wanted {
                    out.push(entry as u32);
                }
            }
        };
        if list.len() < HYPER_DETERMINED_INDEX_MIN {
            scan(out);
            return;
        }
        if self.per_position.len() < candidates.len() {
            self.per_position
                .resize_with(candidates.len(), || (0, None));
        }
        let slot = &mut self.per_position[position];
        slot.0 = slot.0.saturating_add(1);
        if slot.0 < 2 && slot.1.is_none() {
            scan(out);
            return;
        }
        let index = slot.1.get_or_insert_with(|| {
            let mut index: HashMap<Pred, SmallVec<[u32; 2]>> =
                HashMap::with_capacity_and_hasher(list.len(), FxBuild::default());
            for (entry, &(_, matched)) in list.iter().enumerate() {
                index.entry(matched).or_default().push(entry as u32);
            }
            index
        });
        if let Some(entries) = index.get(wanted) {
            out.extend_from_slice(entries);
        }
    }
}

// -------------------------------- ontology ---------------------------------

#[derive(Clone, Default)]
struct Ontology {
    clauses: Vec<OntologyClause>,
    facts: Vec<usize>, // indices of empty-body clauses (x-form only)
    /// Ground facts (empty-body clauses whose head mentions an individual),
    /// keyed by each individual they mention. Seeded fully into the ground
    /// context and on demand into a context that first derives an atom about
    /// that individual (docs/NOMINALS-CB.md); empty without nominal mode.
    ground_facts: HashMap<Term, Vec<usize>>,
    /// Every input individual occurring in some ontology clause (body or
    /// head), in first occurrence order. Grounded Hyper (σ(x) ∈ Σo) with an
    /// EMPTY body instantiates each x-form fact at every one of them in the
    /// ground context; empty without nominal mode. Additional nominals of the
    /// Nom rule are not included: the composite layout (`KM_COMP_FN_BITS`)
    /// is sized for input individuals, so `f(o')` is not representable.
    individuals: Vec<Term>,
    individual_set: HashSet<Term>,
    concept_clauses: HashMap<Iri, Vec<usize>>, // body Concept(iri,x)
    forward_role_clauses: HashMap<Iri, Vec<usize>>, // body Role(iri,x,_)
    backward_role_clauses: HashMap<Iri, Vec<usize>>, // body Role(iri,_,x)
    /// clauses with *any* body Concept(iri, _) (central or neighbour term)
    concept_body_any: HashMap<Iri, Vec<usize>>,
    /// clauses with *any* body Role(iri, _, _)
    role_body_any: HashMap<Iri, Vec<usize>>,
    /// The overwhelmingly common absorbed-existential shape
    /// `C(y) ∧ R(x,y) -> D(x)`, indexed by `(R,C)` instead of placing every
    /// such clause in R's broad Hyper posting. Values are sorted `(C,clause)`
    /// pairs, so a role side premise probes only concepts that are actually
    /// present at its target term. This is a compact two-column join index, not
    /// a reasoning shortcut: Hyper still applies the original clauses.
    role_target_concept_body: HashMap<Iri, Vec<(Iri, usize)>>,
}

impl Ontology {
    /// Append one normal-form clause and extend every immutable-looking lookup
    /// table used by Hyper and context initialisation.  `mark_nothing` enables
    /// the one-shot direct-bottom optimisation used while constructing a fresh
    /// engine.  Retained insertion leaves that optimisation unchanged: making
    /// an already ordered concept a static `nothing` symbol would change the
    /// cached maximal-literal masks, while replaying the new `C -> bottom`
    /// clause derives the same contradiction without changing the ordering.
    fn push_clause(&mut self, sig: &mut Sig, c: OntologyClause, mark_nothing: bool) -> usize {
        let idx = self.clauses.len();
        {
            let mut inds: Vec<Term> = Vec::new();
            for p in &c.body {
                pred_inds(p, &mut inds);
            }
            for l in &c.head {
                lit_inds(l, &mut inds);
            }
            for o in inds {
                if self.individual_set.insert(o) {
                    self.individuals.push(o);
                }
            }
        }
        if c.body.is_empty() {
            // Ground facts (heads mentioning an individual) seed the ground
            // context fully and other contexts on demand.
            let mut inds: Vec<Term> = Vec::new();
            for l in &c.head {
                lit_inds(l, &mut inds);
            }
            if inds.is_empty() {
                self.facts.push(idx);
            } else {
                for o in inds {
                    self.ground_facts.entry(o).or_default().push(idx);
                }
            }
        } else {
            let guarded_role = if c.body.len() == 2 {
                let pair = match (c.body[0], c.body[1]) {
                    (
                        Pred::Concept {
                            iri: concept,
                            t: ct,
                        },
                        Pred::Role {
                            iri: role,
                            s,
                            t: rt,
                        },
                    )
                    | (
                        Pred::Role {
                            iri: role,
                            s,
                            t: rt,
                        },
                        Pred::Concept {
                            iri: concept,
                            t: ct,
                        },
                    ) if ct == rt && is_central(s) && is_neighbour(rt) => Some((role, concept)),
                    _ => None,
                };
                pair
            } else {
                None
            };
            if mark_nothing && c.body.len() == 1 && c.head.is_empty() {
                if let Pred::Concept { iri, .. } = c.body[0] {
                    if (iri as usize) < sig.nothing.len() {
                        sig.nothing[iri as usize] = true;
                    }
                }
            }
            for b in &c.body {
                match *b {
                    Pred::Concept { iri, t } => {
                        self.concept_body_any.entry(iri).or_default().push(idx);
                        if is_central(t) {
                            sig.concept_succ_trigger[iri as usize] = true;
                            self.concept_clauses.entry(iri).or_default().push(idx);
                        }
                    }
                    Pred::Role { iri, s, t } => {
                        match guarded_role {
                            Some((guard_role, concept)) if iri == guard_role => {
                                self.role_target_concept_body
                                    .entry(iri)
                                    .or_default()
                                    .push((concept, idx));
                            }
                            _ => self.role_body_any.entry(iri).or_default().push(idx),
                        }
                        if is_central(s) {
                            sig.forward_role_succ_trigger[iri as usize] = true;
                            self.forward_role_clauses.entry(iri).or_default().push(idx);
                        }
                        if is_central(t) {
                            sig.backward_role_succ_trigger[iri as usize] = true;
                            self.backward_role_clauses.entry(iri).or_default().push(idx);
                        }
                    }
                }
            }
        }
        self.clauses.push(c);
        idx
    }

    /// Candidate lists are append-only by ontology-clause id.  A clause can
    /// mention the same predicate more than once, so canonicalise after a
    /// batch of appends just as fresh construction does.
    fn canonicalise_candidates(&mut self) {
        for v in self.concept_body_any.values_mut() {
            v.sort_unstable();
            v.dedup();
        }
        for v in self.role_body_any.values_mut() {
            v.sort_unstable();
            v.dedup();
        }
        for v in self.role_target_concept_body.values_mut() {
            v.sort_unstable();
            v.dedup();
        }
    }

    /// Candidate ontology clauses that may resolve with a context-clause head
    /// predicate `max` (i.e. have a body atom that can unify with `max`).
    /// Over-approximates by predicate iri; `can_unify` filters precisely.
    /// `q` derives `p` through one ontology clause `B → H` with a single body
    /// and a single head atom: `B` unifies with `q` and the instance of `H`
    /// is `p` (told subclass, role inclusion, inverse role).
    fn single_premise_entails(&self, q: &Pred, p: &Pred) -> bool {
        self.clauses_cand(q).iter().any(|&ci| {
            let c = &self.clauses[ci];
            if c.body.len() != 1 || c.head.len() != 1 {
                return false;
            }
            let Lit::P(h) = c.head[0] else { return false };
            let mut sigma = CentralSubst::new(false);
            unify(&mut sigma, &c.body[0], q) && h.apply(&|v| sigma.apply(v)) == *p
        })
    }

    fn clauses_cand(&self, max: &Pred) -> &[usize] {
        match *max {
            Pred::Concept { iri, .. } => self
                .concept_body_any
                .get(&iri)
                .map(|v| v.as_slice())
                .unwrap_or(&[]),
            Pred::Role { iri, .. } => self
                .role_body_any
                .get(&iri)
                .map(|v| v.as_slice())
                .unwrap_or(&[]),
        }
    }
}

/// Statistics for the deterministic same-individual quotient applied before
/// the nominal ground context is built. Konclude performs the corresponding
/// operation by resolving each asserted nominal to its process node and then
/// merging the nodes, their labels, links, and distinctness data into one
/// representative. KM stores those data as ground clauses, so rewriting every
/// occurrence to the least representative is the clause-level form of the
/// same deterministic merge.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct GroundEqualityMergeStats {
    asserted_pairs: usize,
    merged_aliases: usize,
    clauses_before: usize,
    clauses_after: usize,
}

fn input_max_individual(clauses: &[OntologyClause]) -> i32 {
    let mut max_ind = 0;
    let mut see = |t: Term| {
        if is_individual(t) {
            max_ind = max_ind.max(ind_id(t));
        } else if is_comp(t) {
            max_ind = max_ind.max(ind_id(comp_parts(t).1));
        }
    };
    for clause in clauses {
        for pred in &clause.body {
            match *pred {
                Pred::Concept { t, .. } => see(t),
                Pred::Role { s, t, .. } => {
                    see(s);
                    see(t);
                }
            }
        }
        for literal in &clause.head {
            match *literal {
                Lit::P(Pred::Concept { t, .. }) => see(t),
                Lit::P(Pred::Role { s, t, .. }) => {
                    see(s);
                    see(t);
                }
                Lit::Eq { s, t } | Lit::Ineq { s, t } => {
                    see(s);
                    see(t);
                }
            }
        }
    }
    max_ind
}

fn ground_equality_find(parent: &mut [u32], id: u32) -> u32 {
    let mut root = id;
    while parent[root as usize] != root {
        root = parent[root as usize];
    }
    let mut current = id;
    while parent[current as usize] != root {
        let next = parent[current as usize];
        parent[current as usize] = root;
        current = next;
    }
    root
}

fn ground_equality_union_min(parent: &mut [u32], left: u32, right: u32) {
    let left_root = ground_equality_find(parent, left);
    let right_root = ground_equality_find(parent, right);
    if left_root != right_root {
        let (keep, merge) = if left_root < right_root {
            (left_root, right_root)
        } else {
            (right_root, left_root)
        };
        parent[merge as usize] = keep;
    }
}

/// The individual `o` of a one-element domain, if the clause set forces it:
/// some clause `B_1(x) ∧ … ∧ B_n(x) → x ≈ o` (n ≥ 0) whose body concepts are
/// all forced on every element, where the forced concepts are the least set
/// closed under body-free unit clauses `→ D(x)` and Horn clauses
/// `B_1(x) ∧ … ∧ B_n(x) → D(x)` over forced `B_i`. This is the clause form of
/// `⊤ ⊑ {o}` (`→ N(x)`, `N(x) → x ≈ o`). `KM_NO_DOMAIN_SINGLETON` disables it
/// (diagnostic).
fn forced_domain_singleton(clauses: &[OntologyClause]) -> Option<Term> {
    if std::env::var_os("KM_NO_DOMAIN_SINGLETON").is_some() {
        return None;
    }
    let concept_on_x = |p: &Pred| match *p {
        Pred::Concept { iri, t } if t == X => Some(iri),
        _ => None,
    };
    // Horn clauses over unary atoms on `x` with one concept head on `x`.
    let mut horn: Vec<(Vec<Iri>, Iri)> = Vec::new();
    let mut merges: Vec<(Vec<Iri>, Term)> = Vec::new();
    for clause in clauses {
        if clause.head.len() != 1 {
            continue;
        }
        let Some(body) = clause.body.iter().map(concept_on_x).collect::<Option<Vec<Iri>>>() else {
            continue;
        };
        match clause.head[0] {
            Lit::P(p) => {
                if let Some(d) = concept_on_x(&p) {
                    horn.push((body, d));
                }
            }
            Lit::Eq { s, t } => {
                if s == X && is_individual(t) {
                    merges.push((body, t));
                } else if t == X && is_individual(s) {
                    merges.push((body, s));
                }
            }
            Lit::Ineq { .. } => {}
        }
    }
    if merges.is_empty() {
        return None;
    }
    let mut forced: HashSet<Iri> = HashSet::default();
    loop {
        let before = forced.len();
        for (body, d) in &horn {
            if !forced.contains(d) && body.iter().all(|b| forced.contains(b)) {
                forced.insert(*d);
            }
        }
        if forced.len() == before {
            break;
        }
    }
    merges
        .iter()
        .filter(|(body, _)| body.iter().all(|b| forced.contains(b)))
        .map(|&(_, o)| o)
        .min()
}

/// One-element domain (docs/V1.7.0-NOMINAL-COVER.md): when the clause set
/// forces `x ≈ o` on every element (`forced_domain_singleton`), add the unit
/// `→ a ≈ o` for every other individual `a` of the clause set, so that
/// `merge_asserted_ground_equalities` merges all individuals into one. Each
/// added unit is the ground instance at `a` of clauses of the set (the forcing
/// Horn chain and the merge clause, resolved), hence entailed, and the
/// quotient that follows is exact. Returns the number of added units.
fn add_domain_singleton_equalities(clauses: &mut Vec<OntologyClause>) -> usize {
    let Some(o) = forced_domain_singleton(clauses) else {
        return 0;
    };
    let mut inds: Vec<Term> = Vec::new();
    let mut see = |t: Term| {
        if is_individual(t) {
            inds.push(t);
        } else if is_comp(t) {
            inds.push(comp_parts(t).1);
        }
    };
    for clause in clauses.iter() {
        for pred in &clause.body {
            match *pred {
                Pred::Concept { t, .. } => see(t),
                Pred::Role { s, t, .. } => {
                    see(s);
                    see(t);
                }
            }
        }
        for literal in &clause.head {
            match *literal {
                Lit::P(Pred::Concept { t, .. }) => see(t),
                Lit::P(Pred::Role { s, t, .. }) => {
                    see(s);
                    see(t);
                }
                Lit::Eq { s, t } | Lit::Ineq { s, t } => {
                    see(s);
                    see(t);
                }
            }
        }
    }
    inds.sort_unstable();
    inds.dedup();
    let mut added = 0;
    for a in inds {
        if a != o {
            clauses.push(OntologyClause::new(Vec::new(), vec![Lit::eq(a, o)]));
            added += 1;
        }
    }
    added
}

/// Eagerly merge unconditional named-individual equalities.
///
/// Only unit ground facts `top -> o1 = o2` participate. A conditional or
/// disjunctive equality is deliberately ignored because treating it as an
/// asserted merge would be unsound. After computing the transitive closure,
/// every individual occurrence is rewritten to the least id in its class,
/// tautological equality clauses are removed, collapsed inequalities become
/// empty-head clashes, and duplicate clauses are coalesced. This is an exact
/// equality quotient, not an approximation: all labels and role links from an
/// alias are transferred to the same representative, just as in Konclude's
/// deterministic `getMergedIndividualNodes`/`mergeIndividualNodeInto` path.
fn merge_asserted_ground_equalities(
    clauses: Vec<OntologyClause>,
) -> (Vec<OntologyClause>, i32, GroundEqualityMergeStats) {
    let max_ind = input_max_individual(&clauses);
    let mut stats = GroundEqualityMergeStats {
        clauses_before: clauses.len(),
        clauses_after: clauses.len(),
        ..GroundEqualityMergeStats::default()
    };
    if max_ind == 0 {
        return (clauses, max_ind, stats);
    }

    let mut parent: Vec<u32> = (0..=max_ind as u32).collect();
    for clause in &clauses {
        if clause.body.is_empty() && clause.head.len() == 1 {
            if let Lit::Eq { s, t } = clause.head[0] {
                if is_individual(s) && is_individual(t) {
                    stats.asserted_pairs += 1;
                    ground_equality_union_min(&mut parent, ind_id(s) as u32, ind_id(t) as u32);
                }
            }
        }
    }
    for id in 1..=max_ind as u32 {
        let representative = ground_equality_find(&mut parent, id);
        parent[id as usize] = representative;
        stats.merged_aliases += usize::from(representative != id);
    }
    if stats.merged_aliases == 0 {
        return (clauses, max_ind, stats);
    }

    let canonical_term = |term: Term| {
        if is_individual(term) {
            ind_term(parent[ind_id(term) as usize] as i32)
        } else if is_comp(term) {
            let (function, individual) = comp_parts(term);
            let representative = ind_term(parent[ind_id(individual) as usize] as i32);
            comp_term(function, representative)
        } else {
            term
        }
    };
    let mut merged: Vec<OntologyClause> = Vec::with_capacity(clauses.len());
    let mut index: HashMap<u64, Vec<usize>> = HashMap::default();
    for clause in clauses {
        let body: Vec<Pred> = clause
            .body
            .iter()
            .map(|pred| pred.apply(&canonical_term))
            .collect();
        let mut head: Vec<Lit> = clause
            .head
            .iter()
            .map(|literal| literal.apply(&canonical_term))
            .collect();
        // A true equality makes the disjunctive head true, hence the whole
        // clause tautological. A false inequality contributes no disjunct.
        if head.iter().any(Lit::is_valid_equation) {
            continue;
        }
        head.retain(|literal| !literal.is_invalid_equation());
        let rewritten = OntologyClause::new(body, head);
        let hash = content_hash(&(&rewritten.body, &rewritten.head));
        let duplicate = index.get(&hash).is_some_and(|candidates| {
            candidates.iter().any(|&candidate| {
                merged[candidate].body == rewritten.body && merged[candidate].head == rewritten.head
            })
        });
        if duplicate {
            continue;
        }
        let id = merged.len();
        merged.push(rewritten);
        index.entry(hash).or_default().push(id);
    }
    stats.clauses_after = merged.len();
    (merged, max_ind, stats)
}

/// Detect named concepts that the normalised clause set proves equivalent to a
/// finite union of exact nominal proxies.  The frontend represents
/// `A ≡ {o1,…,on}` as an auxiliary `Q` with
///
/// * `A(x) → Q(x)` and `Q(x) → A(x)`,
/// * `Q(x) → N1(x) ∨ … ∨ Nn(x)` and every `Ni(x) → Q(x)`, and
/// * `Ni(x) → x ≈ oi` (plus the ground nominal fact).
///
/// We recognise the proof obligations from the clauses rather than trusting
/// auxiliary names.  This is the certificate used by the nominal-label reuse
/// path: if any direction is absent, the query stays on ordinary CB saturation.
fn detect_nominal_enumerations(sig: &Sig, clauses: &[OntologyClause]) -> HashMap<Iri, Vec<Term>> {
    let mut nominal_individual: HashMap<Iri, Term> = HashMap::default();
    let mut nominal_facts: HashSet<(Iri, Term)> = HashSet::default();
    let mut edges: HashSet<(Iri, Iri)> = HashSet::default();
    let mut forward: HashMap<Iri, Vec<Iri>> = HashMap::default();
    let mut reverse: HashMap<Iri, Vec<Iri>> = HashMap::default();

    for clause in clauses {
        if clause.body.is_empty() && clause.head.len() == 1 {
            if let Lit::P(Pred::Concept { iri, t }) = clause.head[0] {
                if is_individual(t) {
                    nominal_facts.insert((iri, t));
                }
            }
        }
    }
    for clause in clauses {
        if clause.body.len() != 1 || clause.head.len() != 1 {
            continue;
        }
        let Pred::Concept { iri: from, t: X } = clause.body[0] else {
            continue;
        };
        match clause.head[0] {
            Lit::P(Pred::Concept { iri: to, t: X }) => {
                if edges.insert((from, to)) {
                    forward.entry(from).or_default().push(to);
                    reverse.entry(to).or_default().push(from);
                }
            }
            Lit::Eq { s, t } => {
                let individual = if s == X && is_individual(t) {
                    Some(t)
                } else if t == X && is_individual(s) {
                    Some(s)
                } else {
                    None
                };
                if let Some(o) = individual.filter(|&o| nominal_facts.contains(&(from, o))) {
                    nominal_individual.insert(from, o);
                }
            }
            _ => {}
        }
    }

    let reachable = |start: Iri, graph: &HashMap<Iri, Vec<Iri>>| {
        let mut seen: HashSet<_> = [start].into_iter().collect();
        let mut todo = vec![start];
        while let Some(node) = todo.pop() {
            if let Some(next) = graph.get(&node) {
                for &n in next {
                    if seen.insert(n) {
                        todo.push(n);
                    }
                }
            }
        }
        seen
    };

    let mut out: HashMap<Iri, Vec<Term>> = HashMap::default();
    for clause in clauses {
        if clause.body.len() != 1 || clause.head.is_empty() {
            continue;
        }
        let Pred::Concept { iri: q, t: X } = clause.body[0] else {
            continue;
        };
        let mut proxies = Vec::with_capacity(clause.head.len());
        let mut individuals = Vec::with_capacity(clause.head.len());
        let mut exact_nominal_union = true;
        for &literal in &clause.head {
            let Lit::P(Pred::Concept { iri: nominal, t: X }) = literal else {
                exact_nominal_union = false;
                break;
            };
            let Some(&individual) = nominal_individual.get(&nominal) else {
                exact_nominal_union = false;
                break;
            };
            proxies.push(nominal);
            individuals.push(individual);
        }
        // The reverse implications prove `N1 ∨ … ∨ Nn ⊑ Q`; without
        // them this is only an upper bound on Q and cannot certify either the
        // complete subsumer set or satisfiability.
        if !exact_nominal_union || !proxies.iter().all(|&n| edges.contains(&(n, q))) {
            continue;
        }
        individuals.sort_unstable();
        individuals.dedup();

        let q_forward = reachable(q, &forward);
        let q_reverse = reachable(q, &reverse);
        for iri in 0..sig.concept_names.len() as Iri {
            if sig.is_internal(iri) || sig.is_nothing_concept(iri) {
                continue;
            }
            if q_forward.contains(&iri) && q_reverse.contains(&iri) {
                out.entry(iri).or_insert_with(|| individuals.clone());
            }
        }
    }
    out
}

// ------------------------------- contexts ----------------------------------

/// One *layer* of a context's clause store: a worked-off id list, the active
/// clause-key set, every posting index, and the semi-naive Pred/Succ pools —
/// all maintained in insertion order by `index_clause` / `index_active_clause`
/// / `seed`.
///
/// A context reads a shared, immutable **base** layer followed by its own
/// **delta** layer (see `Context.base` / `Context.delta`).  Both layers are the
/// same type and are populated by the same insertion routines, which is what
/// makes the split exact: the base layer is *literally* the state the old
/// per-context seeding loop produced for the shared closure, and a fresh
/// context's delta is empty, so the concatenated view starts out identical to
/// the fully-materialised representation.
#[derive(Clone, Default)]
struct ClauseLayer {
    /// Worked-off clauses, as ids into the engine-level clause arena for this
    /// context's ordering domain (root / non-root).  The arena is content-
    /// interned and append-only, so identical clauses derived in thousands of
    /// contexts (notably the seeded shared closure) are stored once; ids are
    /// stable and ascend in work-off order.
    worked_off: Vec<u32>,
    /// Arena ids of the clauses currently in `worked_off` ∪ `todo` (the arena
    /// id IS the canonical content key, so this replaces the old full
    /// (body, head) copy used for duplicate detection).
    clause_keys: HashSet<u32>,
    /// Index from a head-predicate iri to the (ascending, de-duplicated)
    /// `worked_off` indices of clauses having a *maximal* head predicate with
    /// that iri.  Lets Hyper find unification candidates without scanning all
    /// of `worked_off`.  Concept and role iris live in separate namespaces, so
    /// they are indexed separately; `can_unify` still filters precisely.
    head_concept_index: HashMap<Iri, Posting>,
    head_role_index: HashMap<Iri, Posting>,
    /// Role postings refined by one fixed ground endpoint. In the nominal root,
    /// Hyper commonly joins `C(y)` with `R(x,y)`: after the side fact binds
    /// `y=o`, Sequoia's substitution-aware lookup visits only `R(_,o)` rather
    /// than every assertion of `R`. The other endpoint may remain a variable
    /// (`S(o,y)` is a crucial Nom premise), so indexing only fully ground roles
    /// is incomplete. These postings contain every maximal role whose indexed
    /// endpoint is an individual or grounded successor.
    ground_role_source_index: HashMap<(Iri, Term), Posting>,
    ground_role_target_index: HashMap<(Iri, Term), Posting>,
    /// Exact maximal-head predicate lookup used by Pred.  This mirrors
    /// Sequoia's `maxHeadPredicateIndex`: unlike Hyper, Pred does not unify a
    /// body atom, it matches the already-substituted predicate exactly.  The
    /// IRI indexes above remain the broader candidate indexes used by Hyper.
    max_head_pred_index: HashMap<Pred, Posting>,
    /// Clauses containing a term at a rewrite position in a maximal head
    /// literal.  This is Sequoia's `maxHeadLiteralTermIndex`, extended to
    /// nominal ground terms because KM's nominal Eq/Join rules can rewrite
    /// individuals as well as `f(x)` terms.
    max_head_term_index: HashMap<Term, Posting>,
    /// Every active clause (`worked_off` plus `todo`) indexed by each head
    /// literal other than its least one. Together with
    /// `active_min_head_lit_index` this is Sequoia's active context redundancy
    /// index: pending clauses participate in Elim without a linear scan of the
    /// pending queue. Partitioning the postings avoids storing any clause id
    /// twice while retaining an all-literal view for backward subsumption.
    active_head_lit_index: HashMap<Lit, Posting>,
    /// Every non-empty active clause indexed exactly once by its least head
    /// literal. If `candidate.head` is a subset of an incoming head, this key
    /// must occur in the incoming head. Forward subsumption can therefore scan
    /// these postings for all incoming literals and visit every possible
    /// candidate exactly once, without a generation-stamp side table.
    active_min_head_lit_index: HashMap<Lit, Posting>,
    /// Forward-subsumption candidates of this layer, by head size: a clause
    /// with a one-literal head under that literal, a two-literal head under
    /// its pair, a longer head under its three least literals (heads are
    /// sorted). A clause whose head is a subset of an incoming head has its
    /// key among the incoming literals, pairs or triples (in sorted order), so
    /// `fwd_subsumed` looks those up instead of scanning every clause that
    /// shares the least literal (docs/PER-CONTEXT-ORDERING.md section 15.3).
    /// Kept beside `active_min_head_lit_index`, which the other readers use.
    active_unit_head_index: HashMap<Lit, Posting>,
    active_min2_head_index: HashMap<(Lit, Lit), Posting>,
    active_min3_head_index: HashMap<(Lit, Lit, Lit), Posting>,
    /// Active clauses with an empty head. Such a clause can subsume a
    /// non-empty-head clause without sharing a literal, so it has a dedicated
    /// posting list.
    active_empty_head: Vec<u32>,
    /// Every active clause of this layer indexed by each of its body
    /// predicates, built on demand (`ensure_active_body_index`) once a layer
    /// is large enough for the empty-head backward subsumption scan to
    /// matter, and maintained with the active index from then on.
    active_body_index: Option<HashMap<Pred, Vec<u32>>>,
    /// The empty-head clauses of `active_empty_head`, each indexed once by
    /// its least body predicate (and those with an empty body in the list),
    /// built once the layer holds `active_body_index_min()` of them. A clause
    /// whose body is a subset of an incoming body has its least body
    /// predicate in that body, so forward subsumption visits every possible
    /// empty-head candidate exactly once.
    empty_head_body_index: Option<(HashMap<Pred, Vec<u32>>, Vec<u32>)>,
    /// Join rule (arXiv:1805.01396 Table 3): worked-off clauses indexed by
    /// each *ground* body atom (the verbatim-copied `C_i` of Pred/r-Pred),
    /// so a later-derived provider for that atom can resolve it.  Empty
    /// without individuals — the rule is inert on the SRIQ fragment.
    ground_body_index: HashMap<Pred, Vec<u32>>,
    /// Join case 3: body-empty clauses with a maximal head literal `x ≈ o`,
    /// keyed by the individual `o` (the bridge premise `Γ' → Δ'' ∨ x ≈ o`).
    bridge_index: HashMap<Term, Vec<u32>>,
    /// r-Succ side condition (*): worked-off clauses whose head contains a
    /// merge-form literal (`x ≈ o`, `y ≈ o`, `x ≈ y`) — the candidates that
    /// can block an r-Succ push (deferring to equality reasoning when this
    /// context's element may itself be a nominal or merge with its
    /// predecessor).
    merge_clauses: Vec<u32>,
    /// Semi-naive Pred propagation: append-only pool of worked-off clauses that
    /// are Pred-eligible (function-free, predicate-only head).  Entries are never
    /// removed (a clause back-subsumed out of `worked_off` is still
    /// context-entailed, so pushing it stays sound), which lets `pred_hwm` be a
    /// stable high-water mark despite `worked_off` reshuffling under back-subsume.
    /// Entries are arena ids (the arena is append-only, so the referenced
    /// clause outlives any back-subsumption).
    pred_pool: Vec<u32>,
    /// Semi-naive Succ propagation: append-only pool of worked-off clauses with a
    /// function-headed (succ-trigger candidate) maximal head predicate.
    /// Entries are arena ids.
    succ_pool: Vec<u32>,
}

/// Approximate heap bytes of one layer's four Hyper/Pred head indexes (KM_MEM
/// accounting only).
fn layer_head_index_bytes(layer: &ClauseLayer, szp: usize) -> usize {
    layer
        .head_concept_index
        .values()
        .map(|v| 16 + 4 + v.heap_capacity() * 4)
        .sum::<usize>()
        + layer
            .head_role_index
            .values()
            .map(|v| 16 + 4 + v.heap_capacity() * 4)
            .sum::<usize>()
        + layer
            .max_head_pred_index
            .values()
            .map(|v| 16 + szp + v.heap_capacity() * 4)
            .sum::<usize>()
        + layer
            .max_head_term_index
            .values()
            .map(|v| 16 + std::mem::size_of::<Term>() + v.heap_capacity() * 4)
            .sum::<usize>()
}

/// Approximate heap bytes of one layer's active redundancy index (KM_MEM only).
fn layer_redundancy_bytes(layer: &ClauseLayer) -> usize {
    layer.active_empty_head.capacity() * 4
        + layer
            .active_head_lit_index
            .values()
            .map(|v| 16 + std::mem::size_of::<Lit>() + v.heap_capacity() * 4)
            .sum::<usize>()
        + layer
            .active_min_head_lit_index
            .values()
            .map(|v| 16 + std::mem::size_of::<Lit>() + v.heap_capacity() * 4)
            .sum::<usize>()
}

/// Base-plus-delta read view of one posting list (or of a whole-layer id
/// vector such as `worked_off`).
///
/// The sequence it denotes is `base \ removed` followed by `delta`.  This is
/// exactly the id sequence the fully-materialised representation held, because:
///
///   * every base clause was inserted into the context before every delta
///     clause (the base is the seeded closure, installed at context creation),
///     and each posting is appended to in insertion order — so base ids
///     precede delta ids in the flat posting too;
///   * `removed` is the set of base ids dropped from *this* context by
///     back-subsumption.  Dropping an id from a flat posting leaves the
///     survivors in their original relative order, which is what filtering the
///     base segment reproduces;
///   * a base id is masked in *all* base postings at once, which is sound
///     because `unindex_clause`/`unindex_active_clause` likewise remove it from
///     exactly the postings `index_clause`/`index_active_clause` inserted it
///     into, and it occurs in no other posting.
#[derive(Clone, Copy)]
struct PostingView<'a> {
    base: &'a [u32],
    delta: &'a [u32],
    removed: &'a HashSet<u32>,
}

/// Union of the disjoint least-literal and remaining-literal postings for one
/// head literal. Clauses are stored in exactly one of the two views, so no
/// candidate deduplication is required.
#[derive(Clone, Copy)]
struct ActiveHeadPostingView<'a> {
    minimum: PostingView<'a>,
    remaining: PostingView<'a>,
}

impl<'a> ActiveHeadPostingView<'a> {
    fn iter(self) -> impl Iterator<Item = u32> + 'a {
        self.minimum.iter().chain(self.remaining.iter())
    }

    fn len(self) -> usize {
        self.minimum.len() + self.remaining.len()
    }

    fn is_empty(self) -> bool {
        self.minimum.is_empty() && self.remaining.is_empty()
    }
}

impl<'a> PostingView<'a> {
    fn iter(self) -> impl Iterator<Item = u32> + 'a {
        let removed = self.removed;
        self.base
            .iter()
            .copied()
            .filter(move |cid| !removed.contains(cid))
            .chain(self.delta.iter().copied())
    }

    /// Number of live ids.  `removed` is empty for every context that has never
    /// back-subsumed a base clause (the overwhelming majority), which is why the
    /// common case stays O(1).
    fn len(self) -> usize {
        if self.removed.is_empty() {
            self.base.len() + self.delta.len()
        } else {
            self.base
                .iter()
                .filter(|&cid| !self.removed.contains(cid))
                .count()
                + self.delta.len()
        }
    }

    fn is_empty(self) -> bool {
        self.len() == 0
    }
}

#[derive(Clone)]
struct Context {
    id: usize,
    core: Vec<Pred>,
    root: bool,
    /// the query concept this root context classifies (if any)
    query: Option<Iri>,
    /// Shared, immutable base layer: the fully-indexed image of the
    /// context-independent closure for this ordering domain (see
    /// `Engine::shared_base`).  Thousands of successor / query-root contexts
    /// are seeded with the *identical* closure, so the closure's worked-off
    /// list, key set, head indexes, redundancy index and propagation pools are
    /// built once and reference-counted instead of copied per context.  `None`
    /// for contexts that were not closure-seeded (the throwaway closure
    /// contexts, KM_NO_SHARE, KM_NO_BASE_LAYER), which then behave exactly as
    /// before with everything in `delta`.
    base: Option<Arc<ClauseLayer>>,
    /// Base-layer clause ids that back-subsumption removed *in this context*.
    /// The base is shared and immutable, so a context-local removal is recorded
    /// as a mask rather than an edit; every read view filters the base segment
    /// through it.  Entries are always base ids and are never un-masked: if the
    /// same clause is re-derived later it is (re-)inserted into `delta`, which
    /// places it at the end of the posting — exactly where the flat
    /// representation would have appended it after the earlier removal.
    base_removed: HashSet<u32>,
    /// Everything this context derived (or was seeded with) beyond the base.
    delta: ClauseLayer,
    todo: VecDeque<u32>,
    /// Pred clauses pushed in from successor contexts are interned in the
    /// engine-level `pred_interned` table. The same substituted clause can
    /// arrive more than once (for example from a successor's pre- and
    /// post-growth contexts under the central strategy); this set deduplicates
    /// arrivals. Exact body posting lists below retain every id needed by Pred,
    /// so a second arrival-order vector would duplicate storage without serving
    /// a reasoning read.
    neighbor_pred_seen: HashSet<u32>,
    /// Exact body-predicate posting lists over received Pred-clause ids, in arrival
    /// order.  Local Pred only needs clauses whose body contains the maximal
    /// function predicate currently being processed; indexing that membership
    /// avoids rescanning every received predecessor clause for every such
    /// predicate.
    neighbor_pred_body_index: HashMap<Pred, Vec<u32>>,
    /// successor edges: function term -> successor context id
    successors: HashMap<Term, usize>,
    /// Central strategy: per function symbol, the full (raw, un-substituted)
    /// set of succ-trigger predicates pushed so far.  The successor context for
    /// `f` is keyed by the σ-image of this set (its core); when the set grows,
    /// the edge re-targets a new context with the larger core.
    trigger_sets: HashMap<Term, Vec<Pred>>,
    /// Central strategy: the subset of `trigger_sets[f]` whose triggers were
    /// derived as unit facts (`⊤ → p`, no body, no disjunction) in this
    /// context.  ONLY these enter the successor's core: a disjunctively
    /// derived trigger is not known to hold, so asserting it in the core
    /// would make every consequence the successor pushes back conditional on
    /// the WHOLE core at once (an n-way simultaneous cut no resolution step
    /// can perform), losing the per-disjunct refutations completeness needs
    /// (the ≥n min-cardinality recognition stall on ore_ont_16461).
    /// Non-fact triggers still travel as Succ messages and become hypothesis
    /// clauses `p → p` at the target, so their consequences come back
    /// conditioned on `p` alone.
    fact_trigger_sets: HashMap<Term, Vec<Pred>>,
    /// Triggers that are the sole trigger over their function term in their
    /// head (the former core criterion) but derived conditionally (not a unit
    /// clause `→ p`). They stay hypotheses, not core facts; together with the
    /// fact core they key the central successor, so successor granularity is
    /// that of the former core.
    cond_trigger_sets: HashMap<Term, Vec<Pred>>,
    /// Source condition (body, other head literals) of the first clause that
    /// pushed each conditional trigger: triggers with equal conditions form a
    /// condition class (see `redundant_class_hypotheses`).
    cond_trigger_condition: HashMap<Pred, (Vec<Pred>, Vec<Lit>)>,
    /// Conditional triggers pushed (with the trigger maximal) by a clause whose
    /// condition differs from the recorded one. Class-hypothesis dropping never
    /// drops them: the kept partner covers a dropped trigger only for clauses
    /// of the recorded condition (`covers_partner`, lean/ContextCalculus/CBAlg/Basic.lean).
    cond_mixed: HashSet<Pred>,
    /// predecessor edges: (predecessor ctx id, function term) -> pushed predicates
    predecessors: HashMap<(usize, Term), HashSet<Pred>>,
    pushed_succ: HashSet<Pred>,
    /// per predecessor edge, the `pred_pool` indices already pushed back, to
    /// avoid resending.  Pool indices are stable (the pool is append-only), so
    /// they identify the clause without copying it; a re-added identical clause
    /// gets a fresh index and is resent, which the receiver's
    /// `neighbor_pred_seen` dedups.
    pushed_pred: HashMap<(usize, Term), HashSet<u32>>,
    /// Individuals `o` this context subscribed to at the ground context
    /// because it holds a merge clause `Γ → Δ ∨ x ≈ o` (see
    /// `subscribe_merge_individuals`).
    merge_subscriptions: HashSet<Term>,
    /// number of `pred_pool` entries already cross-checked against every edge at
    /// that edge's `edge_seen` pushed-length in a prior `propagate`.
    pred_hwm: usize,
    /// per predecessor edge, the `pushed`-set length at which all of
    /// `pred_pool[..pred_hwm]` were last checked against it.  An edge whose
    /// current pushed-set is longer is "dirty" and forces a re-check of the old
    /// pool against it (a previously-failed covered-check can only flip when the
    /// edge gains a pushed predicate).
    edge_seen: HashMap<(usize, Term), usize>,
    /// Semi-naive Succ propagation: the high-water mark of `succ_pool` entries
    /// (base ++ delta) already scanned for Succ triggers.
    succ_hwm: usize,
    /// r-Succ (KM_RSUCC): append-only pool of worked-off clauses with a maximal
    /// head predicate that is a CENTRAL reachability fact (`__trans__`/`__chain__(x)`).
    /// These are forwarded to every successor as edge-conditioned neighbour facts
    /// (the predecessor vouching "my reach holds at your neighbour"), the missing
    /// step that lets a successor fire the transitivity clause across an inverse
    /// back-edge.  Entries are arena ids.  Empty unless `sig.rsucc`.
    rsucc_pool: Vec<u32>,
    /// Semi-naive r-Succ: the distinct CENTRAL reachability predicates extracted
    /// from `rsucc_pool` so far, in first-occurrence (pool) order, with
    /// `rsucc_hwm` the count of `rsucc_pool` entries already scanned into it.
    /// `rsucc_pool` is append-only and its reach extraction never consults
    /// `clause_keys`, so accumulating incrementally reproduces exactly the
    /// ordered-unique set a full rescan would build — the same delta discipline
    /// as `succ_hwm`/`pred_hwm`, avoiding the per-`propagate` full-pool rescan.
    /// `rsucc_reach_set` mirrors `rsucc_reach` for O(1) dedup on insertion.
    rsucc_reach: Vec<Pred>,
    rsucc_reach_set: HashSet<Pred>,
    rsucc_hwm: usize,
    /// per (successor function term, target ctx, central reach pred) already
    /// forwarded, to dedup the edge × reach-fact cross-product across `propagate`
    /// rounds.  The target id is part of the key so a re-targeted (grown-core)
    /// successor is re-sent the reach facts.
    pushed_rsucc: HashSet<(Term, usize, Pred)>,
    /// Semi-naive r-Succ cross-product: per successor edge `(f, target)` the
    /// number of `rsucc_reach` entries already offered to the `pushed_rsucc`
    /// gate for that edge.  `rsucc_reach` is append-only, so `reach[..hwm]` were
    /// all offered (hence already gate-checked) in prior rounds; scanning only
    /// `reach[hwm..]` per round skips work `pushed_rsucc.insert` would reject,
    /// avoiding the per-`propagate` full `successors × reach` rescan while
    /// emitting an identical `Msg::Succ` set and order (see `rsucc_cross_step`).
    rsucc_pair_reach_hwm: HashMap<(Term, usize), usize>,
    /// Per `rsucc_reach` entry: a label `B(o)` that the ground context held
    /// as an unconditional fact when it entered the reach set. It goes over
    /// the grounded edges `f(o)` only (`rsucc_cross_step`).
    rsucc_reach_unit: Vec<bool>,
    /// Semi-naive r-Succ cross-product driver gate.  `rsucc_offered` is the
    /// `rsucc_reach.len()` at the last time the `successors × reach` cross-step
    /// ran; `rsucc_edges_grew` records that a successor edge was added or
    /// re-targeted (a new `(f, target)` pair) since that run.  The cross-step can
    /// fire a *new* triple only when reach grew (`rsucc_reach.len() >
    /// rsucc_offered`) or an edge changed (`rsucc_edges_grew`); otherwise every
    /// current edge already has `hwm == rsucc_reach.len()` (advanced by the prior
    /// run) so the sweep is provably empty.  Skipping it then avoids the
    /// O(|successors|) hwm sweep and the transient `successors` Vec allocation on
    /// the (common) `propagate` rounds where the context was re-dirtied by
    /// unrelated predecessor / Pred churn.  `successors` is insert-only (never
    /// pruned), so a set flag can only over-approximate genuine growth — never
    /// miss it — keeping the emitted `Msg::Succ` set/order (hence the fixpoint)
    /// identical to the unconditional driver.
    rsucc_offered: usize,
    rsucc_edges_grew: bool,
    /// Root edges (docs/NOMINALS-CB.md section 12): the individuals `o` that
    /// label an edge from this context to the ground context (an r-Succ push,
    /// a merge hypothesis or a merge subscription), in first-occurrence order.
    /// With r-Succ on, every central label `B(x)` in `rsucc_reach` is offered
    /// over each of them as the predecessor hypothesis `B(y)`
    /// (`Engine::offer_root_reach`), as over an ordinary successor edge.
    root_labels: Vec<Term>,
    root_label_set: HashSet<Term>,
    /// Per root label, the number of `rsucc_reach` entries already offered
    /// over it (`rsucc_reach` is append-only, so `reach[hwm..]` is the delta).
    root_reach_hwm: HashMap<Term, usize>,
    /// Merge hypotheses (docs/NOMINALS-CB.md section 10): the bridge
    /// individuals `o` of body-free merge clauses `⊤ → Δ'' ∨ x ≈ o` whose
    /// core hypotheses this context already pushed to the ground context.
    merge_hyp_inds: Vec<Term>,
    /// Individuals whose ground ontology facts have been seeded into this
    /// context (demand-driven; see `Ontology::ground_facts`).
    seeded_inds: HashSet<Term>,
    /// KM_RSUCC_DEMAND: role atoms this context holds with an individual,
    /// `(role, x -> o, o)`, and the individuals its centre equals.
    demand_roles: HashSet<(Iri, bool, Term)>,
    demand_centre: HashSet<Term>,
    /// `(B, o)` this context needs: it, or a successor, can read `B(o)`.
    demand_needs: HashSet<(Iri, Term)>,
    /// Offers of `B(o)` to this context deferred until it needs `(B, o)`.
    demand_deferred: HashMap<(Iri, Term), Vec<(usize, Term, Pred)>>,
    /// `true` if a new worked-off clause or a new predecessor edge/pushed
    /// predicate has appeared since the last `propagate`.  When `false`,
    /// `propagate` has no new Succ/Pred message to emit (the `pushed_succ` /
    /// `pushed_pred` sets already cover everything seen), so the full
    /// `worked_off` scan can be skipped.  Soundness/output are unchanged: a
    /// skipped scan would only have re-derived already-sent messages.
    dirty: bool,
}

impl Context {
    fn new(id: usize, core: Vec<Pred>, root: bool, query: Option<Iri>) -> Context {
        Context {
            id,
            core,
            root,
            query,
            base: None,
            base_removed: HashSet::default(),
            delta: ClauseLayer::default(),
            todo: VecDeque::new(),
            neighbor_pred_seen: HashSet::default(),
            neighbor_pred_body_index: HashMap::default(),
            successors: HashMap::default(),
            trigger_sets: HashMap::default(),
            fact_trigger_sets: HashMap::default(),
            cond_trigger_sets: HashMap::default(),
            cond_trigger_condition: HashMap::default(),
            cond_mixed: HashSet::default(),
            predecessors: HashMap::default(),
            pushed_succ: HashSet::default(),
            pushed_pred: HashMap::default(),
            merge_subscriptions: HashSet::default(),
            pred_hwm: 0,
            edge_seen: HashMap::default(),
            succ_hwm: 0,
            rsucc_pool: Vec::new(),
            rsucc_reach: Vec::new(),
            rsucc_reach_set: HashSet::default(),
            rsucc_hwm: 0,
            pushed_rsucc: HashSet::default(),
            rsucc_pair_reach_hwm: HashMap::default(),
            rsucc_reach_unit: Vec::new(),
            rsucc_offered: 0,
            rsucc_edges_grew: false,
            root_labels: Vec::new(),
            root_label_set: HashSet::default(),
            root_reach_hwm: HashMap::default(),
            merge_hyp_inds: Vec::new(),
            seeded_inds: HashSet::default(),
            demand_roles: HashSet::default(),
            demand_centre: HashSet::default(),
            demand_needs: HashSet::default(),
            demand_deferred: HashMap::default(),
            dirty: true,
        }
    }
}

/// Exact eligibility predicate for the append-only Pred propagation pool.
/// Seeding and ordinary saturation must use this one definition: otherwise a
/// context-independent nominal equality can disappear only when it enters via
/// the shared base, making propagation depend on a representation choice.
/// r-Succ pool membership: with r-Succ on, a worked-off clause whose maximal
/// head holds a CENTRAL concept predicate is offered to every successor as an
/// edge-conditioned neighbour hypothesis (see `Context::rsucc_pool`). Shared by
/// `saturate` and the closure-seeding paths, so a clause enters the pool by the
/// same test however it reaches the worked-off set.
/// `ground`: the clause belongs to the nominal ground context, whose labels
/// on an individual `o` are offered to the successors `f(o)` of `o` as well
/// (`rsucc_cross_step`, `CBRSuccClosure.groundedLabel`).
fn rsucc_pool_eligible(sig: &Sig, clause: &ContextClause, ground: bool) -> bool {
    sig.rsucc
        && clause.max_head_predicates().any(|(p, _)| match p {
            Pred::Concept { t, .. } => {
                (is_central(t) && !sig.rsucc_labels_only)
                    || ((ground || sig.individual_labels_every_edge) && is_individual(t))
            }
            _ => false,
        })
}

fn pred_pool_eligible(clause: &ContextClause) -> bool {
    clause.head.iter().all(|literal| {
        literal.is_function_free()
            && match literal {
                Lit::P(_) => true,
                // `x ≈ y` is a predecessor trigger (arXiv:1805.01396,
                // Definition 2: `{x ≈ y} ⊆ Pr`); it crosses as `f(x) ≈ x`.
                // Without it two successors merged into their common
                // predecessor never meet (Reflexive + InverseFunctional `r`
                // with `≥ 2 r`), see results/agents/2026-11-03/cb-s974.
                Lit::Eq { s, t } => {
                    (*s == X && *t == Y)
                        || (is_individual(*s) && (*t == X || *t == Y || is_individual(*t)))
                }
                Lit::Ineq { .. } => false,
            }
    })
}

impl ClauseLayer {
    /// Place an already-derived clause into this layer's worked-off set without
    /// firing any rules: clause-key set, active redundancy index, semi-naive
    /// Pred/Succ pools and head indexes, in exactly the order the saturation
    /// loop's own work-off tail applies them.  Returns `false` if the layer
    /// already held the id.
    ///
    /// This is the single seeding routine used both for per-context seeding
    /// (`Engine::seed_worked_off`) and for building the shared base layer
    /// (`Engine::ensure_shared_base`) — so the base layer is bit-for-bit the
    /// state the old per-context loop produced.
    fn seed(&mut self, arena: &[ContextClause], cid: u32) -> bool {
        let (pred_eligible, succ_eligible) = {
            let clause = &arena[cid as usize];
            (
                pred_pool_eligible(clause),
                clause
                    .max_head_predicates()
                    .any(|(p, _)| is_function(p.max_term())),
            )
        };
        if !self.clause_keys.insert(cid) {
            return false;
        }
        self.index_active_clause(arena, cid);
        if pred_eligible {
            self.pred_pool.push(cid);
        }
        if succ_eligible {
            self.succ_pool.push(cid);
        }
        self.worked_off.push(cid);
        self.index_clause(arena, cid);
        true
    }

    /// Add the worked-off clause with arena id `cid` to the head-predicate
    /// index, recording `cid` once per distinct iri appearing among its maximal
    /// head predicates (the per-clause predicate list is re-scanned at lookup
    /// time, so a single entry per iri reproduces the original candidate
    /// sequence without duplicates).  Appending in work-off order keeps each
    /// list in candidate order.
    fn index_clause(&mut self, arena: &[ContextClause], cid: u32) {
        let c = &arena[cid as usize];
        let mut concept_iris: Vec<Iri> = Vec::new();
        let mut role_iris: Vec<Iri> = Vec::new();
        for (p, _) in c.max_head_predicates() {
            match p {
                Pred::Concept { iri, .. } => {
                    if !concept_iris.contains(&iri) {
                        concept_iris.push(iri);
                    }
                }
                Pred::Role { iri, .. } => {
                    if !role_iris.contains(&iri) {
                        role_iris.push(iri);
                    }
                }
            }
        }
        for iri in concept_iris {
            self.head_concept_index.entry(iri).or_default().push(cid);
        }
        for iri in role_iris {
            self.head_role_index.entry(iri).or_default().push(cid);
        }
        for (p, _) in c.max_head_predicates() {
            self.max_head_pred_index.entry(p).or_default().push(cid);
            if let Pred::Role { iri, s, t } = p {
                if is_individual(s) || is_comp(s) {
                    let source = self.ground_role_source_index.entry((iri, s)).or_default();
                    if source.last() != Some(&cid) {
                        source.push(cid);
                    }
                }
                if is_individual(t) || is_comp(t) {
                    let target = self.ground_role_target_index.entry((iri, t)).or_default();
                    if target.last() != Some(&cid) {
                        target.push(cid);
                    }
                }
            }
        }
        let mut rewrite_terms: SmallVec<[Term; 2]> = SmallVec::new();
        for l in c.max_head() {
            match l {
                Lit::P(Pred::Concept { t, .. }) => {
                    if !rewrite_terms.contains(&t) {
                        rewrite_terms.push(t);
                    }
                }
                Lit::P(Pred::Role { s, t, .. }) => {
                    if !rewrite_terms.contains(&s) {
                        rewrite_terms.push(s);
                    }
                    if !rewrite_terms.contains(&t) {
                        rewrite_terms.push(t);
                    }
                }
                Lit::Eq { s, .. } | Lit::Ineq { s, .. } => {
                    if !rewrite_terms.contains(&s) {
                        rewrite_terms.push(s);
                    }
                }
            }
        }
        for term in rewrite_terms {
            self.max_head_term_index.entry(term).or_default().push(cid);
        }
        // nominal-calculus indexes (all empty without individuals)
        for p in &c.body {
            if p.is_ground() {
                let e = self.ground_body_index.entry(*p).or_default();
                if !e.contains(&cid) {
                    e.push(cid);
                }
            }
        }
        if c.body.is_empty() {
            for l in c.max_head() {
                if let Lit::Eq { s, t } = l {
                    if is_individual(s) && t == X {
                        self.bridge_index.entry(s).or_default().push(cid);
                    }
                }
            }
        }
        if c.head.iter().any(is_merge_lit) {
            self.merge_clauses.push(cid);
        }
    }

    /// Incrementally drop one `worked_off` clause from every head index.  This
    /// mirrors `index_clause` key-for-key, removing `cid` from each posting it
    /// was inserted under, so the resulting index state is identical to a full
    /// `rebuild_head_index` over `worked_off \ {cid}` (a posting is a set of
    /// clause ids; removing the id leaves the survivors in the same work-off
    /// order).  Used by back-subsumption instead of rebuilding the whole index
    /// whenever a worked-off clause is subsumed away.
    fn unindex_clause(&mut self, arena: &[ContextClause], cid: u32) {
        let c = &arena[cid as usize];
        let mut concept_iris: Vec<Iri> = Vec::new();
        let mut role_iris: Vec<Iri> = Vec::new();
        for (p, _) in c.max_head_predicates() {
            match p {
                Pred::Concept { iri, .. } => {
                    if !concept_iris.contains(&iri) {
                        concept_iris.push(iri);
                    }
                }
                Pred::Role { iri, .. } => {
                    if !role_iris.contains(&iri) {
                        role_iris.push(iri);
                    }
                }
            }
        }
        for iri in concept_iris {
            posting_remove(&mut self.head_concept_index, iri, cid);
        }
        for iri in role_iris {
            posting_remove(&mut self.head_role_index, iri, cid);
        }
        for (p, _) in c.max_head_predicates() {
            posting_remove(&mut self.max_head_pred_index, p, cid);
            if let Pred::Role { iri, s, t } = p {
                if is_individual(s) || is_comp(s) {
                    posting_remove(&mut self.ground_role_source_index, (iri, s), cid);
                }
                if is_individual(t) || is_comp(t) {
                    posting_remove(&mut self.ground_role_target_index, (iri, t), cid);
                }
            }
        }
        let mut rewrite_terms: SmallVec<[Term; 2]> = SmallVec::new();
        for l in c.max_head() {
            match l {
                Lit::P(Pred::Concept { t, .. }) => {
                    if !rewrite_terms.contains(&t) {
                        rewrite_terms.push(t);
                    }
                }
                Lit::P(Pred::Role { s, t, .. }) => {
                    if !rewrite_terms.contains(&s) {
                        rewrite_terms.push(s);
                    }
                    if !rewrite_terms.contains(&t) {
                        rewrite_terms.push(t);
                    }
                }
                Lit::Eq { s, .. } | Lit::Ineq { s, .. } => {
                    if !rewrite_terms.contains(&s) {
                        rewrite_terms.push(s);
                    }
                }
            }
        }
        for term in rewrite_terms {
            posting_remove(&mut self.max_head_term_index, term, cid);
        }
        for p in &c.body {
            if p.is_ground() {
                vec_posting_remove(&mut self.ground_body_index, *p, cid);
            }
        }
        if c.body.is_empty() {
            for l in c.max_head() {
                if let Lit::Eq { s, t } = l {
                    if is_individual(s) && t == X {
                        vec_posting_remove(&mut self.bridge_index, s, cid);
                    }
                }
            }
        }
        if c.head.iter().any(is_merge_lit) {
            self.merge_clauses.retain(|&x| x != cid);
        }
    }

    /// Rebuild every `worked_off` index from scratch.  Back-subsumption now
    /// maintains the head index incrementally via `unindex_clause`; this full
    /// rebuild is retained as the reference oracle that the incremental path is
    /// differentially tested against (`back_subsume_incremental_unindex_matches_rebuild`).
    #[cfg(test)]
    fn rebuild_head_index(&mut self, arena: &[ContextClause]) {
        self.head_concept_index.clear();
        self.head_role_index.clear();
        self.ground_role_source_index.clear();
        self.ground_role_target_index.clear();
        self.max_head_pred_index.clear();
        self.max_head_term_index.clear();
        self.ground_body_index.clear();
        self.bridge_index.clear();
        self.merge_clauses.clear();
        let worked_off = self.worked_off.clone();
        for cid in worked_off {
            self.index_clause(arena, cid);
        }
    }

    /// Add a clause to Sequoia's active redundancy index. Exact duplicates are
    /// rejected before this function is called, so each posting contains `cid`
    /// once.
    fn index_active_clause(&mut self, arena: &[ContextClause], cid: u32) {
        let clause = &arena[cid as usize];
        if let Some(index) = self.active_body_index.as_mut() {
            for (position, pred) in clause.body.iter().enumerate() {
                if !clause.body[..position].contains(pred) {
                    index.entry(*pred).or_default().push(cid);
                }
            }
        }
        if clause.head.is_empty() {
            self.active_empty_head.push(cid);
            match self.empty_head_body_index.as_mut() {
                Some((index, empty)) => match clause.body.iter().min() {
                    Some(least) => index.entry(*least).or_default().push(cid),
                    None => empty.push(cid),
                },
                None if self.active_empty_head.len() >= active_body_index_min()
                    && !ACTIVE_BODY_INDEX_OFF.with(|off| *off) =>
                {
                    let mut index: HashMap<Pred, Vec<u32>> = HashMap::default();
                    let mut empty = Vec::new();
                    for &candidate in &self.active_empty_head {
                        match arena[candidate as usize].body.iter().min() {
                            Some(least) => index.entry(*least).or_default().push(candidate),
                            None => empty.push(candidate),
                        }
                    }
                    self.empty_head_body_index = Some((index, empty));
                }
                None => {}
            }
        } else {
            self.active_min_head_lit_index
                .entry(clause.head[0])
                .or_default()
                .push(cid);
            match clause.head.len() {
                1 => self.active_unit_head_index.entry(clause.head[0]).or_default().push(cid),
                2 => self
                    .active_min2_head_index
                    .entry((clause.head[0], clause.head[1]))
                    .or_default()
                    .push(cid),
                _ => self
                    .active_min3_head_index
                    .entry((clause.head[0], clause.head[1], clause.head[2]))
                    .or_default()
                    .push(cid),
            }
            for &literal in clause.head.iter().skip(1) {
                self.active_head_lit_index
                    .entry(literal)
                    .or_default()
                    .push(cid);
            }
        }
    }

    /// Build `active_body_index` over the active clauses of this layer, once.
    fn ensure_active_body_index(&mut self, arena: &[ContextClause]) {
        if self.active_body_index.is_some() {
            return;
        }
        let mut index: HashMap<Pred, Vec<u32>> = HashMap::default();
        for &cid in &self.clause_keys {
            let clause = &arena[cid as usize];
            for (position, pred) in clause.body.iter().enumerate() {
                if !clause.body[..position].contains(pred) {
                    index.entry(*pred).or_default().push(cid);
                }
            }
        }
        self.active_body_index = Some(index);
    }

    /// Remove one clause from the active redundancy index.
    fn unindex_active_clause(&mut self, arena: &[ContextClause], cid: u32) {
        let clause = &arena[cid as usize];
        if let Some(index) = self.active_body_index.as_mut() {
            for pred in &clause.body {
                if let Some(posting) = index.get_mut(pred) {
                    posting.retain(|&candidate| candidate != cid);
                    if posting.is_empty() {
                        index.remove(pred);
                    }
                }
            }
        }
        if clause.head.is_empty() {
            self.active_empty_head.retain(|&candidate| candidate != cid);
            if let Some((index, empty)) = self.empty_head_body_index.as_mut() {
                match clause.body.iter().min() {
                    Some(least) => {
                        if let Some(posting) = index.get_mut(least) {
                            posting.retain(|&candidate| candidate != cid);
                            if posting.is_empty() {
                                index.remove(least);
                            }
                        }
                    }
                    None => empty.retain(|&candidate| candidate != cid),
                }
            }
        } else {
            posting_remove(&mut self.active_min_head_lit_index, clause.head[0], cid);
            match clause.head.len() {
                1 => posting_remove(&mut self.active_unit_head_index, clause.head[0], cid),
                2 => posting_remove(&mut self.active_min2_head_index, (clause.head[0], clause.head[1]), cid),
                _ => posting_remove(
                    &mut self.active_min3_head_index,
                    (clause.head[0], clause.head[1], clause.head[2]),
                    cid,
                ),
            }
            let mut empty = Vec::new();
            for &literal in clause.head.iter().skip(1) {
                if let Some(posting) = self.active_head_lit_index.get_mut(&literal) {
                    posting.retain(|candidate| *candidate != cid);
                    if posting.is_empty() {
                        empty.push(literal);
                    }
                }
            }
            for literal in empty {
                self.active_head_lit_index.remove(&literal);
            }
        }
    }
}

/// Read a `(base, delta)` posting pair through the context's removal mask.
/// Written as a macro because the per-index accessors differ only in the field
/// name and key type, and each must borrow `self` for the returned view.
macro_rules! posting_accessor {
    ($name:ident, $field:ident, $key:ty) => {
        fn $name(&self, key: $key) -> PostingView<'_> {
            PostingView {
                base: self
                    .base
                    .as_deref()
                    .and_then(|b| b.$field.get(&key))
                    .map_or(&[][..], |posting| &posting[..]),
                delta: self
                    .delta
                    .$field
                    .get(&key)
                    .map_or(&[][..], |posting| &posting[..]),
                removed: &self.base_removed,
            }
        }
    };
}

impl Context {
    // ---- base-plus-delta read views -------------------------------------
    //
    // Every read of the clause store goes through one of these.  They return
    // the base segment (masked by `base_removed`) followed by the delta
    // segment, which is the same id sequence the fully-materialised
    // representation held — see `PostingView`.

    posting_accessor!(head_concept, head_concept_index, Iri);
    posting_accessor!(head_role, head_role_index, Iri);
    posting_accessor!(ground_role_source, ground_role_source_index, (Iri, Term));
    posting_accessor!(ground_role_target, ground_role_target_index, (Iri, Term));
    posting_accessor!(max_head_pred, max_head_pred_index, Pred);
    posting_accessor!(max_head_term, max_head_term_index, Term);
    posting_accessor!(active_min_head_lit, active_min_head_lit_index, Lit);
    posting_accessor!(ground_body, ground_body_index, Pred);
    posting_accessor!(bridge, bridge_index, Term);

    fn active_head_lit(&self, key: Lit) -> ActiveHeadPostingView<'_> {
        ActiveHeadPostingView {
            minimum: self.active_min_head_lit(key),
            remaining: PostingView {
                base: self
                    .base
                    .as_deref()
                    .and_then(|b| b.active_head_lit_index.get(&key))
                    .map_or(&[][..], |posting| &posting[..]),
                delta: self
                    .delta
                    .active_head_lit_index
                    .get(&key)
                    .map_or(&[][..], |posting| &posting[..]),
                removed: &self.base_removed,
            },
        }
    }

    /// `true` if `cid` is a base-layer clause that has not been masked out of
    /// this context.  `base_removed` only ever holds base ids, so this is the
    /// exact "the base still contributes this clause" predicate.
    fn base_live(&self, cid: u32) -> bool {
        self.base
            .as_deref()
            .is_some_and(|b| b.clause_keys.contains(&cid))
            && !self.base_removed.contains(&cid)
    }

    /// Membership in the active clause set (`worked_off ∪ todo`) — the exact
    /// replacement for the old `clause_keys.contains`.  A clause lives in at
    /// most one layer of a context: `add_clause_inner` / `seed_worked_off`
    /// refuse an id this returns `true` for, so a base clause can only reappear
    /// in `delta` after having been masked out of the base.
    fn has_clause(&self, cid: u32) -> bool {
        self.delta.clause_keys.contains(&cid) || self.base_live(cid)
    }

    fn clause_keys_len(&self) -> usize {
        self.base.as_deref().map_or(0, |b| b.clause_keys.len()) - self.base_removed.len()
            + self.delta.clause_keys.len()
    }

    fn clause_keys_iter(&self) -> impl Iterator<Item = u32> + '_ {
        let removed = &self.base_removed;
        self.base
            .as_deref()
            .into_iter()
            .flat_map(|b| b.clause_keys.iter().copied())
            .filter(move |cid| !removed.contains(cid))
            .chain(self.delta.clause_keys.iter().copied())
    }

    fn worked_off(&self) -> PostingView<'_> {
        PostingView {
            base: self
                .base
                .as_deref()
                .map_or(&[][..], |b| b.worked_off.as_slice()),
            delta: self.delta.worked_off.as_slice(),
            removed: &self.base_removed,
        }
    }

    /// O(1) live worked-off count.  Every base clause is worked off (the base
    /// is a seeded closure), so `base_removed ⊆ base.worked_off` and the mask
    /// size is exactly the number of masked-out base entries.
    fn worked_off_len(&self) -> usize {
        debug_assert!(self.base_removed.iter().all(|cid| self
            .base
            .as_deref()
            .is_some_and(|b| b.clause_keys.contains(cid))));
        self.base.as_deref().map_or(0, |b| b.worked_off.len()) - self.base_removed.len()
            + self.delta.worked_off.len()
    }

    fn active_empty_head(&self) -> PostingView<'_> {
        PostingView {
            base: self
                .base
                .as_deref()
                .map_or(&[][..], |b| b.active_empty_head.as_slice()),
            delta: self.delta.active_empty_head.as_slice(),
            removed: &self.base_removed,
        }
    }

    fn merge_clauses(&self) -> PostingView<'_> {
        PostingView {
            base: self
                .base
                .as_deref()
                .map_or(&[][..], |b| b.merge_clauses.as_slice()),
            delta: self.delta.merge_clauses.as_slice(),
            removed: &self.base_removed,
        }
    }

    // The propagation pools are deliberately NOT masked: a clause
    // back-subsumed out of `worked_off` is still context-entailed, so its pool
    // entry stays (see `ClauseLayer::pred_pool`).  Consumers re-check
    // `has_clause` where the old code re-checked `clause_keys`.

    fn pred_pool_len(&self) -> usize {
        self.base.as_deref().map_or(0, |b| b.pred_pool.len()) + self.delta.pred_pool.len()
    }

    /// Resolve a stable pool index (base entries first, then delta).  The base
    /// is attached at context creation and never changes, and both segments are
    /// append-only, so an index handed out to `pushed_pred` / `Msg::Pred` keeps
    /// denoting the same clause for the life of the run.
    fn pred_pool_at(&self, i: usize) -> u32 {
        let nb = self.base.as_deref().map_or(0, |b| b.pred_pool.len());
        if i < nb {
            self.base
                .as_deref()
                .expect("nb > 0 implies a base")
                .pred_pool[i]
        } else {
            self.delta.pred_pool[i - nb]
        }
    }

    fn pred_pool_iter(&self) -> impl Iterator<Item = u32> + '_ {
        let base: &[u32] = self
            .base
            .as_deref()
            .map_or(&[][..], |b| b.pred_pool.as_slice());
        base.iter()
            .copied()
            .chain(self.delta.pred_pool.iter().copied())
    }

    fn succ_pool_len(&self) -> usize {
        self.base.as_deref().map_or(0, |b| b.succ_pool.len()) + self.delta.succ_pool.len()
    }

    /// The Succ pool tail from combined index `start` (the semi-naive
    /// `succ_hwm`), in the same order a flat pool would have yielded.
    fn succ_pool_from(&self, start: usize) -> impl Iterator<Item = u32> + '_ {
        let nb = self.base.as_deref().map_or(0, |b| b.succ_pool.len());
        let base: &[u32] = self
            .base
            .as_deref()
            .map_or(&[][..], |b| &b.succ_pool[start.min(nb)..]);
        let ds = start.saturating_sub(nb).min(self.delta.succ_pool.len());
        base.iter()
            .copied()
            .chain(self.delta.succ_pool[ds..].iter().copied())
    }

    /// Distinct live keys of the combined `ground_body_index` / `bridge_index`.
    /// Base keys come first; a key present in both layers is emitted once, with
    /// the combined view.  The flat representation iterated a single `HashMap`,
    /// whose order is already unspecified (`RandomState`), so only the key
    /// *set* was ever observable here — and that is preserved exactly.
    fn ground_body_keys(&self) -> Vec<Pred> {
        let mut keys: Vec<Pred> = Vec::new();
        if let Some(b) = self.base.as_deref() {
            for k in b.ground_body_index.keys() {
                if !self.ground_body(*k).is_empty() {
                    keys.push(*k);
                }
            }
        }
        for k in self.delta.ground_body_index.keys() {
            if self
                .base
                .as_deref()
                .is_some_and(|b| b.ground_body_index.contains_key(k))
            {
                continue; // already emitted by the base pass
            }
            keys.push(*k);
        }
        keys
    }

    fn bridge_keys(&self) -> Vec<Term> {
        let mut keys: Vec<Term> = Vec::new();
        if let Some(b) = self.base.as_deref() {
            for k in b.bridge_index.keys() {
                if !self.bridge(*k).is_empty() {
                    keys.push(*k);
                }
            }
        }
        for k in self.delta.bridge_index.keys() {
            if self
                .base
                .as_deref()
                .is_some_and(|b| b.bridge_index.contains_key(k))
            {
                continue;
            }
            keys.push(*k);
        }
        keys
    }

    /// Fast path guard for the Join rule.  Ignores the removal mask (a base
    /// whose every Join posting is masked still reports non-empty), which can
    /// only *disable* the skip: the Join loops then run and find no candidate,
    /// so the derived set is unchanged.
    fn join_indexes_empty(&self) -> bool {
        self.delta.ground_body_index.is_empty()
            && self.delta.bridge_index.is_empty()
            && self.base.as_deref().map_or(true, |b| {
                b.ground_body_index.is_empty() && b.bridge_index.is_empty()
            })
    }

    /// Drop one clause from this context's *active* set only (the work-off-time
    /// forward-subsumption path: the clause is still in `todo`, so it carries
    /// no head-index posting).  A `todo` clause is always a delta clause —
    /// `add_clause_inner` refuses to enqueue an id `has_clause` already
    /// accepts, and every base clause is worked off — so no mask entry is ever
    /// needed here.
    fn deactivate_pending(&mut self, arena: &[ContextClause], cid: u32) {
        debug_assert!(!self.base_live(cid), "a base clause is never pending");
        self.delta.unindex_active_clause(arena, cid);
        self.delta.clause_keys.remove(&cid);
    }

    /// Forward redundancy over the complete active set (`worked_off ∪ todo`).
    /// This has the same active semantics as Sequoia's context-clause
    /// redundancy index, including queued-clause subsumption.
    /// Forward subsumption.  `sigs` is the dense `ClauseSig` array parallel to
    /// `arena` (see `ClauseSig`): every candidate is screened against it before
    /// the clause itself is touched, which keeps a long posting-list scan inside
    /// one flat array instead of chasing each `ContextClause`'s two heap
    /// vectors.  The screen only rejects candidates that provably cannot
    /// subsume, so the answer is identical to scanning with `strengthens`
    /// alone.
    fn fwd_subsumed(
        &self,
        arena: &[ContextClause],
        sigs: &[ClauseSig],
        clause: &ContextClause,
        exclude: Option<u32>,
    ) -> bool {
        debug_assert_eq!(sigs.len(), arena.len(), "ClauseSig mirror out of sync");
        let want = ClauseSig::of(clause);
        let check = |ci: u32| {
            Some(ci) != exclude
                && sigs[ci as usize].may_strengthen(&want)
                && arena[ci as usize].strengthens(clause)
        };
        if let Some((index, empty)) = self.delta.empty_head_body_index.as_ref() {
            // Base segment as before; delta candidates through the index.
            let base = self.base.as_deref().map_or(&[][..], |b| b.active_empty_head.as_slice());
            if base.iter().copied().filter(|ci| !self.base_removed.contains(ci)).any(check) {
                return true;
            }
            if empty.iter().copied().any(check) {
                return true;
            }
            for (position, pred) in clause.body.iter().enumerate() {
                if clause.body[..position].contains(pred) {
                    continue;
                }
                if let Some(posting) = index.get(pred) {
                    if posting.iter().copied().any(check) {
                        return true;
                    }
                }
            }
        } else {
            for ci in self.active_empty_head().iter() {
                if check(ci) {
                    return true;
                }
            }
        }
        let head = &clause.head;
        if head.len() > FWD_PAIR_HEAD_MAX {
            for literal in head {
                if self.active_min_head_lit(*literal).iter().any(check) {
                    return true;
                }
            }
            return false;
        }
        // Base segment through the least-literal postings, as before; delta
        // candidates through the unit, least-pair and least-triple postings.
        // Every delta clause whose head is a subset of `head` is visited (its
        // key literals are among `head`, in the same sorted order), so the
        // answer is the one the least-literal scan gives.
        if let Some(b) = self.base.as_deref() {
            for literal in head {
                if let Some(posting) = b.active_min_head_lit_index.get(literal) {
                    if posting.iter().copied().filter(|ci| !self.base_removed.contains(ci)).any(check) {
                        return true;
                    }
                }
            }
        }
        for (i, first) in head.iter().enumerate() {
            if let Some(posting) = self.delta.active_unit_head_index.get(first) {
                if posting.iter().copied().any(check) {
                    return true;
                }
            }
            for (j, second) in head.iter().enumerate().skip(i + 1) {
                if let Some(posting) = self.delta.active_min2_head_index.get(&(*first, *second)) {
                    if posting.iter().copied().any(check) {
                        return true;
                    }
                }
                for third in &head[j + 1..] {
                    if let Some(posting) =
                        self.delta.active_min3_head_index.get(&(*first, *second, *third))
                    {
                        if posting.iter().copied().any(check) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    /// Backward subsumption: remove every existing clause that `clause`
    /// strengthens, from both `worked_off` and `todo`, dropping their keys. The
    /// rarest active head posting generates candidates; exact inclusion
    /// verification preserves the same removal set as Sequoia's superset walk.
    fn back_subsume(
        &mut self,
        arena: &[ContextClause],
        sigs: &[ClauseSig],
        clause: &ContextClause,
    ) {
        debug_assert_eq!(sigs.len(), arena.len(), "ClauseSig mirror out of sync");
        let nb = clause.body.len();
        let nh = clause.head.len();
        let have = ClauseSig::of(clause);
        let same = |candidate: &ContextClause| {
            candidate.body == clause.body && candidate.head == clause.head
        };
        let candidates: Vec<u32> = if clause.head.is_empty() && !clause.body.is_empty()
            && self.delta.clause_keys.len() >= active_body_index_min()
            && !ACTIVE_BODY_INDEX_OFF.with(|off| *off)
        {
            // A candidate must contain every body predicate of `clause`, so
            // the delta clauses that can be strengthened are among those of
            // the rarest body-predicate posting; the base segment is read as
            // before. The removed set is the same as with the full scan.
            self.delta.ensure_active_body_index(arena);
            let index = self.delta.active_body_index.as_ref().expect("built above");
            let rarest = clause.body.iter()
                .map(|pred| index.get(pred).map_or(&[][..], Vec::as_slice))
                .min_by_key(|posting| posting.len())
                .unwrap_or(&[]);
            let removed = &self.base_removed;
            self.base
                .as_deref()
                .into_iter()
                .flat_map(|b| b.clause_keys.iter().copied())
                .filter(move |cid| !removed.contains(cid))
                .chain(rarest.iter().copied())
                .collect()
        } else if clause.head.is_empty() {
            self.clause_keys_iter().collect()
        } else {
            // Rarest-posting selection over the base-plus-delta views.  The flat
            // representation returned early on an *absent* key; a view is
            // absent-or-empty in exactly the same situations, and an empty view
            // is minimal, so it becomes `rarest` and yields no candidate — the
            // same "no removal" outcome, reached one iteration later.
            let mut rarest: Option<ActiveHeadPostingView<'_>> = None;
            for literal in &clause.head {
                let posting = self.active_head_lit(*literal);
                if posting.is_empty() {
                    return;
                }
                if rarest.map_or(true, |old| posting.len() < old.len()) {
                    rarest = Some(posting);
                }
            }
            rarest
                .map(|posting| posting.iter().collect())
                .unwrap_or_default()
        };
        let removed: HashSet<u32> = candidates
            .into_iter()
            .filter(|&ci| {
                // Dense screen first (see `ClauseSig`): the length and Bloom
                // conditions are necessary for `clause.strengthens(candidate)`,
                // so anything they reject would have failed the exact check.
                if !have.may_strengthen(&sigs[ci as usize]) {
                    return false;
                }
                let candidate = &arena[ci as usize];
                debug_assert!(candidate.body.len() >= nb && candidate.head.len() >= nh);
                clause.strengthens(candidate) && !same(candidate)
            })
            .collect();
        if removed.is_empty() {
            return;
        }

        // Only worked-off clauses carry head-index postings (todo clauses are
        // indexed only in the active redundancy index, cleared below); collect
        // the removed worked-off ids so we can drop them from the head index
        // incrementally rather than rebuilding it from scratch.
        //
        // Base-layer removals are recorded in `base_removed` instead: the base
        // is shared and immutable, and masking the id filters it out of the
        // base segment of `worked_off`, of every head posting and of every
        // active posting in one step — the same three effects the flat path
        // achieves with `worked_off.retain` + `unindex_clause` +
        // `unindex_active_clause`, because those touch exactly the postings
        // `index_clause`/`index_active_clause` inserted the id into.
        let removed_worked: Vec<u32> = self
            .delta
            .worked_off
            .iter()
            .copied()
            .filter(|ci| removed.contains(ci))
            .collect();
        let mut any_base_worked = false;
        for &ci in &removed {
            if self.base_live(ci) {
                self.base_removed.insert(ci);
                any_base_worked = true;
            } else {
                self.delta.unindex_active_clause(arena, ci);
                self.delta.clause_keys.remove(&ci);
            }
        }
        self.delta.worked_off.retain(|ci| !removed.contains(ci));
        self.todo.retain(|ci| !removed.contains(ci));
        if !removed_worked.is_empty() || any_base_worked {
            // Diagnostic: this call would previously have rebuilt the whole head
            // index, re-indexing every surviving worked-off clause.
            BACKSUB_UNINDEX_EVENTS.with(|c| c.set(c.get() + 1));
            BACKSUB_REINDEX_AVOIDED.with(|c| c.set(c.get() + self.worked_off_len() as u64));
        }
        for ci in removed_worked {
            self.delta.unindex_clause(arena, ci);
        }
    }
}

/// A pred clause (substitution already applied): body and head over x / f(x),
/// plus — in nominal mode — ground atoms over individuals and the propagated
/// equality form `f(x) ≈ o` (image of a successor's `x ≈ o`, the Pr extension
/// of the ALCHOIQ calculus). Heads are full literals so those equalities
/// survive the crossing; without individuals only `Lit::P` heads ever enter
/// the pred pool, so this is representation-only for the SRIQ fragment.
///
/// `resolve` (sorted, a subset of `body`) lists the premises `A_iσ` that the
/// Pred rule must resolve against a predecessor clause with `A_iσ` maximal:
/// on an edge labelled by a composite `f(o)` (the ground context's own
/// successor edges) the substitution `{y↦o, x↦f(o)}` makes every image of an
/// atom over `x` ground, and only the atoms that were already ground in the
/// sender are the verbatim-copied `C_i` of arXiv:1805.01396 Table 2
/// (docs/PER-CONTEXT-ORDERING.md section 15). Empty on every other edge.
#[derive(Clone, PartialEq, Eq, Hash)]
struct PredClause {
    body: Vec<Pred>,
    head: Vec<Lit>,
    resolve: Vec<Pred>,
}

impl PredClause {
    /// Whether the body atom `bp`, without a provider in the receiver, is a
    /// ground label `C_i` that the Pred rule copies verbatim into the
    /// conclusion (as opposed to a premise `A_iσ` that has to wait for one).
    fn copies_verbatim(&self, bp: Pred) -> bool {
        bp.is_ground() && self.resolve.binary_search(&bp).is_err()
    }
}

/// `KM_PRED_COPY_ALL`: diagnostic switch restoring the pre-v1.5.5 Pred into
/// the ground context, which copied every ground image `A_iσ` without a
/// provider into the conclusion's body as a label (section 15).
///
/// The certified CB surface (`KM_CB_LEAN_REQUIRED`) keeps the previous rule:
/// its Pred enumeration (`lean/ContextCalculus/CBPredEnumeration.lean`,
/// `providerPlan`) decides groundness on the transported payload, and
/// `providerPlanResolving_sub` there shows that the restored rule's plans are
/// among its plans.
fn pred_copy_all() -> bool {
    static FLAG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *FLAG.get_or_init(|| {
        std::env::var_os("KM_PRED_COPY_ALL").is_some()
            || std::env::var_os("KM_CB_LEAN_REQUIRED").is_some()
    })
}

#[derive(Clone, Copy)]
struct PredOrigin {
    sender_context_index: usize,
    sender_clause_id: u32,
    edge_label: Term,
}

/// Sequoia `Rules.Pred` inserts each Cartesian-product conclusion through
/// `resultsBuffer.removeRedundant` before returning it to the context.  Keep
/// that exact strengthening antichain, but use the same exact-key trie as
/// Sequoia's active redundancy index instead of comparing every new result
/// with every buffered result.  The original `UnprocessedDeque` implementation
/// is linear; on nominal roots one Pred call can buffer thousands of mutually
/// related conclusions and make the pairwise scan quadratic.
///
/// This changes only the batch representation.  A buffered strengthening (or
/// equal clause) rejects the new result; otherwise the new strengthening
/// removes every weaker buffered result.  Therefore `into_vec` contains exactly
/// the same antichain and the context fixpoint is unchanged.
/// Removed slots are reused. A live insertion-order list preserves the former
/// arrival order independently of slot ids, bounding storage by the largest
/// live antichain rather than all previously accepted intermediate results.
#[derive(Default)]
struct PredResultBuffer {
    clauses: Vec<Option<ContextClause>>,
    redundancy_trie: RedundancyTrie,
    free: Vec<u32>,
    links: Option<Vec<(Option<u32>, Option<u32>)>>,
    first: Option<u32>,
    last: Option<u32>,
}

impl PredResultBuffer {
    fn push_nonredundant(&mut self, clause: ContextClause) {
        // One trie key per clause for all three trie operations.
        let key = RedundancyTrie::key(&clause);
        if self.redundancy_trie.contains_subset_key(&key, None) {
            return;
        }
        let removed = self.redundancy_trie.remove_supersets_key(&key);
        // Most result batches never remove a clause. Retain their original
        // flat representation without allocating ordering metadata.
        if removed.is_empty() && self.links.is_none() {
            let id = u32::try_from(self.clauses.len()).expect("Pred result buffer exhausted u32 ids");
            self.redundancy_trie.insert_key(&key, id);
            self.clauses.push(Some(clause));
            return;
        }
        if self.links.is_none() {
            let length = self.clauses.len();
            self.links = Some((0..length).map(|index| (
                index.checked_sub(1).map(|previous| previous as u32),
                (index + 1 < length).then_some((index + 1) as u32),
            )).collect());
            self.first = (length > 0).then_some(0);
            self.last = length.checked_sub(1).map(|last| last as u32);
        }
        let links = self.links.as_mut().unwrap();
        for removed in removed {
            let (previous, next) = links[removed as usize];
            if let Some(previous) = previous {
                links[previous as usize].1 = next;
            } else {
                self.first = next;
            }
            if let Some(next) = next {
                links[next as usize].0 = previous;
            } else {
                self.last = previous;
            }
            self.clauses[removed as usize] = None;
            self.free.push(removed);
        }
        let id = if let Some(id) = self.free.pop() { id } else {
            let id = u32::try_from(self.clauses.len()).expect("Pred result buffer exhausted u32 ids");
            self.clauses.push(None);
            links.push((None, None));
            id
        };
        self.redundancy_trie.insert_key(&key, id);
        self.clauses[id as usize] = Some(clause);
        links[id as usize] = (self.last, None);
        if let Some(last) = self.last {
            links[last as usize].1 = Some(id);
        } else {
            self.first = Some(id);
        }
        self.last = Some(id);
    }

    fn into_vec(mut self) -> Vec<ContextClause> {
        let Some(links) = self.links else {
            return self.clauses.into_iter().flatten().collect();
        };
        let mut result = Vec::with_capacity(self.clauses.len() - self.free.len());
        let mut current = self.first;
        while let Some(id) = current {
            current = links[id as usize].1;
            result.push(self.clauses[id as usize].take().expect("live Pred result slot"));
        }
        result
    }
}

fn push_nonredundant_pred_result(out: &mut PredResultBuffer, clause: ContextClause) {
    out.push_nonredundant(clause);
}

/// Union two strictly sorted, duplicate-free slices while optionally omitting
/// one value from the right premise (the resolved Pred head literal). Values
/// from the left premise are never omitted, matching the rule's existing
/// provider-only resolution step.
fn merge_sorted_unique<T: Copy + Ord>(left: &[T], right: &[T], omit_right: Option<T>) -> Vec<T> {
    let mut out = Vec::with_capacity(left.len() + right.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < left.len() || j < right.len() {
        if j < right.len() && omit_right.is_some_and(|omit| right[j] == omit) {
            j += 1;
            continue;
        }
        if i == left.len() {
            out.push(right[j]);
            j += 1;
        } else if j == right.len() || left[i] < right[j] {
            out.push(left[i]);
            i += 1;
        } else if right[j] < left[i] {
            out.push(right[j]);
            j += 1;
        } else {
            out.push(left[i]);
            i += 1;
            j += 1;
        }
    }
    out
}

/// Below this many selections, local Pred enumerates its premise product
/// directly instead of staging a per-premise antichain.  The staged join wins
/// only when the product is much larger than the antichain it collapses to;
/// for the one- and two-candidate premises that dominate ordinary ontologies
/// the buffer-per-premise overhead would be pure loss.
const SMALL_PRED_PRODUCT: u64 = 64;

/// Content hash for interning (collisions are resolved by exact comparison,
/// never trusted on their own).
fn content_hash<T: std::hash::Hash>(t: &T) -> u64 {
    let mut h = FxHasher::default();
    t.hash(&mut h);
    h.finish()
}

// ------------------------------- messages ----------------------------------

type MsgContext = u32;

#[inline]
fn pack_msg_context(id: usize) -> MsgContext {
    MsgContext::try_from(id).expect("context id exceeds compact message range")
}

#[derive(Clone)]
enum Msg {
    Succ {
        from: MsgContext,
        f: Term,
        p: Pred, // already forward-substituted (over successor's x/y)
        target: MsgContext,
    },
    /// A pushed-back clause, by reference into the sender's append-only
    /// `pred_pool` (both the pool entry and the sender's core are immutable
    /// once created, so resolving them at apply time reads exactly what a
    /// send-time snapshot would have carried).
    Pred {
        to: MsgContext,
        from: MsgContext,
        edge_label: Term,
        pool_idx: u32,
    },
}

// -------------------------------- engine -----------------------------------

/// Why a monotone ontology insertion cannot safely reuse the retained context
/// graph.  The caller must run the ordinary fresh exact engine instead; these
/// are proof boundaries, not best-effort fallbacks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RetainedInsertBoundary {
    /// A newly used body predicate would change the trigger-sensitive literal
    /// ordering of clauses already stored in the context arenas.
    ExistingTriggerOrdering,
    /// Fresh construction quotients unconditional named-individual equalities
    /// before saturation.  The retained graph has already been built over the
    /// unquotiented term ids and cannot be rewritten in place.
    AssertedGroundEquality,
    /// Fresh engines demand-seed named-individual facts when a context first
    /// mentions that individual. Contexts completed before the fact existed do
    /// not retain the complete historical mention set needed to reproduce that
    /// schedule exactly.
    GroundFactInsertion,
    /// Fresh construction promotes `C -> bottom` into static signature data
    /// before maximal-head masks and context clauses are built.
    DirectNothingPromotion,
    /// Nom introduced fresh individual ids in the range a later input
    /// individual would occupy.
    AdditionalNominalCollision,
    /// The insertion adds the first clause with a backward role, which turns
    /// on r-Succ in a fresh engine (`clause_enables_rsucc`). r-Succ also
    /// changes which concept atoms are Succ triggers (`is_succ_trigger`), so
    /// the retained arenas' maximal-head masks and the contexts' r-Succ pools
    /// would both be stale. Without r-Succ a successor never sees its parent's
    /// labels, e.g. `D(y)` for `inv(x,y) & D(y) -> Q(x)`.
    RSuccActivation,
}

/// A clause with a role atom pointing into the central variable from another
/// term (`R(y,x)`, `R(f(x),x)`, ...) can consume a parent label in a successor
/// context, so `Engine::prepare` turns r-Succ on for its ontology.
/// The broad shape S in which a label `B(o)` of an individual can depend on
/// a non-ground element and be read by another element: the ontology names
/// an individual, and some concept read on a variable that a role atom
/// touches (`read`, the wide `grounded_label_concepts`) is derivable
/// non-locally: as the head of a clause on a non-central term (an existential
/// filler `B(f(x))`, which a nominal merge can turn into `B(o)`, or a
/// universal `B(y)`), as the head of a clause whose body has a role atom, or
/// from such a concept through any clause. Outside S every label of an
/// individual follows from ground facts and unary clauses alone, so the
/// ground context derives it unconditionally and its grounded and Pred
/// offers reach every reader.
fn individual_label_shape(clauses: &[OntologyClause], read: &[bool]) -> bool {
    if !clauses.iter().any(clause_mentions_individual) {
        return false;
    }
    let mut dep = vec![false; read.len()];
    let mark = |dep: &mut Vec<bool>, iri: Iri| -> bool {
        match dep.get_mut(iri as usize) {
            Some(slot) if !*slot => {
                *slot = true;
                true
            }
            _ => false,
        }
    };
    for clause in clauses {
        let role_body = clause.body.iter().any(|p| matches!(p, Pred::Role { .. }));
        for lit in &clause.head {
            if let Lit::P(Pred::Concept { iri, t }) = *lit {
                if !is_central(t) && !is_individual(t) || role_body {
                    mark(&mut dep, iri);
                }
            }
        }
    }
    loop {
        let mut grew = false;
        for clause in clauses {
            let from_dep = clause
                .body
                .iter()
                .any(|p| matches!(*p, Pred::Concept { iri, .. } if dep.get(iri as usize).copied().unwrap_or(false)));
            if !from_dep {
                continue;
            }
            for lit in &clause.head {
                if let Lit::P(Pred::Concept { iri, .. }) = *lit {
                    grew |= mark(&mut dep, iri);
                }
            }
        }
        if !grew {
            break;
        }
    }
    dep.iter().zip(read).any(|(&d, &r)| d && r)
}

/// KM_RSUCC_KEEP_GROUND_UNITS=1 offers ground-unit labels over every edge
/// (A/B only), read once.
fn keep_ground_units() -> bool {
    static V: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var_os("KM_RSUCC_KEEP_GROUND_UNITS").is_some())
}

/// KM_ROOT_REACH_INDIVIDUALS=1 also sends labels of individuals over root
/// edges, as v1.7.0's first candidate did (A/B only; docs/NOMINALS-CB.md 13.3).
fn root_reach_individuals() -> bool {
    static V: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var_os("KM_ROOT_REACH_INDIVIDUALS").is_some())
}

/// Wildcard concept of a KM_RSUCC_DEMAND need: every label of the individual.
const DEMAND_ALL: Iri = Iri::MAX;

/// Demand-driven offers of labels of individuals (docs/NOMINALS-CB.md 14):
/// on by default, `KM_RSUCC_DEMAND=0` sends every offer at once.
fn rsucc_demand() -> bool {
    static V: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *V.get_or_init(|| std::env::var_os("KM_RSUCC_DEMAND").is_none_or(|v| v != "0"))
}

/// Whether a source clause names an individual (a nominal or an ABox fact).
fn clause_mentions_individual(clause: &OntologyClause) -> bool {
    let pred = |p: &Pred| match *p {
        Pred::Concept { t, .. } => is_individual(t),
        Pred::Role { s, t, .. } => is_individual(s) || is_individual(t),
    };
    clause.body.iter().any(pred)
        || clause.head.iter().any(|literal| match literal {
            Lit::P(p) => pred(p),
            Lit::Eq { s, t } | Lit::Ineq { s, t } => is_individual(*s) || is_individual(*t),
        })
}

fn clause_enables_rsucc(clause: &OntologyClause) -> bool {
    let backward_role = |p: &Pred| matches!(p, Pred::Role { s, t, .. } if *t == X && *s != X);
    clause.body.iter().any(backward_role)
        || clause.head.iter().any(|literal| match literal {
            Lit::P(p) => backward_role(p),
            _ => false,
        })
}

/// Work retained across one exact insertion, used for truthful incremental
/// receipts and microbenchmarks.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct RetainedInsertStats {
    pub contexts_before: usize,
    pub context_clauses_before: usize,
    pub edges_before: usize,
    pub contexts_after: usize,
    pub context_clauses_after: usize,
    pub edges_after: usize,
}

/// The finalized, immutable ontology state of one classification: the clause
/// arena with its Hyper candidate indexes, the trigger-analysed signature, and
/// the nominal-enumeration certificates.  Building it reads the clause set and
/// mutates the signature (trigger bits, `nothing` promotion); once built,
/// nothing in saturation writes to it, so every parallel worker engine can
/// share one copy behind an `Arc` instead of holding a private clone (on a
/// million-clause ABox each clone is hundreds of MB, and the query-parallel
/// path builds one engine per worker thread).
///
/// Retained insertion is the one writer, and it goes through `Arc::make_mut`:
/// an engine that still shares its ontology copies first, so a shared prepared
/// ontology is never mutated under another worker.
#[derive(Clone)]
pub struct PreparedOntology {
    sig: Arc<Sig>,
    ont: Arc<Ontology>,
    nominal_enumerations: Arc<HashMap<Iri, Vec<Term>>>,
    /// Nom rule width `K` over the whole ontology (see `Engine::nom_k`).
    nom_k: usize,
    /// first fresh additional-nominal id (above every input individual)
    nom_first: i32,
    dropped_unsupported: usize,
    /// Cooperative stop signal of an abandoned in-process run (see
    /// `set_thread_cancel_flag`); `None` for every ordinary run.
    cancel: Option<Arc<std::sync::atomic::AtomicBool>>,
}

impl PreparedOntology {
    /// The named query concepts of this ontology: every queryable
    /// (non-internal, or inert-role ABox probe) non-`Nothing` concept name.
    /// Reads only the finalized signature, so the query list no longer costs
    /// a throw-away engine construction.
    pub fn named_queries(&self) -> Vec<Iri> {
        (0..self.sig.concept_names.len() as Iri)
            .filter(|&i| self.sig.is_query_concept(i) && !self.sig.is_nothing_concept(i))
            .collect()
    }

    /// Materialise a root even for a named concept already known to be bottom,
    /// so certified publication can use a retained contradiction witness for
    /// every unsatisfiable output row.
    pub(crate) fn certification_queries(&self) -> Vec<Iri> {
        (0..self.sig.concept_names.len() as Iri)
            .filter(|&i| self.sig.is_query_concept(i) && self.sig.bottom != Some(i))
            .collect()
    }
}

#[derive(Clone)]
pub struct Engine {
    /// Cooperative stop signal shared from `PreparedOntology::cancel`.
    cancel: Option<Arc<std::sync::atomic::AtomicBool>>,
    pub sig: Arc<Sig>,
    ont: Arc<Ontology>,
    contexts: Vec<Context>,
    /// Root/split context dedup: content hash of the core -> candidate context
    /// ids (collisions resolved by exact `contexts[id].core` comparison, never
    /// trusted on their own). Keyed by hash rather than owning a `Vec<Pred>`
    /// key so each core is stored once (in `Context.core`) instead of a second
    /// full copy here -- the same content-interning discipline as `cc_intern_idx`
    /// and `pred_intern_idx`. Dedup semantics and returned ids are unchanged.
    core_index: HashMap<u64, Vec<usize>>,
    msgs: VecDeque<Msg>,
    /// The ground (nominal root) context `v_r`: the one context where Hyper
    /// may ground the central variable. Created lazily on the first r-Succ
    /// push or ground fact; None for ontologies without individuals.
    ground_ctx: Option<usize>,
    /// Named classes certified by `detect_nominal_enumerations` as exactly a
    /// finite union of input individuals. Konclude's nominal saturation reuses
    /// the completed ABox label when such a nominal is integrated; KM uses the
    /// exact multi-nominal analogue and intersects the completed ground labels
    /// instead of replaying the whole ABox through a query root.
    nominal_enumerations: Arc<HashMap<Iri, Vec<Term>>>,
    /// Complete named atomic subsumers for enumeration-certified queries already
    /// answered from the ground closure. Kept outside `contexts` so the
    /// expensive nominal query root is never created.
    nominal_shortcuts: HashMap<Iri, BTreeSet<Iri>>,
    /// Pay-as-you-go expansion: one successor context per function symbol `f`,
    /// instead of a single shared empty-core context for every anonymous
    /// successor (the trivial strategy).  Successors generated by distinct
    /// existential skolems no longer pile into one context, which is what blows
    /// up under disjunction.  Sound and complete: the trivial strategy only
    /// tolerated mixing successors because conditional clause bodies prevent a
    /// consequence about one successor from being pushed back along another's
    /// edge; partitioning by `f` pushes exactly the same per-edge consequences.
    successor_ctxs: HashMap<Term, usize>,
    /// Central expansion strategy (default; KM_NO_CENTRAL restores the per-`f`
    /// empty-core pay-as-you-go strategy): successor contexts are keyed by their core
    /// = the σ-image of the predecessor's pushed trigger set for `f`.  Trigger
    /// atoms become *core* atoms (`-> p` by the Core rule) instead of
    /// conditional hypotheses (`p -> p`), so consequences that the empty-core
    /// strategy derives as clauses with ever-growing hypothesis conjunctions in
    /// the body (`Q1(x) ∧ ... ∧ Qk(x) -> D(x)`, the measured blow-up on
    /// disjunctive ontologies) collapse to unit clauses.  Predecessors with
    /// identical trigger sets share one successor context.  Strategy choice is
    /// within the calculus's soundness/completeness freedom (same rules, same
    /// ordering; only WHICH context a Succ message targets changes — cf. the
    /// trivial and pay-as-you-go strategies above); the Pred rule's
    /// `neighbour_core` back-substitution already conditions returned clauses
    /// on the successor's core, which is exactly the pushed trigger set.
    /// Kept separate from `core_index`: root contexts use the root ordering,
    /// so a successor core that happens to equal a root core must NOT be
    /// deduplicated into the root context.
    /// Hash-interned like `core_index` (hash of the core -> candidate ids,
    /// exact-compared) so the successor core lives only in `Context.core`.
    central_index: HashMap<u64, Vec<usize>>,
    /// Conditional-trigger part of a central successor's key (see
    /// `central_successor_for_key`); absent = empty.
    central_key_extra: HashMap<usize, Vec<Pred>>,
    /// Number of hypotheses `redundant_class_hypotheses` withheld (statistic).
    class_dropped_hypotheses: std::cell::Cell<u64>,
    /// cached strategy flag: central (default) vs per-`f` pay-as-you-go (KM_NO_CENTRAL)
    central: bool,
    /// Portfolio candidate flags (default OFF/inert), cached from env at `new`:
    /// `core_cap` (KM_CORE_CAP=K) caps the successor core size — excess fact
    /// triggers ride back as `p→p` hypotheses (completeness-safe), bounding the
    /// core-growth cascade; `seed_from_subset` (KM_SEED_FROM_SUBSET) seeds a
    /// grown-core successor from its predecessor-in-the-chain instead of
    /// re-deriving the shared closure + chain; `todo_units_first`
    /// (KM_TODO_UNITS_FIRST) works off empty-body (fact) clauses first so
    /// subsumption prunes earlier (confluent); `early_unsat` (KM_EARLY_UNSAT)
    /// clears a context's todo once it derives ⊥ (the empty clause subsumes all,
    /// so the rest is redundant — sound).
    core_cap: usize,
    minimal_core: bool,
    seed_from_subset: bool,
    todo_units_first: bool,
    early_unsat: bool,
    /// Hot-path env flags cached at `new` — reading them per call (saturate is
    /// invoked ~10^6 times on a mid ontology) turned `std::env::var` lookups
    /// into a measurable slice of wall time. `prof`/`trace_sat` gate the
    /// per-iteration profiling prints; `trigskip` is the redundant-trigger-skip
    /// default (KM_NO_TRIGSKIP to disable). Env cannot change during a run, so
    /// caching is behaviour-identical.
    prof: bool,
    trace_sat: bool,
    /// Opt-in retained-storage diagnostic. Counts are logical entries, not an
    /// allocator byte estimate; ordinary classification never scans them.
    storage_probe: Option<std::time::Instant>,
    trigskip: bool,
    /// KM_PROF_TIME: accumulate per-rule wall time in the saturation loop
    /// (SUBSUME/HYPER/ADDCLAUSE/PREDLOCAL/EQRULE thread-locals), printed under
    /// KM_STATS. Off by default (zero cost bar a cached-bool branch).
    prof_time: bool,
    /// Context-independent closure: the worked-off clauses of an empty-core,
    /// non-root context saturated from the ontology facts + TBox alone (no Succ
    /// hypotheses, no incoming edges).  These consequences are entailed by the
    /// ontology and hold of *every* element, so they are valid in every
    /// successor context (all empty-core, non-root, same literal ordering).
    /// Computed once and seeded into each new successor context instead of
    /// re-deriving them per context — the measured cross-context duplication on
    /// disjunction/role-chain ontologies is 8-15x, almost all of it this shared
    /// TBox reasoning.  Sound + completeness-preserving (the seeded clauses are
    /// exactly those the context would re-derive), so the saturation fixpoint
    /// and output are unchanged; no Lean re-certification (a redundancy/sharing
    /// optimisation, not a calculus-rule change).
    /// (Arena ids in the non-root domain; seeding a context shares the arena
    /// entries instead of cloning the clauses.)
    shared_closure: Option<Vec<u32>>,
    /// Fully-indexed, immutable image of the shared closure per ordering domain
    /// (`[non-root, root]`), built once by replaying `ClauseLayer::seed` over
    /// the corresponding closure id list.  Every closure-seeded context holds an
    /// `Arc` of the layer for its domain as its base (see `Context.base`)
    /// instead of copying the closure's worked-off list, key set, six head
    /// indexes, redundancy index, Join indexes and Pred/Succ pools into its own
    /// maps.  On ORE 1194 the ~190k distinct interned clauses occupied ~6.3M
    /// per-context slots (~33x); the base layer collapses the shared part of
    /// that to one copy while every read still sees the identical id sequence.
    /// Invalidated alongside `shared_closure` on incremental ontology insert.
    shared_base: [Option<Arc<ClauseLayer>>; 2],
    /// The r-Succ-eligible ids of `shared_base[d]`'s closure, in closure order
    /// (see `rsucc_pool_eligible`). Attaching a base must also enter these into
    /// the context's own `rsucc_pool`: the pool is per context (the reach offer
    /// is per edge), and a closure clause such as `→ D(x)` from `⊤ ⊑ D` is a
    /// worked-off clause of every context. Without it the base-layer path
    /// never offered `D(y)` to successors, while the flat path (certification,
    /// KM_NO_SHARE) did (docs/CB-COMPLETENESS-FIXES.md, section 1).
    /// Invalidated with `shared_base`.
    shared_rsucc: [Option<Arc<Vec<u32>>>; 2],
    /// KM_NO_BASE_LAYER: materialise the closure into each context's `delta`
    /// (the pre-base-layer representation) instead of attaching the shared base.
    /// Pure representation A/B switch — the derived fixpoint, posting order and
    /// output are identical either way, which is what
    /// `base_layer_matches_flat_representation` and
    /// `shared_base_classification_matches_flat` check.
    base_layer: bool,
    /// Same idea as `shared_closure` but under the *root* literal ordering
    /// (`root=true`): the facts+TBox closure of an empty-core root context.
    /// Seeded into every query root context (core `{A(x)}`) so the shared TBox
    /// reasoning is computed once rather than per classified concept.  Root and
    /// non-root orderings differ (query concepts are mutually incomparable at a
    /// root), so the two closures are kept separate and never crossed.
    /// (Arena ids in the root domain.)
    shared_root_closure: Option<Vec<u32>>,
    equality: bool,
    /// Intern table for back-substituted pred clauses: one copy per distinct
    /// content, shared across all receiving contexts (which store ids in their
    /// deduplication sets and exact body indexes). The same clause shape recurs
    /// across thousands of contexts
    /// on role-chain ontologies, where the per-context copies dominated peak
    /// memory.  Append-only; ids are stable.
    pred_interned: Vec<PredClause>,
    /// One sound sender origin per interned payload. This vector remains empty
    /// in ordinary runs and is allocated only for certification histories.
    pred_origins: Vec<Option<PredOrigin>>,
    /// content hash -> candidate ids (collisions resolved by exact comparison)
    pred_intern_idx: HashMap<u64, Posting>,
    /// Global content-interned clause arenas, one per ordering domain
    /// (`[non-root, root]` -- the same (body, head) has a different cached
    /// `max_head` under the root vs non-root literal ordering, so the domains
    /// are kept separate and never crossed).  Append-only; each distinct
    /// clause is stored once and contexts reference it by id, which collapses
    /// the per-context copies of the seeded shared closure and of clauses
    /// re-derived across contexts.
    cc_arena: [Vec<ContextClause>; 2],
    /// Dense subsumption pre-filter, one entry per `cc_arena` entry and always
    /// the same length (see `ClauseSig`).  Kept out of `ContextClause` on
    /// purpose: the subsumption scans read only this array, so keeping it flat
    /// is what makes a long posting-list walk cache-resident.
    cc_sig: [Vec<ClauseSig>; 2],
    /// content hash -> candidate arena ids, per domain (exact-compare verified)
    cc_intern_idx: [HashMap<u64, Vec<u32>>; 2],
    /// Complete chronological clause-insertion history for mandatory CB Lean
    /// certification.  `None` in ordinary runs, so the hot path pays one
    /// predictable branch and allocates no provenance data. Arena ids remain
    /// valid even after back-subsumption, which preserves every intermediate
    /// premise needed for post-run derivation reconstruction.
    certificate_history: Option<Vec<CbLiveInsertionEvent>>,
    pub dropped_unsupported: usize,
    /// A resource backstop dropped work before the monotone fixpoint. The
    /// derived clauses remain sound, but classification is not complete and
    /// must never be published as a successful answer.
    message_truncated: bool,
    /// A retained insertion ended demand-driven offers (`demand_active`).
    demand_off: bool,
    /// A context whose empty clause is global inconsistency (the ground
    /// context, or a root context with an empty core: the ⊤ context or the
    /// throwaway ⊤ closure of `ensure_shared_root_closure`) has worked off
    /// the empty clause; `inconsistent()` reads this flag. Monotone: worked-off clauses are only ever replaced by
    /// clauses that subsume them, and only the empty clause subsumes the
    /// empty clause, so `inconsistent()` stays true from here on.
    global_refutation: bool,
    /// Stop the run once `global_refutation` holds (see
    /// `set_stop_on_global_refutation`). Off by default; the one-shot
    /// classification paths of `Reasoner::saturate` switch it on.
    stop_on_global_refutation: bool,
    /// Nom rule (arXiv:1805.01396 Table 3): `K`, where `K + 1` is the largest
    /// neighbour-variable index `i` (of `z_i`) over the whole ontology — the
    /// width of the additional-nominal disjunction `⋁_{i=1}^K y ≈ o'_{ρ·S^i}`.
    /// 0 when the ontology has at most one neighbour variable per clause (the
    /// Nom preconditions then cannot arise).
    nom_k: usize,
    /// Additional-nominal interner: one disjoint block per exact grounded Hyper
    /// firing. Replaying the same firing reuses its block, while unrelated
    /// firings never share existential witnesses. This is the compositional
    /// boundary proved by `Nominals.nom_family_sound`.
    /// Interior mutability: allocation happens inside the otherwise read-only
    /// Hyper resolvent build (single-threaded engine, never shared).
    nom_table: std::cell::RefCell<HashMap<NomFiringKey, Vec<Term>>>,
    /// Common-cover reuse records (`Nominals.nom_shared_cover_sound`).
    nom_covers: std::cell::RefCell<Vec<NomCover>>,
    /// Number of additional nominal terms stored across all firing blocks.
    nom_allocated: std::cell::Cell<usize>,
    /// next fresh individual id (starts above every input individual)
    nom_next: std::cell::Cell<i32>,
    /// first additional-nominal id (= the initial `nom_next`): ids at or
    /// above this are Nom-introduced and exempt from the r-Pred
    /// announcement guard (no context can have announced them)
    nom_base: Term,
    /// Additional-nominal budget (`KM_NOM_BUDGET`, default 4096).  The Nom rule
    /// is the doubly-exponential source of the calculus; on exhaustion further
    /// Nom conclusions are dropped with an explicit warning (sound, possibly
    /// incomplete — never silent).
    nom_budget: usize,
    nom_truncated: std::cell::Cell<bool>,
    /// instrumentation counters (only read under KM_STATS)
    stat_propagate: u64,
    stat_pred_checks: u64,
    stat_succ_scans: u64,
    stat_saturate: u64,
    /// KM_MSGPROF diagnostic: Pred messages emitted per sender context, indexed
    /// by context id.  Empty (and never written) unless the variable is set, so
    /// the production path pays nothing.
    stat_pred_out_by_ctx: Vec<u64>,
    /// KM_MSGPROF diagnostic: arrivals that were exact duplicates of a payload
    /// this receiver already held, arrivals whose join found no provider, the
    /// conclusions the joins produced, and how many of those were genuinely new
    /// clauses in the receiver.  Together they separate "the broadcast is
    /// re-deriving what every receiver already has" from "each receiver draws a
    /// different conclusion".
    stat_pred_dup_arrival: u64,
    stat_pred_empty_join: u64,
    stat_pred_conclusions: u64,
    stat_pred_conclusions_new: u64,
    /// Direction B (`KM_SPLIT`) increment 2: per-context-core assumed disjunct
    /// facts. When a context with a core present here is (first) created, the
    /// listed concept facts `⊤ → d(x)` are seeded into it — this is how the
    /// splitting driver assumes a disjunct in a SUCCESSOR context, not only the
    /// query root. Cores are deterministic given the decisions, so the same
    /// context arises (and gets the same seed) across the fresh-engine-per-branch
    /// runs. Empty in the default (non-split) path.
    branch_decisions: HashMap<Vec<Pred>, Vec<Iri>>,
}

/// Stable, deterministic production snapshot used to construct the nested CB
/// certificate.  These are live engine values, not counters reconstructed by
/// the certificate producer.  Predicate and term ids remain in KM's compact
/// runtime representation here; the wire adapter performs the checked
/// conversion to Lean's nested terms.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLivePred {
    pub kind: &'static str,
    pub iri: Iri,
    pub first: Term,
    pub second: Option<Term>,
}

impl From<Pred> for CbLivePred {
    fn from(predicate: Pred) -> Self {
        match predicate {
            Pred::Concept { iri, t } => Self {
                kind: "concept",
                iri,
                first: t,
                second: None,
            },
            Pred::Role { iri, s, t } => Self {
                kind: "role",
                iri,
                first: s,
                second: Some(t),
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLiveLit {
    pub kind: &'static str,
    pub iri: Option<Iri>,
    pub first: Term,
    pub second: Option<Term>,
}

impl From<Pred> for CbLiveLit {
    fn from(predicate: Pred) -> Self {
        match predicate {
            Pred::Concept { iri, t } => Self {
                kind: "concept",
                iri: Some(iri),
                first: t,
                second: None,
            },
            Pred::Role { iri, s, t } => Self {
                kind: "role",
                iri: Some(iri),
                first: s,
                second: Some(t),
            },
        }
    }
}

impl From<Lit> for CbLiveLit {
    fn from(literal: Lit) -> Self {
        match literal {
            Lit::P(predicate) => predicate.into(),
            Lit::Eq { s, t } => Self {
                kind: "equality",
                iri: None,
                first: s,
                second: Some(t),
            },
            Lit::Ineq { s, t } => Self {
                kind: "inequality",
                iri: None,
                first: s,
                second: Some(t),
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLiveClause {
    pub body: Vec<CbLiveLit>,
    pub head: Vec<CbLiveLit>,
}

impl From<&ContextClause> for CbLiveClause {
    fn from(clause: &ContextClause) -> Self {
        Self {
            body: clause.body.iter().copied().map(Into::into).collect(),
            head: clause.head.iter().copied().map(Into::into).collect(),
        }
    }
}

impl From<&OntologyClause> for CbLiveClause {
    fn from(clause: &OntologyClause) -> Self {
        Self {
            body: clause.body.iter().copied().map(Into::into).collect(),
            head: clause.head.iter().copied().map(Into::into).collect(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLivePredecessorEdge {
    pub predecessor_context: usize,
    pub label: Term,
    pub pushed: Vec<CbLivePred>,
    pub pred_pool_seen: Vec<u32>,
    pub edge_seen: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLiveSuccessorEdge {
    pub label: Term,
    pub target_context: usize,
    pub rsucc_reach_hwm: usize,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLiveInsertionEvent {
    pub sequence: usize,
    pub context_index: usize,
    pub root: bool,
    pub clause_id: u32,
    pub origin_hint: &'static str,
    pub origin_index: Option<usize>,
    /// Production rule family that requested this insertion. Seed origins are
    /// resolved exactly after saturation; derived events retain this family so
    /// the certificate producer can reconstruct the corresponding checked
    /// justification without guessing across every calculus rule.
    pub rule_hint: Option<&'static str>,
    pub rule_evidence: Option<CbLiveRuleEvidence>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum CbLiveRuleEvidence {
    Hyper {
        ontology_index: usize,
        instantiated_source: CbLiveClause,
        context_clause_ids: Vec<u32>,
        matched_predicates: Vec<CbLivePred>,
        substitution: Vec<CbLiveSubstitution>,
    },
    Factor {
        source_clause_id: u32,
        common: Term,
        first: Term,
        second: Term,
    },
    Paramodulate {
        equality_clause_id: u32,
        other_clause_id: u32,
        left: Term,
        right: Term,
        literal: CbLiveLit,
    },
    JoinResolve {
        consumer_clause_id: u32,
        provider_clause_id: u32,
        ground: CbLivePred,
    },
    Join3 {
        consumer_clause_id: u32,
        provider_clause_id: u32,
        bridge_clause_id: u32,
        ground: CbLivePred,
        general: CbLivePred,
        term: Term,
    },
    Pred {
        sender_context_index: usize,
        sender_clause_id: u32,
        edge_label: Term,
        payload: CbLiveClause,
        provider_clause_ids: Vec<u32>,
        matched_predicates: Vec<CbLivePred>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLiveSubstitution {
    pub variable_id: Term,
    pub value: Term,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLiveContextSnapshot {
    pub context_index: usize,
    pub context_id: usize,
    pub root: bool,
    pub nominal_ground: bool,
    pub query_concept: Option<Iri>,
    pub core: Vec<CbLivePred>,
    pub retained_clause_ids: Vec<u32>,
    pub todo_clause_ids: Vec<u32>,
    pub dirty: bool,
    pub pred_pool_ids: Vec<u32>,
    pub pred_hwm: usize,
    pub succ_pool_ids: Vec<u32>,
    pub succ_hwm: usize,
    pub rsucc_pool_ids: Vec<u32>,
    pub rsucc_hwm: usize,
    pub rsucc_reach: Vec<CbLivePred>,
    pub rsucc_offered: usize,
    pub rsucc_edges_grew: bool,
    pub predecessors: Vec<CbLivePredecessorEdge>,
    pub successors: Vec<CbLiveSuccessorEdge>,
    /// Flattened in the same deterministic edge order for the Lean terminal
    /// state wire. The full edge records above remain the authoritative live
    /// snapshot and are used by the stronger edge-correspondence layer.
    pub predecessor_edge_seen: Vec<usize>,
    pub successor_reach_hwm: Vec<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct CbLiveTerminalSnapshot {
    pub version: u32,
    pub comp_fn_bits: u32,
    pub concept_count: usize,
    /// Exact name interner consumed by the production taxonomy readout.
    pub concept_names: Vec<String>,
    /// Role name interner (role ids of `source_ontology`), read by the
    /// frontend half of the CBAlg checker (`FrontCheck.lean`).
    pub role_names: Vec<String>,
    /// Ordering metadata consumed by the source-bound Lean closure checker.
    pub concept_internal: Vec<bool>,
    pub forward_role_succ_trigger: Vec<bool>,
    pub backward_role_succ_trigger: Vec<bool>,
    pub root_concept_order_mode: String,
    pub non_root_concept_order_mode: String,
    pub pred_trigger_literals: Vec<CbLiveLit>,
    pub role_count: usize,
    pub function_count: usize,
    pub source_individual_count: usize,
    pub runtime_individual_count: usize,
    pub source_ontology: Vec<CbLiveClause>,
    pub rsucc_enabled: bool,
    pub reach_concept_ids: Vec<Iri>,
    /// `Sig::grounded_label` as ids: concepts whose labels on an individual
    /// the ground context offers over that individual's grounded edges.
    pub grounded_label_concept_ids: Vec<Iri>,
    /// `Sig::individual_labels_every_edge` (`IndividualLabels.everyEdge`).
    pub individual_labels_every_edge: bool,
    /// Offers of those labels wait for demand (`IndividualLabels.demand`).
    pub rsucc_demand: bool,
    pub ordinary_clause_arena: Vec<CbLiveClause>,
    pub root_clause_arena: Vec<CbLiveClause>,
    pub pending_messages: usize,
    pub message_truncated: bool,
    pub nominal_truncated: bool,
    pub insertion_history: Vec<CbLiveInsertionEvent>,
    pub contexts: Vec<CbLiveContextSnapshot>,
}

#[cfg(test)]
mod cb_live_snapshot_tests {
    use super::*;

    #[test]
    fn optional_hyper_evidence_preserves_terminal_state() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let pred = |iri| Pred::Concept { iri, t: X };
        let clauses = vec![
            OntologyClause::new(vec![pred(a)], vec![Lit::P(pred(b))]),
            OntologyClause::new(vec![pred(a)], vec![Lit::P(pred(c))]),
            OntologyClause::new(vec![pred(b), pred(c)], vec![Lit::P(pred(d))]),
        ];
        let mut ordinary = Engine::new(sig, clauses, 0);
        ordinary.certificate_history = None;
        let mut certified = ordinary.clone();
        certified.certificate_history = Some(Vec::new());
        ordinary.run_for(&[a]);
        certified.run_for(&[a]);
        let plain = ordinary.live_terminal_snapshot();
        let mut recorded = certified.live_terminal_snapshot();
        let hyper = recorded
            .insertion_history
            .iter()
            .filter_map(|event| match event.rule_evidence.as_ref() {
                Some(CbLiveRuleEvidence::Hyper {
                    instantiated_source,
                    context_clause_ids,
                    matched_predicates,
                    ..
                }) => Some((instantiated_source, context_clause_ids, matched_predicates)),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert!(!hyper.is_empty());
        assert!(hyper.iter().any(|(source, _, _)| source.body.len() == 2));
        for (source, premises, matches) in hyper {
            assert_eq!(source.body.len(), premises.len());
            assert_eq!(source.body.len(), matches.len());
        }
        recorded.insertion_history.clear();
        assert_eq!(plain, recorded);
        assert_eq!(ordinary.subsumptions(), certified.subsumptions());
    }

    #[test]
    fn successor_edge_without_reach_leaves_no_pending_rsucc_sweep() {
        let _test_env = crate::test_env::read();
        // D ⊑ ∃r.A: context D gains an r-successor edge but never an r-Succ
        // pool entry, so the terminal snapshot must not report a pending
        // `successors × reach` sweep (checkers-on defect B2).
        let mut sig = Sig::default();
        let d = sig.concept("D");
        let a = sig.concept("A");
        let r = sig.role("r");
        let f = fterm(1);
        let clauses = vec![
            OntologyClause::new(
                vec![Pred::Concept { iri: d, t: X }],
                vec![Lit::P(Pred::Role { iri: r, s: X, t: f })],
            ),
            OntologyClause::new(
                vec![Pred::Concept { iri: d, t: X }],
                vec![Lit::P(Pred::Concept { iri: a, t: f })],
            ),
        ];
        let mut engine = Engine::new(sig, clauses, 0);
        Arc::make_mut(&mut engine.sig).rsucc = true;
        engine.run_for(&[d]);
        let snapshot = engine.live_terminal_snapshot();
        assert!(snapshot
            .contexts
            .iter()
            .any(|context| !context.successors.is_empty()));
        for context in &snapshot.contexts {
            assert!(!context.rsucc_edges_grew, "context {}", context.context_index);
            assert_eq!(context.rsucc_offered, context.rsucc_reach.len());
        }
    }

    #[test]
    fn terminal_snapshot_is_exact_stable_and_complete() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let query = sig.concept("A");
        let reach = sig.concept("__trans__r__A");
        let clauses = vec![OntologyClause::new(
            vec![Pred::Concept { iri: query, t: X }],
            vec![Lit::P(Pred::Concept { iri: reach, t: X })],
        )];
        let mut engine = Engine::new(sig, clauses, 0);
        Arc::make_mut(&mut engine.sig).rsucc = true;
        engine.run_for(&[query]);

        let first = engine.live_terminal_snapshot();
        let second = engine.live_terminal_snapshot();
        assert_eq!(first, second);
        assert_eq!(
            serde_json::to_vec(&first).unwrap(),
            serde_json::to_vec(&second).unwrap()
        );
        assert_eq!(first.version, 6);
        assert_eq!(first.concept_count, engine.sig.concept_names.len());
        assert_eq!(first.concept_internal, engine.sig.concept_internal);
        assert_eq!(
            first.forward_role_succ_trigger,
            engine.sig.forward_role_succ_trigger
        );
        assert_eq!(
            first.backward_role_succ_trigger,
            engine.sig.backward_role_succ_trigger
        );
        assert!(!first.root_concept_order_mode.is_empty());
        assert!(!first.non_root_concept_order_mode.is_empty());
        assert_eq!(first.role_count, engine.sig.role_names.len());
        assert_eq!(first.source_ontology.len(), engine.ont.clauses.len());
        assert!(first.rsucc_enabled);
        assert_eq!(first.reach_concept_ids, (0..first.concept_count as Iri).collect::<Vec<_>>());
        assert!(first.pending_messages == 0);
        assert!(!first.message_truncated && !first.nominal_truncated);
        assert!(first.contexts.iter().all(|context| {
            context.context_index == context.context_id
                && context.todo_clause_ids.is_empty()
                && !context.dirty
                && context.pred_hwm == context.pred_pool_ids.len()
                && context.succ_hwm == context.succ_pool_ids.len()
                && context.rsucc_hwm == context.rsucc_pool_ids.len()
                && context.rsucc_offered == context.rsucc_reach.len()
                && !context.rsucc_edges_grew
                && context
                    .successors
                    .iter()
                    .all(|edge| edge.rsucc_reach_hwm == context.rsucc_reach.len())
        }));
    }
}

/// Direction B (`KM_SPLIT`): the consequences of one query context's closure,
/// read for the splitting driver. `units` are the forced `⊤ → B(x)` subsumers
/// in this branch; `disjunctions` are the residual `⊤ → l1(x) ∨ … ∨ lk(x)`
/// fact-disjunctions (all concept-on-x) that are the branch's split points.
/// `foreign` is set when a residual multi-head clause is NOT all-concept-on-x
/// (a disjunction over roles/equalities/successor terms): such a clause cannot
/// be split by the propositional-on-x driver, so the driver falls back to the
/// (complete) default engine for that query rather than risk incompleteness.
pub struct ClosureFacts {
    pub unsat: bool,
    pub foreign: bool,
    pub units: Vec<Iri>,
    /// Split points: `(context core, disjunct concept-iris on that context's
    /// central variable)`. Increment 2 splits disjunctions in ANY context (not
    /// just the query root), keyed by the context's core so the decision is
    /// reproducible across fresh-engine-per-branch runs.
    pub split_points: Vec<(Vec<Pred>, Vec<Iri>)>,
}

impl Engine {
    pub fn new(sig: Sig, ont_clauses: Vec<OntologyClause>, dropped: usize) -> Engine {
        Engine::from_prepared(&Engine::prepare(sig, ont_clauses, dropped))
    }

    /// Finalize the ontology once: index the clauses, complete the signature's
    /// trigger analysis, compute the Nom parameters and the nominal-enumeration
    /// certificates.  The result is immutable and shareable, so a query-parallel
    /// classification prepares it once and hands the same copy to every worker
    /// (`from_prepared`) instead of re-indexing and re-cloning the clause arena
    /// per worker.  Output-identical: `Engine::new` is exactly `prepare` followed
    /// by `from_prepared`, and preparation is a pure function of the input clause
    /// set.
    pub fn prepare(sig: Sig, ont_clauses: Vec<OntologyClause>, dropped: usize) -> PreparedOntology {
        Engine::prepare_opts(sig, ont_clauses, dropped, true)
    }

    /// `prepare`, with the one-element-domain merge
    /// (`add_domain_singleton_equalities`) switched by `domain_singleton`.
    /// The cb-horn model builder (`cb_model`) reads one context per
    /// individual and keeps the merge off.
    pub fn prepare_opts(
        sig: Sig,
        ont_clauses: Vec<OntologyClause>,
        dropped: usize,
        domain_singleton: bool,
    ) -> PreparedOntology {
        let mut sig = sig;
        // A role pointing into the central variable can consume a parent
        // label in a successor context. Enable edge-conditioned label offers
        // for these ontologies without requiring an external tuning flag.
        sig.rsucc = std::env::var_os("KM_RSUCC").is_some()
            || ont_clauses.iter().any(clause_enables_rsucc);
        // The r-Succ offer of individual labels over every edge
        // (arXiv:1805.01396, `Su^r`), on by default.
        // KM_RSUCC_INDIVIDUAL_LABELS=0 turns it off (the grounded edges `f(o)`
        // of the ground context only), `auto` turns it on for the inputs of
        // `individual_label_shape` only, `all` offers every concept.
        let labels_mode = std::env::var("KM_RSUCC_INDIVIDUAL_LABELS").unwrap_or_default();
        sig.individual_labels_every_edge = match labels_mode.as_str() {
            "0" => false,
            "auto" => {
                let wide = grounded_label_concepts(&ont_clauses, sig.concept_names.len(), true);
                individual_label_shape(&ont_clauses, &wide)
            }
            _ => true,
        };
        if std::env::var_os("KM_TIMING").is_some() && labels_mode == "auto" {
            eprintln!("KM_TIMING individual-label shape: {}", sig.individual_labels_every_edge);
        }
        sig.grounded_label =
            grounded_label_concepts(&ont_clauses, sig.concept_names.len(), sig.individual_labels_every_edge);
        {
            let n = sig.concept_names.len();
            let mut readers: Vec<Vec<(Iri, bool)>> = vec![Vec::new(); n];
            let mut always = vec![false; n];
            for clause in &ont_clauses {
                let roles: Vec<(Iri, Term, Term)> = clause
                    .body
                    .iter()
                    .filter_map(|p| match *p { Pred::Role { iri, s, t } => Some((iri, s, t)), _ => None })
                    .collect();
                for p in &clause.body {
                    let Pred::Concept { iri, t: v } = *p else { continue };
                    let Some(slot) = readers.get_mut(iri as usize) else { continue };
                    // Hyper grounds the central variable only in the ground
                    // context, which never defers: a central atom reads no label.
                    if is_central(v) {
                        continue;
                    }
                    let mut anchored = false;
                    for &(r, s, t) in &roles {
                        if is_central(s) && t == v {
                            anchored = true;
                            if !slot.contains(&(r, true)) {
                                slot.push((r, true));
                            }
                        }
                        if s == v && is_central(t) {
                            anchored = true;
                            if !slot.contains(&(r, false)) {
                                slot.push((r, false));
                            }
                        }
                    }
                    // A reader on a constant or on a term no central role atom
                    // binds: offer the concept unconditionally.
                    if !anchored || is_individual(v) {
                        always[iri as usize] = true;
                    }
                }
            }
            let mut rev: std::collections::HashMap<Iri, Vec<(Iri, bool)>> = std::collections::HashMap::new();
            for (b, list) in readers.iter().enumerate() {
                for &(r, d) in list {
                    rev.entry(r).or_default().push((b as Iri, d));
                }
            }
            sig.label_readers = readers;
            sig.label_always = always;
            sig.role_label_readers = rev;
        }
        if std::env::var_os("KM_RSUCC_INDIVIDUAL_LABELS").is_some_and(|v| v == "all") {
            // Diagnostic: offer the labels of every concept.
            sig.grounded_label.iter_mut().for_each(|g| *g = true);
        }
        if sig.individual_labels_every_edge
            && !sig.rsucc
            && sig.grounded_label.iter().any(|&g| g)
            && ont_clauses.iter().any(clause_mentions_individual)
        {
            sig.rsucc = true;
            // KM_RSUCC_INDIVIDUAL_LABELS_CENTRAL=1 restores the central offers
            // as well (A/B against the labels-only mode).
            sig.rsucc_labels_only = std::env::var_os("KM_RSUCC_INDIVIDUAL_LABELS_CENTRAL").is_none();
        }
        let mut ont_clauses = ont_clauses;
        let domain_singleton_units =
            if domain_singleton { add_domain_singleton_equalities(&mut ont_clauses) } else { 0 };
        if std::env::var_os("KM_PROF").is_some() && domain_singleton_units != 0 {
            eprintln!("KM_PROF domain-singleton units={domain_singleton_units}");
        }
        let (ont_clauses, max_input_ind, ground_merge) =
            merge_asserted_ground_equalities(ont_clauses);
        if std::env::var_os("KM_PROF").is_some() && ground_merge.asserted_pairs != 0 {
            eprintln!(
                "KM_PROF deterministic-same-merge asserted_pairs={} merged_aliases={} clauses_before={} clauses_after={}",
                ground_merge.asserted_pairs,
                ground_merge.merged_aliases,
                ground_merge.clauses_before,
                ground_merge.clauses_after,
            );
        }
        let mut ont = Ontology::default();
        for c in ont_clauses {
            ont.push_clause(&mut sig, c, true);
        }
        // Sort+dedup the body-predicate candidate lists ONCE: the ontology is
        // immutable, so `clauses_cand` returns an already-canonical borrowed
        // slice instead of cloning+sorting+deduping on every Hyper call.
        // Output-identical (same candidate set, same order); just not rebuilt
        // per call.  (`concept_body_any` can list a clause twice when its body
        // mentions the same concept iri on two terms, e.g. `C(x) ∧ C(y)`.)
        ont.canonicalise_candidates();
        // Nom-rule parameters: K + 1 = the largest z_i index over the ontology,
        // and fresh additional nominals are allocated above every input
        // individual id (so the term/label order extends allocation order).
        let mut max_z: i32 = 0;
        // Fresh additional nominals must lie above every INPUT individual,
        // including aliases removed by the deterministic equality quotient.
        // Reusing a merged-away input id would not be fresh in OWL semantics.
        let mut max_ind: i32 = max_input_ind;
        {
            let mut see = |t: Term| {
                if is_neighbour(t) && t != Y {
                    max_z = max_z.max((Y - t) as i32);
                } else if is_individual(t) {
                    max_ind = max_ind.max(ind_id(t));
                } else if is_comp(t) {
                    max_ind = max_ind.max(ind_id(comp_parts(t).1));
                }
            };
            for c in &ont.clauses {
                for p in &c.body {
                    match *p {
                        Pred::Concept { t, .. } => see(t),
                        Pred::Role { s, t, .. } => {
                            see(s);
                            see(t);
                        }
                    }
                }
                for l in &c.head {
                    match *l {
                        Lit::P(Pred::Concept { t, .. }) => see(t),
                        Lit::P(Pred::Role { s, t, .. }) => {
                            see(s);
                            see(t);
                        }
                        Lit::Eq { s, t } | Lit::Ineq { s, t } => {
                            see(s);
                            see(t);
                        }
                    }
                }
            }
        }
        let nominal_enumerations = detect_nominal_enumerations(&sig, &ont.clauses);
        PreparedOntology {
            sig: Arc::new(sig),
            ont: Arc::new(ont),
            nominal_enumerations: Arc::new(nominal_enumerations),
            nom_k: (max_z - 1).max(0) as usize,
            nom_first: max_ind + 1,
            dropped_unsupported: dropped,
            cancel: thread_cancel_flag(),
        }
    }

    /// A fresh engine over an already prepared ontology.  Only the per-engine
    /// mutable saturation state (contexts, arenas, message queue, Nom interner)
    /// is allocated; the clause arena, signature and nominal certificates are
    /// shared with every other engine built from the same `PreparedOntology`.
    /// True once the supervisor abandoned this run (never for ordinary runs).
    #[inline]
    fn cancel_requested(&self) -> bool {
        self.cancel
            .as_ref()
            .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Relaxed))
    }

    pub fn from_prepared(prepared: &PreparedOntology) -> Engine {
        let nom_budget = std::env::var("KM_NOM_BUDGET")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(4096);
        Engine {
            cancel: prepared.cancel.clone(),
            sig: Arc::clone(&prepared.sig),
            ont: Arc::clone(&prepared.ont),
            contexts: Vec::new(),
            core_index: HashMap::default(),
            ground_ctx: None,
            nominal_enumerations: Arc::clone(&prepared.nominal_enumerations),
            nominal_shortcuts: HashMap::default(),
            msgs: VecDeque::new(),
            successor_ctxs: HashMap::default(),
            central_index: HashMap::default(),
            central_key_extra: HashMap::default(),
            class_dropped_hypotheses: Default::default(),
            central: std::env::var_os("KM_NO_CENTRAL").is_none(),
            // Portfolio candidate flags (cached once; default OFF/inert).
            core_cap: std::env::var("KM_CORE_CAP")
                .ok()
                .and_then(|s| s.parse().ok())
                .unwrap_or(0),
            minimal_core: std::env::var_os("KM_MINIMAL_CORE").is_some(),
            seed_from_subset: std::env::var_os("KM_SEED_FROM_SUBSET").is_some(),
            prof: std::env::var_os("KM_PROF").is_some(),
            trace_sat: std::env::var_os("KM_SAT").is_some(),
            storage_probe: std::env::var_os("KM_STORAGE_PROBE")
                .map(|_| std::time::Instant::now()),
            trigskip: std::env::var_os("KM_NO_TRIGSKIP").is_none(),
            prof_time: std::env::var_os("KM_PROF_TIME").is_some(),
            // Default ON (sound: units-first is confluent scheduling, early-unsat
            // is a ⊥-subsumes-all short-circuit). Validated gold-clean + net
            // faster + recovers 10908 across the full ORE corpus (IBEX 47526798,
            // results/keep-improvements-20260615.txt). Opt out with KM_NO_*.
            todo_units_first: !std::env::var_os("KM_NO_TODO_UNITS_FIRST").is_some(),
            early_unsat: !std::env::var_os("KM_NO_EARLY_UNSAT").is_some(),
            shared_closure: None,
            shared_root_closure: None,
            shared_base: [None, None],
            shared_rsucc: [None, None],
            base_layer: std::env::var_os("KM_NO_BASE_LAYER").is_none(),
            equality: true,
            pred_interned: Vec::new(),
            pred_origins: Vec::new(),
            pred_intern_idx: HashMap::default(),
            cc_arena: [Vec::new(), Vec::new()],
            cc_sig: [Vec::new(), Vec::new()],
            cc_intern_idx: [HashMap::default(), HashMap::default()],
            // `KM_CB_HISTORY` records the insertion history without the Lean
            // publication gate, for the CBAlg per-run checker
            // (docs/CB-RUST-REFINEMENT.md). Off by default.
            certificate_history: (std::env::var_os("KM_CB_LEAN_REQUIRED").is_some()
                || std::env::var_os("KM_CB_HISTORY").is_some())
                .then(Vec::new),
            dropped_unsupported: prepared.dropped_unsupported,
            message_truncated: false,
            demand_off: false,
            global_refutation: false,
            stop_on_global_refutation: false,
            nom_k: prepared.nom_k,
            nom_table: std::cell::RefCell::new(HashMap::default()),
            nom_covers: std::cell::RefCell::new(Vec::new()),
            nom_allocated: std::cell::Cell::new(0),
            nom_next: std::cell::Cell::new(prepared.nom_first),
            nom_base: ind_term(prepared.nom_first),
            nom_budget,
            nom_truncated: std::cell::Cell::new(false),
            stat_propagate: 0,
            stat_pred_checks: 0,
            stat_succ_scans: 0,
            stat_saturate: 0,
            stat_pred_out_by_ctx: Vec::new(),
            stat_pred_dup_arrival: 0,
            stat_pred_empty_join: 0,
            stat_pred_conclusions: 0,
            stat_pred_conclusions_new: 0,
            branch_decisions: HashMap::default(),
        }
    }

    /// Check whether appending `additions` can preserve the existing context
    /// graph and its cached ordering/index invariants.  A rejected insertion is
    /// still supported exactly by the caller's fresh-engine fallback.
    pub(crate) fn retained_insert_boundary(
        &self,
        additions: &[OntologyClause],
    ) -> Option<RetainedInsertBoundary> {
        if !self.sig.rsucc && additions.iter().any(clause_enables_rsucc) {
            return Some(RetainedInsertBoundary::RSuccActivation);
        }
        for clause in additions {
            // Fresh engines quotient precisely these asserted equalities before
            // building any context.  Replaying an equality conclusion cannot
            // retroactively change the term ids used as context/index keys.
            if clause.body.is_empty()
                && clause.head.len() == 1
                && matches!(clause.head[0], Lit::Eq { s, t } if is_individual(s) && is_individual(t))
            {
                return Some(RetainedInsertBoundary::AssertedGroundEquality);
            }
            if clause.body.is_empty() {
                let mut individuals = Vec::new();
                for literal in &clause.head {
                    lit_inds(literal, &mut individuals);
                }
                if !individuals.is_empty() {
                    return Some(RetainedInsertBoundary::GroundFactInsertion);
                }
            }
            if clause.body.len() == 1
                && clause.head.is_empty()
                && matches!(clause.body[0], Pred::Concept { .. })
            {
                return Some(RetainedInsertBoundary::DirectNothingPromotion);
            }
            // Su/Pr trigger membership participates in literal ordering.  New
            // symbols have no old arena occurrences, but changing a bit for an
            // existing symbol would invalidate every cached max-head mask that
            // mentions it.
            for body in &clause.body {
                match *body {
                    Pred::Concept { iri, t }
                        if is_central(t)
                            && (iri as usize) < self.sig.concept_succ_trigger.len()
                            && !self.sig.concept_succ_trigger[iri as usize] =>
                    {
                        return Some(RetainedInsertBoundary::ExistingTriggerOrdering);
                    }
                    Pred::Role { iri, s, t }
                        if (iri as usize) < self.sig.role_names.len()
                            && ((is_central(s)
                                && !self.sig.forward_role_succ_trigger[iri as usize])
                                || (is_central(t)
                                    && !self.sig.backward_role_succ_trigger[iri as usize])) =>
                    {
                        return Some(RetainedInsertBoundary::ExistingTriggerOrdering);
                    }
                    _ => {}
                }
            }
        }
        let max_added_individual = input_max_individual(additions);
        if max_added_individual >= ind_id(self.nom_base) && !self.nom_table.borrow().is_empty() {
            return Some(RetainedInsertBoundary::AdditionalNominalCollision);
        }
        None
    }

    fn retained_edge_count(&self) -> usize {
        self.contexts.iter().map(|ctx| ctx.successors.len()).sum()
    }

    fn retained_clause_count(&self) -> usize {
        self.contexts.iter().map(|ctx| ctx.worked_off_len()).sum()
    }

    pub(crate) fn retained_state_counts(&self) -> RetainedInsertStats {
        let contexts = self.contexts.len();
        let clauses = self.retained_clause_count();
        let edges = self.retained_edge_count();
        RetainedInsertStats {
            contexts_before: contexts,
            context_clauses_before: clauses,
            edges_before: edges,
            contexts_after: contexts,
            context_clauses_after: clauses,
            edges_after: edges,
        }
    }

    /// Append clauses to a completed engine and resume its monotone saturation
    /// from the retained context graph.  The caller must first pass
    /// `retained_insert_boundary`; this method changes only schedule and
    /// enumeration, not the calculus rules:
    ///
    /// * new ontology facts enter every existing context;
    /// * every active worked-off side clause is replayed through Hyper against
    ///   the extended ontology indexes;
    /// * newly derived clauses follow the ordinary todo, equality, Succ, Pred,
    ///   Join, and message-fixpoint paths;
    /// * future contexts use freshly computed shared closures.
    ///
    /// Since additions cannot invalidate an old consequence and KM's
    /// saturation is monotone/confluent, the resumed fixpoint equals a fresh
    /// run over the union.  No calculus rule changes, so Lean re-certification
    /// is not required.
    pub(crate) fn insert_ontology_clauses_retained(
        &mut self,
        mut next_sig: Sig,
        additions: Vec<OntologyClause>,
    ) -> RetainedInsertStats {
        debug_assert!(self.retained_insert_boundary(&additions).is_none());
        debug_assert_eq!(
            &next_sig.concept_names[..self.sig.concept_names.len()],
            self.sig.concept_names.as_slice()
        );
        debug_assert_eq!(
            &next_sig.role_names[..self.sig.role_names.len()],
            self.sig.role_names.as_slice()
        );

        let mut stats = self.retained_state_counts();
        // Builder signature vectors contain symbol identity but not ontology
        // trigger analysis. Preserve the old prefix, then let push_clause add
        // the delta bits for newly introduced symbols/clauses.
        for i in 0..self.sig.concept_names.len() {
            next_sig.concept_succ_trigger[i] |= self.sig.concept_succ_trigger[i];
            next_sig.nothing[i] |= self.sig.nothing[i];
        }
        for i in 0..self.sig.role_names.len() {
            next_sig.forward_role_succ_trigger[i] |= self.sig.forward_role_succ_trigger[i];
            next_sig.backward_role_succ_trigger[i] |= self.sig.backward_role_succ_trigger[i];
        }
        next_sig.rsucc = self.sig.rsucc;
        next_sig.rsucc_labels_only = self.sig.rsucc_labels_only;
        next_sig.individual_labels_every_edge = self.sig.individual_labels_every_edge;
        // A retained insertion is the one writer of the otherwise immutable
        // ontology state.  Replacing/`make_mut`-ing the shared handles leaves
        // any other holder (a co-existing engine that shares this prepared
        // ontology) on its own unchanged copy.
        self.sig = Arc::new(next_sig);
        // Demand: the new signature has no reader analysis, so demand ends
        // here and every later offer goes out at once; deliver the deferred
        // ones as well (the closure wire then reports demand off).
        self.demand_off = true;
        for c in 0..self.contexts.len() {
            let deferred: Vec<(usize, Term, Pred)> = self.contexts[c].demand_deferred.drain().flat_map(|(_, v)| v).collect();
            for (from, f, p) in deferred {
                self.msgs.push_back(Msg::Succ { from: pack_msg_context(from), f, p, target: pack_msg_context(c) });
            }
        }

        let first_new = self.ont.clauses.len();
        let max_added_individual = input_max_individual(&additions);
        let mut max_z = self.nom_k as i32 + 1;
        let mut see_z = |term: Term| {
            if is_neighbour(term) && term != Y {
                max_z = max_z.max((Y - term) as i32);
            }
        };
        for clause in &additions {
            for pred in &clause.body {
                match *pred {
                    Pred::Concept { t, .. } => see_z(t),
                    Pred::Role { s, t, .. } => {
                        see_z(s);
                        see_z(t);
                    }
                }
            }
            for literal in &clause.head {
                match *literal {
                    Lit::P(Pred::Concept { t, .. }) => see_z(t),
                    Lit::P(Pred::Role { s, t, .. }) => {
                        see_z(s);
                        see_z(t);
                    }
                    Lit::Eq { s, t } | Lit::Ineq { s, t } => {
                        see_z(s);
                        see_z(t);
                    }
                }
            }
        }
        self.nom_k = self.nom_k.max((max_z - 1).max(0) as usize);
        if max_added_individual >= ind_id(self.nom_base) {
            debug_assert!(self.nom_table.borrow().is_empty());
            self.nom_base = ind_term(max_added_individual + 1);
            self.nom_next.set(max_added_individual + 1);
        }
        for clause in additions {
            // Do not promote direct-bottom clauses into Sig::nothing here: see
            // Ontology::push_clause. Hyper replay derives the exact same bottom
            // consequences without invalidating retained ordering caches.
            let sig = Arc::make_mut(&mut self.sig);
            Arc::make_mut(&mut self.ont).push_clause(sig, clause, false);
        }
        Arc::make_mut(&mut self.ont).canonicalise_candidates();

        // Any cached context-independent closure reflects the old ontology.
        // Existing contexts are replayed below; future contexts recompute the
        // closure lazily from the extended indexes.
        self.shared_closure = None;
        self.shared_root_closure = None;
        // Contexts created from here on need a base built against the extended
        // ontology.  Contexts that already hold the old base keep it: its
        // clauses are still ontology consequences (the insert is monotone), and
        // the Hyper replay below re-derives everything the new clauses add.
        self.shared_base = [None, None];
        self.shared_rsucc = [None, None];
        self.nominal_enumerations =
            Arc::new(detect_nominal_enumerations(&self.sig, &self.ont.clauses));
        self.nominal_shortcuts.clear();

        let old_contexts = self.contexts.len();
        let new_facts: Vec<usize> = (first_new..self.ont.clauses.len())
            .filter(|&index| self.ont.clauses[index].body.is_empty())
            .collect();
        for id in 0..old_contexts {
            // The preflight excludes named-individual facts, whose historical
            // demand-seeding schedule requires a rebuild. Every remaining
            // empty-body x/function fact belongs to every context, exactly as
            // in ordinary `add_facts` initialisation.
            for &fact in &new_facts {
                self.seed_fact(id, fact);
            }

            // The active old side clauses were already worked off before the
            // new ontology clauses existed. Replaying only their Hyper role is
            // sufficient: all local Eq/Factor/Join/Pred relationships among old
            // context clauses already reached a fixpoint, while every new
            // resolvent enters the ordinary full saturation loop below.
            let root = self.contexts[id].root;
            let sides: Vec<u32> = self.contexts[id].worked_off().iter().collect();
            for cid in sides {
                if !self.contexts[id].has_clause(cid) {
                    continue;
                }
                let side = self.cc_arena[root as usize][cid as usize].clone();
                let maxima: Vec<Pred> = side.max_head_predicates().map(|(p, _)| p).collect();
                for max in maxima {
                    for (result, evidence) in self.hyper_with_evidence(id, cid, &side, max, root) {
                        self.add_clause_with_rule(id, result, Some("hyper"), evidence);
                    }
                }
            }
            self.saturate(id);
            self.propagate(id);
        }

        stats.contexts_after = self.contexts.len();
        stats.context_clauses_after = self.retained_clause_count();
        stats.edges_after = self.retained_edge_count();
        stats
    }

    /// Install the Direction-B per-core assumed-disjunct decisions (see
    /// `branch_decisions`). Called by the splitting driver before a branch run.
    pub fn set_branch_decisions<S: BuildHasher>(
        &mut self,
        d: std::collections::HashMap<Vec<Pred>, Vec<Iri>, S>,
    ) {
        self.branch_decisions = d.into_iter().collect();
    }

    /// Find the arena id of a clause with this exact (body, head) content in
    /// the given ordering domain, if it was ever interned, and return the
    /// content hash alongside it. The arena is content-unique, so at most one
    /// id matches. A caller that will intern on a miss can hand the hash back
    /// to `intern_cc_known_new` instead of recomputing it, so a genuinely new
    /// clause is hashed once rather than three times.
    fn cc_lookup(&self, root: bool, c: &ContextClause) -> (u64, Option<u32>) {
        let d = root as usize;
        let h = content_hash(&(&c.body, &c.head));
        let found = self.cc_intern_idx[d].get(&h).and_then(|ids| {
            ids.iter().copied().find(|&i| {
                let a = &self.cc_arena[d][i as usize];
                a.body == c.body && a.head == c.head
            })
        });
        (h, found)
    }

    /// Intern a context clause the caller has already confirmed is absent from
    /// the arena (via `cc_lookup`), reusing the content hash `h` that lookup
    /// computed. Skips the redundant find + re-hash that a naive intern does.
    fn intern_cc_known_new(&mut self, root: bool, c: ContextClause, h: u64) -> u32 {
        let d = root as usize;
        let id = self.cc_arena[d].len() as u32;
        // `cc_sig` is the flat mirror of `cc_arena` and must grow with it in
        // lockstep; every subsumption scan indexes it by arena id.
        self.cc_sig[d].push(ClauseSig::of(&c));
        self.cc_arena[d].push(c);
        self.cc_intern_idx[d].entry(h).or_default().push(id);
        id
    }

    /// Intern a back-substituted pred clause, returning its stable id.
    fn intern_pred(&mut self, pc: PredClause) -> u32 {
        let h = content_hash(&pc);
        if let Some(ids) = self.pred_intern_idx.get(&h) {
            for &i in ids.as_slice() {
                if self.pred_interned[i as usize] == pc {
                    return i;
                }
            }
        }
        let id = self.pred_interned.len() as u32;
        self.pred_interned.push(pc);
        self.pred_intern_idx.entry(h).or_default().push(id);
        id
    }

    fn get_or_create_context(&mut self, core: Vec<Pred>, root: bool, query: Option<Iri>) -> usize {
        let h = content_hash(&core);
        if let Some(ids) = self.core_index.get(&h) {
            for &cand in ids {
                if self.contexts[cand].core == core {
                    return cand;
                }
            }
        }
        let id = self.contexts.len();
        let ctx = Context::new(id, core, root, query);
        self.contexts.push(ctx);
        self.core_index.entry(h).or_default().push(id);
        // Root contexts share the root-ordering facts+TBox closure: seed it and
        // add only the core rule (the facts live in the closure).  The empty-core
        // top context is itself the closure, so seeding it is a no-op-equivalent
        // (it adds no core clause and derives nothing further).
        if root && std::env::var_os("KM_NO_SHARE").is_none() && self.certificate_history.is_none() {
            self.attach_shared_base(id);
            self.add_core(id);
        } else {
            self.init_context(id);
        }
        // Direction B increment 2: seed the assumed-disjunct facts for this
        // core, if the splitting driver decided one here.
        if !self.branch_decisions.is_empty() {
            if let Some(ds) = self.branch_decisions.get(&self.contexts[id].core).cloned() {
                let root = self.contexts[id].root;
                for d in ds {
                    let c = ContextClause::new(
                        vec![],
                        vec![Lit::P(Pred::Concept { iri: d, t: X })],
                        root,
                        &self.sig,
                    );
                    self.add_clause_with_rule(id, c, Some("branch-decision"), None);
                }
            }
        }
        id
    }

    /// Compute the root-ordering facts+TBox closure once (see
    /// `shared_root_closure`).  A throwaway empty-core root context is saturated
    /// from facts+TBox alone and its worked-off snapshotted, then discarded.
    fn ensure_shared_root_closure(&mut self) {
        if self.shared_root_closure.is_some() {
            return;
        }
        let id = self.contexts.len();
        let ctx = Context::new(id, vec![], true, None);
        self.contexts.push(ctx);
        self.init_context(id);
        self.saturate(id);
        let closure: Vec<u32> = self.contexts[id].worked_off().iter().collect();
        debug_assert_eq!(id, self.contexts.len() - 1);
        self.contexts.pop();
        self.shared_root_closure = Some(closure);
    }

    /// Core rule + facts for a freshly created context, then schedule saturation.
    fn init_context(&mut self, id: usize) {
        self.add_core(id);
        self.add_facts(id);
    }

    /// Core rule for context `id`: the empty clause if a core predicate is
    /// owl:Nothing, else one `-> p` clause per core predicate.
    fn add_core(&mut self, id: usize) {
        let root = self.contexts[id].root;
        let core = self.contexts[id].core.clone();
        if core.iter().any(|p| self.sig.is_nothing_pred(p)) {
            let c = ContextClause::new(vec![], vec![], root, &self.sig);
            self.add_clause(id, c);
        } else {
            for p in core {
                let c = ContextClause::new(vec![], vec![Lit::P(p)], root, &self.sig);
                self.add_clause(id, c);
            }
        }
    }

    /// Ontology facts (empty-body clauses) seeded into context `id`.  These are
    /// part of every context-independent closure, so a context seeded from a
    /// shared closure must NOT also call this (the facts are already present).
    fn add_facts(&mut self, id: usize) {
        let facts: Vec<usize> = self.ont.facts.clone();
        for fi in facts {
            self.seed_fact(id, fi);
        }
    }

    /// Seed one ontology fact (empty-body clause `fi`) into context `id`.
    fn seed_fact(&mut self, id: usize, fi: usize) {
        let root = self.contexts[id].root;
        let head = self.ont.clauses[fi].head.clone();
        // apply identity (facts have no neighbour vars); filter invalid eqs / nothing
        let head = self.filter_head(head);
        if let Some(head) = head {
            let c = ContextClause::new(vec![], head, root, &self.sig);
            self.add_clause(id, c);
        }
    }

    /// Grounded Hyper with an empty body: the x-form fact `fi` (`→ L(x)`,
    /// e.g. from `⊤ ⊑ C`) instantiated at individual `o` (`→ L(o)`, `f(x)`
    /// becoming `f(o)`). Only the ground context grounds the central variable;
    /// without these instances a ⊤-fact never reaches an individual that is
    /// not otherwise typed by a body atom the fact's consequences need.
    fn seed_fact_grounded(&mut self, id: usize, fi: usize, o: Term) {
        let root = self.contexts[id].root;
        let mut sigma = CentralSubst::new(true);
        if !sigma.add(X, o) {
            return;
        }
        let head: Vec<Lit> = self.ont.clauses[fi].head.iter()
            .map(|l| l.apply(&|v| sigma.apply(v)))
            .collect();
        if let Some(head) = self.filter_head(head) {
            let c = ContextClause::new(vec![], head, root, &self.sig);
            self.add_clause(id, c);
        }
    }

    /// The ground (nominal root) context `v_r`, created on first use: empty
    /// core, fully pre-seeded with every ground ontology fact, and the only
    /// context where Hyper grounds the central variable.
    fn ground_context(&mut self) -> usize {
        if let Some(id) = self.ground_ctx {
            return id;
        }
        let id = self.contexts.len();
        let ctx = Context::new(id, vec![], false, None);
        self.contexts.push(ctx);
        self.ground_ctx = Some(id);
        let inds: Vec<Term> = self.ont.ground_facts.keys().copied().collect();
        self.contexts[id].seeded_inds.extend(inds);
        let all_inds = self.ont.individuals.clone();
        self.contexts[id].seeded_inds.extend(all_inds.iter().copied());
        self.init_context(id);
        let mut fis: Vec<usize> = self.ont.ground_facts.values().flatten().copied().collect();
        fis.sort_unstable();
        fis.dedup();
        for fi in fis {
            self.seed_fact(id, fi);
        }
        let facts = self.ont.facts.clone();
        for &o in &all_inds {
            for &fi in &facts {
                self.seed_fact_grounded(id, fi, o);
            }
        }
        self.saturate(id);
        id
    }

    /// Complete enumeration-certified class queries from the saturated ground
    /// context. For `A ≡ {o1,…,on}` and any atomic class B,
    /// The governing equivalence is `O ⊨ A ⊑ B` iff `O ⊨ B(oi)` for every
    /// listed individual `oi`.
    ///
    /// The forward direction instantiates the subsumption at every nominal;
    /// the reverse direction follows because every A-element equals one of the
    /// listed individuals. This is the exact finite-enumeration specialization
    /// of Konclude's nominal-label reuse. The ground context is first taken to
    /// its full message fixpoint; if any resource backstop fired, no shortcut is
    /// published and ordinary CB remains responsible for the query.
    fn complete_nominal_enumeration_queries(&mut self, queries: &[Iri]) {
        // KM_ROOT_ORDERED: the enumeration shortcut reads ⊤ → B(o) units off
        // the ground context, and its completeness was validated under the
        // default (incomparable) regime only. Under the ordered regime an
        // entailed unit can be trapped in a residual disjunction, so the
        // shortcut readout is not certified there — fall back to ordinary CB
        // classification (complete via the refutation residue readout).
        // The nominal-label shortcut is exact, but its ground intersection
        // proof is not represented by the live publication wire yet.
        if root_ordered_mode() != 0 || std::env::var_os("KM_CB_LEAN_REQUIRED").is_some() {
            return;
        }
        if std::env::var_os("KM_NO_NOMINAL_LABEL_CACHE").is_some()
            || !queries
                .iter()
                .any(|q| self.nominal_enumerations.contains_key(q))
        {
            return;
        }
        self.run_msg_fixpoint_min();
        if self.incomplete() {
            return;
        }
        let Some(gid) = self.ground_ctx else {
            return;
        };
        let ground = &self.contexts[gid];
        let arena = &self.cc_arena[ground.root as usize];
        if ground.worked_off().iter().any(|ci| {
            let c = &arena[ci as usize];
            c.body.is_empty() && c.head.is_empty()
        }) {
            // The ontology is already inconsistent. `inconsistent()` reports
            // that globally, so no per-class shortcut is needed.
            return;
        }
        // The readout below takes the body-free unit clauses `→ B(o)` and
        // `→ o ≈ o'` as the complete set of ground facts. That holds when
        // every body-free clause of the saturated ground context is a unit
        // (a Horn ground closure: the units generate its least model). A
        // body-free disjunction `→ B(o) ∨ Δ` can hide an entailed unit: the
        // ground context resolves only on maximal literals, so with `Δ`
        // refutable but not maximal the unit `→ B(o)` is never derived
        // (seed r3403: `→ A(c) ∨ c ≈ b` with `A(b)`, docs/NOMINALS-CB.md
        // section 10). Ordinary CB then answers the query.
        if ground.worked_off().iter().any(|ci| {
            let c = &arena[ci as usize];
            c.body.is_empty() && c.head.len() > 1
        }) {
            return;
        }

        let mut direct_types: HashMap<Term, BTreeSet<Iri>> = HashMap::default();
        let mut equal: HashMap<Term, Vec<Term>> = HashMap::default();
        for ci in ground.worked_off().iter() {
            let clause = &arena[ci as usize];
            if !clause.body.is_empty() || clause.head.len() != 1 {
                continue;
            }
            match clause.head[0] {
                Lit::P(Pred::Concept { iri, t })
                    if is_individual(t)
                        && !self.sig.is_internal(iri)
                        && !self.sig.is_nothing_concept(iri) =>
                {
                    direct_types.entry(t).or_default().insert(iri);
                }
                Lit::Eq { s, t } if is_individual(s) && is_individual(t) => {
                    equal.entry(s).or_default().push(t);
                    equal.entry(t).or_default().push(s);
                }
                _ => {}
            }
        }

        let types_for = |individual: Term| {
            let mut types = BTreeSet::new();
            let mut seen: HashSet<_> = [individual].into_iter().collect();
            let mut todo = vec![individual];
            while let Some(o) = todo.pop() {
                if let Some(found) = direct_types.get(&o) {
                    types.extend(found.iter().copied());
                }
                if let Some(same) = equal.get(&o) {
                    for &other in same {
                        if seen.insert(other) {
                            todo.push(other);
                        }
                    }
                }
            }
            types
        };

        let mut completed = 0usize;
        for &query in queries {
            let Some(individuals) = self.nominal_enumerations.get(&query) else {
                continue;
            };
            let mut common: Option<BTreeSet<Iri>> = None;
            for &individual in individuals {
                let types = types_for(individual);
                common = Some(match common {
                    None => types,
                    Some(current) => current.intersection(&types).copied().collect(),
                });
            }
            // A certified enumeration is non-empty. The detector never emits an
            // empty individual list, but retain the guard so a malformed future
            // normal form falls back instead of asserting a vacuous answer.
            if let Some(common) = common {
                self.nominal_shortcuts.insert(query, common);
                completed += 1;
            }
        }
        if self.prof && completed != 0 {
            eprintln!(
                "KM_PROF nominal-label-cache completed_queries={completed} ground_clauses={}",
                ground.worked_off_len()
            );
        }
    }

    /// Filter a head literal vector: apply the Ineq rule (drop `t != t`),
    /// drop valid equations `t == t` (makes clause a tautology -> None), and
    /// drop owl:Nothing predicates.  Returns None if the clause is tautological.
    fn filter_head(&self, head: Vec<Lit>) -> Option<Vec<Lit>> {
        let mut out = Vec::new();
        for l in head {
            if l.is_valid_equation() {
                return None; // s == s in head -> tautology
            }
            if l.is_invalid_equation() {
                continue; // Ineq rule: drop t != t
            }
            if let Lit::P(p) = l {
                if self.sig.is_nothing_pred(&p) {
                    continue;
                }
            }
            out.push(l);
        }
        Some(out)
    }

    /// Redundancy-aware clause addition (Elim): skip if subsumed; remove clauses
    /// it subsumes; enqueue to todo. Returns true if added.
    fn add_clause(&mut self, id: usize, clause: ContextClause) -> bool {
        self.add_clause_with_rule(id, clause, None, None)
    }

    fn add_clause_with_rule(
        &mut self,
        id: usize,
        clause: ContextClause,
        rule_hint: Option<&'static str>,
        rule_evidence: Option<CbLiveRuleEvidence>,
    ) -> bool {
        if !self.prof_time {
            return self.add_clause_inner(id, clause, rule_hint, rule_evidence);
        }
        let t = std::time::Instant::now();
        let r = self.add_clause_inner(id, clause, rule_hint, rule_evidence);
        prof_add(&ADDCLAUSE_NS, t);
        r
    }

    fn add_clause_inner(
        &mut self,
        id: usize,
        clause: ContextClause,
        rule_hint: Option<&'static str>,
        rule_evidence: Option<CbLiveRuleEvidence>,
    ) -> bool {
        if clause.is_head_tautology() {
            return false;
        }
        let root = self.contexts[id].root;
        let d = root as usize;
        // Exact-duplicate check: the arena id is the canonical content key.
        // Reuse the hash lookup computes so a new clause is hashed only once.
        let prof_time = self.prof_time;
        let __t = prof_time.then(std::time::Instant::now);
        let (clause_hash, existing) = self.cc_lookup(root, &clause);
        if let Some(t) = __t {
            prof_add(&ADD_LOOKUP_NS, t);
        }
        if let Some(cid) = existing {
            if self.contexts[id].has_clause(cid) {
                return false;
            }
        }
        let nb = clause.body.len();
        let ctx = &self.contexts[id];
        // Forward subsumption: skip if some existing clause subsumes `clause`.
        let __t = prof_time.then(std::time::Instant::now);
        let fwd = ctx.fwd_subsumed(&self.cc_arena[d], &self.cc_sig[d], &clause, None);
        if let Some(t) = __t {
            prof_add(&ADD_FWDSUB_NS, t);
        }
        if fwd {
            return false;
        }
        // Back-subsumption: drop existing clauses that `clause` strengthens.
        {
            let __t = prof_time.then(std::time::Instant::now);
            let arena = &self.cc_arena[d];
            let sigs = &self.cc_sig[d];
            let ctx = &mut self.contexts[id];
            ctx.back_subsume(arena, sigs, &clause);
            if let Some(t) = __t {
                prof_add(&ADD_BACKSUB_NS, t);
            }
        }
        // Demand-driven ground-fact seeding (nominal mode): the first clause
        // mentioning an individual brings that individual's ground ontology
        // facts into this context (they are Hyper/Eq providers here). The
        // ground context is fully pre-seeded at creation.
        let mut new_needs: Vec<(Iri, Term)> = Vec::new();
        if self.demand_active() {
            let lits = clause.body.iter().map(|&p| Lit::P(p)).chain(clause.head.iter().copied());
            for l in lits {
                match l {
                    Lit::P(Pred::Role { iri, s, t }) => {
                        let found = if is_central(s) && is_individual(t) {
                            Some((true, t))
                        } else if is_individual(s) && is_central(t) {
                            Some((false, s))
                        } else {
                            None
                        };
                        if let Some((dir, o)) = found {
                            if self.contexts[id].demand_roles.insert((iri, dir, o)) {
                                if let Some(cs) = self.sig.role_label_readers.get(&iri) {
                                    for &(b, d) in cs {
                                        if d == dir {
                                            new_needs.push((b, o));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Lit::Eq { s, t } => {
                        // An equation on `o` can rewrite `B(o)` onto any term,
                        // so every label of `o` is needed (wildcard).
                        for o in [s, t] {
                            if is_individual(o) && self.contexts[id].demand_centre.insert(o) {
                                new_needs.push((DEMAND_ALL, o));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut new_inds: Vec<Term> = Vec::new();
        if !self.ont.ground_facts.is_empty() {
            let mut inds: Vec<Term> = Vec::new();
            for p in &clause.body {
                pred_inds(p, &mut inds);
            }
            for l in &clause.head {
                lit_inds(l, &mut inds);
            }
            let ctx = &mut self.contexts[id];
            for o in inds {
                if ctx.seeded_inds.insert(o) {
                    new_inds.push(o);
                }
            }
        }
        let __t = prof_time.then(std::time::Instant::now);
        let cid = match existing {
            Some(c) => c,
            None => self.intern_cc_known_new(root, clause, clause_hash),
        };
        let ctx = &mut self.contexts[id];
        // New to this context: it is not in the base (the `has_clause` gate
        // above rejected those), so it enters the delta layer.
        ctx.delta.clause_keys.insert(cid);
        ctx.delta.index_active_clause(&self.cc_arena[d], cid);
        if let Some(history) = self.certificate_history.as_mut() {
            history.push(CbLiveInsertionEvent {
                sequence: history.len(),
                context_index: id,
                root,
                clause_id: cid,
                origin_hint: "derived",
                origin_index: None,
                rule_hint,
                rule_evidence,
            });
        }
        if let Some(t) = __t {
            prof_add(&ADD_INDEX_NS, t);
        }
        // KM_TODO_UNITS_FIRST: prioritise empty-body (fact) clauses so the strong
        // subsumers are worked off first and prune the rest earlier. Pure work-off
        // ordering — saturation is confluent, so the fixpoint/output is unchanged.
        if self.todo_units_first && nb == 0 {
            ctx.todo.push_front(cid);
        } else {
            ctx.todo.push_back(cid);
        }
        for o in new_inds {
            if let Some(fis) = self.ont.ground_facts.get(&o) {
                for fi in fis.clone() {
                    self.seed_fact(id, fi);
                }
            }
        }
        for (b, o) in new_needs {
            self.demand_note(id, b, o);
        }
        true
    }

    /// Demand-driven offers are on: the default, until a retained insertion
    /// (which brings clauses the reader analysis has not seen).
    fn demand_active(&self) -> bool {
        rsucc_demand() && !self.demand_off && self.sig.individual_labels_every_edge
    }

    /// Context `id` needs the label `B(o)` (`DEMAND_ALL`: every label of `o`).
    /// Deliver the offers deferred for it and make every predecessor need it
    /// as well, so it is relayed only along the edges that lead to a reader
    /// (Lean `CBRSuccClosure.DemandView.needClosure`).
    fn demand_note(&mut self, id: usize, b: Iri, o: Term) {
        let mut work = vec![id];
        while let Some(c) = work.pop() {
            if self.contexts[c].demand_needs.contains(&(DEMAND_ALL, o))
                || !self.contexts[c].demand_needs.insert((b, o))
            {
                continue;
            }
            let keys: Vec<(Iri, Term)> = if b == DEMAND_ALL {
                self.contexts[c].demand_deferred.keys().filter(|k| k.1 == o).copied().collect()
            } else {
                vec![(b, o)]
            };
            for k in keys {
                if let Some(list) = self.contexts[c].demand_deferred.remove(&k) {
                    for (from, f, p) in list {
                        self.msgs.push_back(Msg::Succ { from: pack_msg_context(from), f, p, target: pack_msg_context(c) });
                    }
                }
            }
            let preds: Vec<usize> = self.contexts[c].predecessors.keys().map(|&(from, _)| from).collect();
            work.extend(preds);
        }
    }

    /// Saturate a single context (apply Hyper/Pred/Eq until todo is empty).
    fn saturate(&mut self, id: usize) {
        self.probe_retained_storage();
        if !self.prof_time {
            return self.saturate_inner(id);
        }
        let t = std::time::Instant::now();
        self.saturate_inner(id);
        prof_add(&SATURATE_NS, t);
    }

    fn probe_retained_storage(&mut self) {
        let Some(last) = self.storage_probe else { return };
        if last.elapsed() < std::time::Duration::from_secs(10) { return }
        self.storage_probe = Some(std::time::Instant::now());
        let mut active = 0usize;
        let mut pending = 0usize;
        let mut delta_slots = 0usize;
        let mut pred_seen = 0usize;
        let mut pred_postings = 0usize;
        for context in &self.contexts {
            active += context.delta.clause_keys.len();
            pending += context.todo.len();
            delta_slots += context.delta.worked_off.len();
            pred_seen += context.neighbor_pred_seen.len();
            pred_postings += context.neighbor_pred_body_index.values()
                .map(Vec::len).sum::<usize>();
        }
        let arena_atoms: usize = self.cc_arena.iter().flatten()
            .map(|clause| clause.body.len() + clause.head.len()).sum();
        eprintln!(
            "KM_STORAGE contexts={} arena_nonroot={} arena_root={} arena_atoms={} delta_active={} delta_worked_slots={} todo={} pred_interned={} pred_seen={} pred_postings={}",
            self.contexts.len(), self.cc_arena[0].len(), self.cc_arena[1].len(),
            arena_atoms, active, delta_slots, pending, self.pred_interned.len(),
            pred_seen, pred_postings,
        );
    }

    /// Diagnostic dump (`KM_PROF_DUMP_AT`): core, worked-off and todo clauses
    /// of context `id`, in the `KM_DUMP_WO` notation.
    fn dump_context_clauses(&self, id: usize) {
        let fmt_t = |t: Term| -> String {
            if t == X {
                "x".to_string()
            } else if t == Y {
                "y".to_string()
            } else if is_neighbour(t) {
                format!("z{}", Y - t)
            } else {
                format!("f{}(x)", t)
            }
        };
        let fmt_p = |p: &Pred| -> String {
            match *p {
                Pred::Concept { iri, t } => {
                    format!("{}({})", self.sig.concept_names[iri as usize], fmt_t(t))
                }
                Pred::Role { iri, s, t } => format!(
                    "{}({},{})",
                    self.sig.role_names[iri as usize],
                    fmt_t(s),
                    fmt_t(t)
                ),
            }
        };
        let fmt_l = |l: &Lit| -> String {
            match *l {
                Lit::P(p) => fmt_p(&p),
                Lit::Eq { s, t } => format!("{}={}", fmt_t(s), fmt_t(t)),
                Lit::Ineq { s, t } => format!("{}!={}", fmt_t(s), fmt_t(t)),
            }
        };
        let ctx = &self.contexts[id];
        let core: Vec<String> = ctx.core.iter().map(&fmt_p).collect();
        eprintln!(
            "== KM_PROF_DUMP ctx {} root={} core=[{}] wo={} todo={}",
            ctx.id,
            ctx.root,
            core.join(", "),
            ctx.worked_off_len(),
            ctx.todo.len()
        );
        let arena = &self.cc_arena[ctx.root as usize];
        let show = |tag: &str, ci: u32| {
            let c = &arena[ci as usize];
            let b: Vec<String> = c.body.iter().map(&fmt_p).collect();
            let h: Vec<String> = c.head.iter().map(&fmt_l).collect();
            eprintln!(
                "   {} {} -> {}",
                tag,
                if b.is_empty() { "T".to_string() } else { b.join(" & ") },
                if h.is_empty() { "F".to_string() } else { h.join(" | ") }
            );
        };
        for ci in ctx.worked_off().iter() {
            show("wo", ci);
        }
        for &ci in ctx.todo.iter() {
            show("todo", ci);
        }
    }

    fn saturate_inner(&mut self, id: usize) {
        self.stat_saturate += 1;
        let trace_sat = self.trace_sat;
        let prof = self.prof;
        let (
            mut iters,
            mut subsumed,
            mut nhyper,
            mut npred,
            mut neqp,
            mut neqe,
            mut nfact,
            mut nadded,
        ) = (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
        let d = self.contexts[id].root as usize;
        loop {
            self.probe_retained_storage();
            if self.cancel_requested() {
                // Abandoned run: its answer is never read.
                self.contexts[id].todo.clear();
                break;
            }
            let cid = match self.contexts[id].todo.pop_front() {
                Some(c) => c,
                None => break,
            };
            // Transient working copy (the arena entry is shared across contexts
            // and rule code needs it while `self` is mutated).
            let clause = self.cc_arena[d][cid as usize].clone();
            if prof {
                iters += 1;
                if iters == prof_dump_at() {
                    self.dump_context_clauses(id);
                }
                if iters % prof_every() == 0 {
                    let ctx = &self.contexts[id];
                    eprintln!(
                        "KM_PROF ctx={} iters={} subsumed_at_workoff={} added={} todo={} wo={} | hyper_out={} pred_out={} eq_pred_out={} eq_eqn_out={} factor_out={} | backsub_unindex_events={} reindex_avoided={}",
                        id, iters, subsumed, nadded, ctx.todo.len(), ctx.worked_off_len(),
                        nhyper, npred, neqp, neqe, nfact,
                        BACKSUB_UNINDEX_EVENTS.with(|c| c.get()),
                        BACKSUB_REINDEX_AVOIDED.with(|c| c.get())
                    );
                    if self.prof_time {
                        let ms = |cell: &'static std::thread::LocalKey<std::cell::Cell<u64>>| {
                            cell.with(|value| value.get()) as f64 / 1e6
                        };
                        eprintln!(
                            "KM_PROF[time-ms] subsume={:.1} hyper={:.1} pred_local={:.1} add_clause={:.1}",
                            ms(&SUBSUME_NS),
                            ms(&HYPER_NS),
                            ms(&PREDLOCAL_NS),
                            ms(&ADDCLAUSE_NS),
                        );
                    }
                }
            }
            // Re-check forward subsumption at work-off time: a clause that was
            // not subsumed when enqueued may since have been subsumed by a
            // newly added strengthening.  Skipping it here -- before it fires
            // its rules -- prevents a
            // redundant clause from spawning a cascade of further redundant
            // consequences.  Sound (a subsumed clause is entailed by its
            // subsumer, so dropping it preserves completeness).
            {
                let ctx = &self.contexts[id];
                let __t_sub = self.prof_time.then(std::time::Instant::now);
                let is_sub =
                    ctx.fwd_subsumed(&self.cc_arena[d], &self.cc_sig[d], &clause, Some(cid));
                if let Some(t) = __t_sub {
                    prof_add(&SUBSUME_NS, t);
                }
                if is_sub {
                    let ctx = &mut self.contexts[id];
                    ctx.deactivate_pending(&self.cc_arena[d], cid);
                    if prof {
                        subsumed += 1;
                    }
                    continue;
                }
            }
            let root = self.contexts[id].root;
            // Fire rules per maximal head literal.
            let max_head: Vec<Lit> = clause.max_head().collect();
            for max in &max_head {
                match max {
                    Lit::P(p) => {
                        // Hyper fires on every maximal head predicate; the
                        // candidate ontology clauses are those with a body atom
                        // (central or neighbour) that can unify with `p`.
                        let results = self.hyper_with_evidence(id, cid, &clause, *p, root);
                        if prof {
                            nhyper += results.len() as u64;
                        }
                        for (r, evidence) in results {
                            if self.add_clause_with_rule(id, r, Some("hyper"), evidence) && prof {
                                nadded += 1;
                            }
                        }
                        if is_function(p.max_term()) {
                            let results = self.pred_local(id, &clause, *p, root);
                            if prof {
                                npred += results.len() as u64;
                            }
                            for r in results {
                                let evidence = self.pred_local_rule_evidence(id, cid, *p, &r, root);
                                if self.add_clause_with_rule(id, r, Some("pred-local"), evidence)
                                    && prof
                                {
                                    nadded += 1;
                                }
                            }
                            if self.equality {
                                let __t = self.prof_time.then(std::time::Instant::now);
                                let results = self.eq_from_pred(id, cid, &clause, *max, root);
                                if let Some(t) = __t {
                                    prof_add(&EQRULE_NS, t);
                                }
                                if prof {
                                    neqp += results.len() as u64;
                                }
                                for (r, evidence) in results {
                                    if self.add_clause_with_rule(id, r, Some("eq"), Some(evidence))
                                        && prof
                                    {
                                        nadded += 1;
                                    }
                                }
                            }
                        } else if p.is_ground()
                            || (self.sig.rsucc && matches!(*p, Pred::Concept { t: X, .. }))
                        {
                            // Predecessor labels also occur in received Pred bodies.
                            // A new maximal central concept must re-fire those joins.
                            // Join via the Pred pipeline (nominal calculus): a
                            // ground maximal head atom resolves the verbatim-
                            // copied ground body atoms (C_i) of neighbour pred
                            // clauses, which the function-term refire above
                            // never revisits.
                            let results = self.pred_local(id, &clause, *p, root);
                            if prof {
                                npred += results.len() as u64;
                            }
                            for r in results {
                                let evidence = self.pred_local_rule_evidence(id, cid, *p, &r, root);
                                if self.add_clause_with_rule(id, r, Some("pred-local"), evidence)
                                    && prof
                                {
                                    nadded += 1;
                                }
                            }
                            if self.equality {
                                let __t = self.prof_time.then(std::time::Instant::now);
                                let results = self.eq_from_pred(id, cid, &clause, *max, root);
                                if let Some(t) = __t {
                                    prof_add(&EQRULE_NS, t);
                                }
                                if prof {
                                    neqp += results.len() as u64;
                                }
                                for (r, evidence) in results {
                                    if self.add_clause_with_rule(id, r, Some("eq"), Some(evidence))
                                        && prof
                                    {
                                        nadded += 1;
                                    }
                                }
                            }
                        }
                    }
                    Lit::Eq { .. } if self.equality => {
                        // This equality is the paramodulation source: rewrite
                        // matching literals of worked-off clauses.
                        let __t = self.prof_time.then(std::time::Instant::now);
                        let results = self.eq_from_equation(id, cid, &clause, *max, root);
                        if let Some(t) = __t {
                            prof_add(&EQRULE_NS, t);
                        }
                        if prof {
                            neqe += results.len() as u64;
                        }
                        for (r, evidence) in results {
                            if self.add_clause_with_rule(id, r, Some("eq"), Some(evidence)) && prof
                            {
                                nadded += 1;
                            }
                        }
                    }
                    Lit::Ineq { .. } if self.equality => {
                        // This inequality is a paramodulation target: rewrite it
                        // with worked-off equalities (the reverse direction, so
                        // the equality/inequality clash is found regardless of
                        // derivation order).
                        let __t = self.prof_time.then(std::time::Instant::now);
                        let results = self.eq_from_pred(id, cid, &clause, *max, root);
                        if let Some(t) = __t {
                            prof_add(&EQRULE_NS, t);
                        }
                        if prof {
                            neqp += results.len() as u64;
                        }
                        for (r, evidence) in results {
                            if self.add_clause_with_rule(id, r, Some("eq"), Some(evidence)) && prof
                            {
                                nadded += 1;
                            }
                        }
                    }
                    _ => {}
                }
            }
            // Factor rule: applies to clauses with two head equalities sharing a side.
            if self.equality
                && clause
                    .head
                    .iter()
                    .filter(|l| matches!(l, Lit::Eq { .. }))
                    .count()
                    >= 2
            {
                let __t = self.prof_time.then(std::time::Instant::now);
                let results = self.factor_with_evidence(cid, &clause, root);
                if let Some(t) = __t {
                    prof_add(&EQRULE_NS, t);
                }
                if prof {
                    nfact += results.len() as u64;
                }
                for (r, evidence) in results {
                    if self.add_clause_with_rule(id, r, Some("factor"), Some(evidence)) && prof {
                        nadded += 1;
                    }
                }
            }
            // Join rule (nominal calculus): in-context resolution on ground
            // atoms; no-op (empty indexes) without individuals.
            {
                let results = self.join_with_evidence(id, cid, &clause, root);
                for (r, evidence) in results {
                    if self.add_clause_with_rule(id, r, Some("join"), Some(evidence)) && prof {
                        nadded += 1;
                    }
                }
            }
            // Feed the semi-naive propagation pools (append-only).  Pred-eligible:
            // function-free head of predicates plus (nominal mode) the Pr
            // equality forms `x ≈ o` / `y ≈ o` / `o ≈ o'` (canonical
            // `Eq{o, ·}` — individuals sit above x and y in the term order)
            // and the predecessor merge `x ≈ y`; other equalities stay local.
            // Succ-eligible: some
            // maximal head predicate is on a function term (succ-trigger
            // candidate) or is an Su^r ground form (r-Succ candidate).
            let pred_eligible = pred_pool_eligible(&clause);
            let succ_eligible = clause
                .max_head_predicates()
                .any(|(p, _)| is_function(p.max_term()) || root_succ_form(&p).is_some());
            // r-Succ: a maximal head CENTRAL concept is offered to successors
            // as an edge-conditioned neighbour hypothesis (see `rsucc_pool`).
            let rsucc_eligible = rsucc_pool_eligible(&self.sig, &clause, self.ground_ctx == Some(id));
            {
                let arena = &self.cc_arena[d];
                let ctx = &mut self.contexts[id];
                if pred_eligible {
                    ctx.delta.pred_pool.push(cid);
                }
                if succ_eligible {
                    ctx.delta.succ_pool.push(cid);
                }
                if rsucc_eligible {
                    ctx.rsucc_pool.push(cid);
                }
                ctx.delta.worked_off.push(cid);
                ctx.delta.index_clause(arena, cid);
                ctx.dirty = true;
            }
            // KM_EARLY_UNSAT: the empty clause (⊥) subsumes every other clause, so
            // once it is worked off the remaining todo is redundant. It is already
            // pred-eligible (empty head), so propagate still pushes the
            // contradiction back. Sound: dropping subsumed clauses preserves
            // completeness; the unsat verdict / pushback is retained.
            if clause.body.is_empty()
                && clause.head.is_empty()
                && (self.ground_ctx == Some(id)
                    || (self.contexts[id].root && self.contexts[id].core.is_empty()))
            {
                self.global_refutation = true;
            }
            if self.early_unsat && clause.body.is_empty() && clause.head.is_empty() {
                self.contexts[id].todo.clear();
                break;
            }
            if trace_sat {
                let c = &self.contexts[id];
                let arena = &self.cc_arena[d];
                let wl = c.worked_off_len();
                if wl % 10000 == 0 {
                    let maxb = c
                        .worked_off()
                        .iter()
                        .map(|ci| arena[ci as usize].body.len())
                        .max()
                        .unwrap_or(0);
                    let maxh = c
                        .worked_off()
                        .iter()
                        .map(|ci| arena[ci as usize].head.len())
                        .max()
                        .unwrap_or(0);
                    let nctx = self.contexts.len();
                    eprintln!(
                        "KM_SAT ctx={} root={} core_len={} todo={} wo={} max_body={} max_head={} ncontexts={} hyper={}",
                        id, c.root, c.core.len(), c.todo.len(), wl,
                        maxb, maxh, nctx, HYPER_CALLS.with(|x| x.get())
                    );
                }
            }
        }
    }

    /// Hyper rule.  `side` is the just-popped clause; `max` one of its maximal
    /// head predicates.
    #[cfg(test)]
    fn hyper(&self, id: usize, side: &ContextClause, max: Pred, root: bool) -> Vec<ContextClause> {
        let started = self.prof_time.then(std::time::Instant::now);
        let results = self.hyper_results(id, None, side, max, root);
        if let Some(started) = started {
            prof_add(&HYPER_NS, started);
        }
        results.into_iter().map(|(clause, _)| clause).collect()
    }

    fn hyper_with_evidence(
        &self,
        id: usize,
        side_id: u32,
        side: &ContextClause,
        max: Pred,
        root: bool,
    ) -> Vec<(ContextClause, Option<CbLiveRuleEvidence>)> {
        if !self.prof_time {
            return self.hyper_results(id, Some(side_id), side, max, root);
        }
        let t = std::time::Instant::now();
        let r = self.hyper_results(id, Some(side_id), side, max, root);
        prof_add(&HYPER_NS, t);
        r
    }

    fn hyper_results(
        &self,
        id: usize,
        side_id: Option<u32>,
        side: &ContextClause,
        max: Pred,
        root: bool,
    ) -> Vec<(ContextClause, Option<CbLiveRuleEvidence>)> {
        HYPER_CALLS.with(|c| c.set(c.get() + 1));
        let mut out = Vec::new();
        let ctx = &self.contexts[id];
        let arena = &self.cc_arena[root as usize];
        let role_candidates;
        let ontology_candidates: &[usize] = if let Pred::Role { iri, s, t } = max {
            role_candidates = {
                let mut candidates = self.ont.clauses_cand(&max).to_vec();
                // A guarded `C(y) ∧ R(x,y)` clause can unify with this side
                // only when the central source x has an admissible image. Its
                // second premise must be a maximal C(t) predicate already in
                // the context (plus the current side in the nominal ground
                // context, matching the existing S_v ∪ {C} semantics).
                if is_central(s) || is_individual(s) {
                    let mut concepts = Vec::new();
                    for cid in ctx.max_head_term(t).iter() {
                        for (predicate, _) in arena[cid as usize].max_head_predicates() {
                            if let Pred::Concept {
                                iri: concept,
                                t: concept_term,
                            } = predicate
                            {
                                if concept_term == t {
                                    concepts.push(concept);
                                }
                            }
                        }
                    }
                    if self.ground_ctx == Some(id) {
                        for (predicate, _) in side.max_head_predicates() {
                            if let Pred::Concept {
                                iri: concept,
                                t: concept_term,
                            } = predicate
                            {
                                if concept_term == t {
                                    concepts.push(concept);
                                }
                            }
                        }
                    }
                    concepts.sort_unstable();
                    concepts.dedup();
                    if let Some(guarded) = self.ont.role_target_concept_body.get(&iri) {
                        for concept in concepts {
                            let start = guarded.partition_point(|&(c, _)| c < concept);
                            let end = guarded.partition_point(|&(c, _)| c <= concept);
                            candidates.extend(guarded[start..end].iter().map(|&(_, oci)| oci));
                        }
                    }
                }
                candidates.sort_unstable();
                candidates.dedup();
                candidates
            };
            &role_candidates
        } else {
            self.ont.clauses_cand(&max)
        };
        // Read the narrowing state once per Hyper call, not per candidate
        // clause (a thread-local probe in the hottest loop of saturation).
        let narrow = hyper_narrow();
        for &oci in ontology_candidates {
            let oc = &self.ont.clauses[oci];
            let n = oc.body.len();
            // Pin `max` at EVERY body position it unifies with, not only the
            // first: the instance that needs `max` at a later position (e.g.
            // `C(y1)` in `C(y0) ∧ C(y1) ∧ p(x,y0) ∧ q(x,y1) → y0 ≈ y1` with
            // `C(f)` for the q-successor `f`) is otherwise found only when
            // the other premise arrives later; if it was there first, the
            // resolvent was lost (s35_probes/l1: `A ⊑ ⊥` missed).
            let side_positions: SmallVec<[usize; 4]> =
                (0..n).filter(|&i| can_unify(&oc.body[i], &max)).collect();
            for side_pos in side_positions {
                // Pin the triggering maximal predicate as Sequoia's side
                // condition before looking up the other body atoms. Saturation
                // invokes Hyper once for every maximal predicate, so allowing all
                // of the side clause's other maxima here only re-enumerates the
                // same resolvents. The early binding also enables exact and
                // one-endpoint postings in the nominal ground context.
                let mut sigma = CentralSubst::new(self.ground_ctx == Some(id));
                if !unify(&mut sigma, &oc.body[side_pos], &max) {
                    continue;
                }
                // candidate (matched max-head-predicate) lists per body position
                let mut candidates: Vec<Vec<(usize, Pred)>> = Vec::with_capacity(n);
                let mut ok = true;
                for i in 0..n {
                    if i == side_pos {
                        candidates.push(vec![(usize::MAX, max)]);
                    } else {
                        let mut v = Vec::new();
                        let wanted = oc.body[i].apply(&|term| sigma.apply(term));
                        let (cand, exact) = match (oc.body[i], wanted) {
                            (Pred::Concept { t, .. }, wanted) if hyper_term_determined(t, &sigma) => {
                                (ctx.max_head_pred(wanted), true)
                            }
                            (
                                Pred::Role { s, t, .. },
                                wanted @ Pred::Role {
                                    iri,
                                    s: wanted_s,
                                    t: wanted_t,
                                },
                            ) => {
                                let source_fixed = hyper_term_determined(s, &sigma);
                                let target_fixed = hyper_term_determined(t, &sigma);
                                if source_fixed && target_fixed {
                                    (ctx.max_head_pred(wanted), true)
                                } else if source_fixed && (is_individual(wanted_s) || is_comp(wanted_s))
                                {
                                    (ctx.ground_role_source((iri, wanted_s)), false)
                                } else if target_fixed && (is_individual(wanted_t) || is_comp(wanted_t))
                                {
                                    (ctx.ground_role_target((iri, wanted_t)), false)
                                } else {
                                    (ctx.head_role(iri), false)
                                }
                            }
                            (Pred::Concept { iri, .. }, _) => (ctx.head_concept(iri), false),
                            (Pred::Role { iri, .. }, _) => (ctx.head_role(iri), false),
                        };
                        // Ground context: the side clause is also a candidate at
                        // non-side positions (given-clause semantics, S_v ∪ {C}).
                        // Elsewhere this self-pairing is provably redundant — two
                        // distinct max heads yield a resolvent the side clause
                        // subsumes, the same head twice instantiates a head
                        // equality to a tautology — but in the ground context the
                        // same-head pair `S(o,y), S(o,y)` instantiates `z_i ≈ z_j`
                        // to `y ≈ y`, the Nom-rule trigger, which must fire.
                        // Place the side clause first in the ground context so the
                        // pure `y ≈ y` firing (with empty residual head) establishes
                        // its `NomCover` before composite `f(o')` candidates with
                        // weaker sort/residual heads.
                        if self.ground_ctx == Some(id) {
                            for (p, _) in side.max_head_predicates() {
                                let mark = sigma.mark();
                                if unify(&mut sigma, &oc.body[i], &p) {
                                    v.push((usize::MAX, p));
                                }
                                sigma.rollback(mark);
                            }
                        }
                        for ci in cand.iter() {
                            if exact {
                                v.push((ci as usize, wanted));
                            } else {
                                for (p, _) in arena[ci as usize].max_head_predicates() {
                                    // Probe compatibility with the side binding
                                    // via the append-only trail rather than a
                                    // clone: `add` only appends, so rolling back
                                    // to `mark` leaves `sigma` in its exact
                                    // pre-probe (side-bound) state for the next
                                    // candidate.
                                    let mark = sigma.mark();
                                    if unify(&mut sigma, &oc.body[i], &p) {
                                        v.push((ci as usize, p));
                                    }
                                    sigma.rollback(mark);
                                }
                            }
                        }
                        if self.ground_ctx != Some(id) {
                            // Outside the ground context the side clause is
                            // still a premise for a second body position when the
                            // SAME maximal predicate `max` matches it: Sequoia's
                            // given-clause loop pairs the side clause with itself.
                            // Distinct maxima of the side clause only rebuild the
                            // side clause, but one head used twice drops it once
                            // from the resolvent, which the side clause does not
                            // subsume: `→ r(x,x)` with `r(x,z) ∧ r(z,x) → ⊥`
                            // (asymmetry) must yield `→ ⊥`. Without this the
                            // self-loop instance of a two-atom body was lost.
                            let mark = sigma.mark();
                            if unify(&mut sigma, &oc.body[i], &max) {
                                v.push((usize::MAX, max));
                            }
                            sigma.rollback(mark);
                        }
                        if v.is_empty() {
                            ok = false;
                            break;
                        }
                        candidates.push(v);
                    }
                }
                if !ok {
                    continue;
                }
                let widths: SmallVec<[usize; 8]> = candidates.iter().map(Vec::len).collect();
                let product = widths
                    .iter()
                    .fold(1u128, |acc, &width| acc.saturating_mul(width as u128));
                // Exact semijoin reduction of the independently built postings (see
                // the module block above `reduce_hyper_candidates`).  Gated on the
                // raw product only as a cost heuristic: the narrowed lists are
                // subsequences of the raw ones and every dropped candidate is in no
                // unifiable combination, so running or skipping this changes
                // nothing about what the join emits.
                if narrow
                    && n >= 2
                    && product >= HYPER_REDUCE_MIN_PRODUCT
                    && !reduce_hyper_candidates(oc, &mut candidates, &sigma)
                {
                    continue;
                }
                if let Some(threshold) = hyper_product_trace_threshold() {
                    if product >= threshold {
                        let narrowed_widths: SmallVec<[usize; 8]> =
                            candidates.iter().map(Vec::len).collect();
                        let narrowed_product = narrowed_widths
                            .iter()
                            .fold(1u128, |acc, &width| acc.saturating_mul(width as u128));
                        eprintln!(
                            "KM_HYPER_PRODUCT ctx={} oci={} max={:?} side=({},{}) \
                             widths={:?} product={} narrowed_widths={:?} narrowed_product={} \
                             body={:?} head={:?}",
                            id,
                            oci,
                            max,
                            side.body.len(),
                            side.head.len(),
                            widths,
                            product,
                            narrowed_widths,
                            narrowed_product,
                            oc.body,
                            oc.head,
                        );
                    }
                }
                // Enumerate the unifiable combinations by a backtracking *join* rather
                // than the full cartesian product: extend the central substitution one
                // body position at a time, and at each position only descend into the
                // candidates whose match is consistent with the bindings already made
                // (shared neighbour variables, e.g. `y` in `R(x,y) ∧ C(y)`).  This
                // yields exactly the same set of resolvents as iterating the product
                // and filtering by `unify` -- the failed combinations were precisely
                // those skipped here -- but never materialises the doomed branches,
                // which on number restrictions (`R(x,y1) ∧ C(y1) ∧ R(x,y2) ∧ C(y2)`)
                // is the difference between `(#successors)^k` and the number of
                // genuinely unifiable tuples.  Positions are visited fewest-candidates
                // first so the most constraining atoms bind earliest.
                //
                // The order is keyed on the RAW widths, deliberately not on the
                // narrowed ones: with the position order fixed and every narrowed
                // list a subsequence of its raw list, the join descends through the
                // identical leaves in the identical sequence as the generic join,
                // so `out` is emitted element-for-element the same.  (Re-keying on
                // the narrowed widths would only permute a join whose branching is
                // already down to the genuine witnesses.)
                let mut order: Vec<usize> = (0..n).collect();
                order.sort_by_key(|&i| widths[i]);
                let mut chosen = vec![0usize; n];
                let mut determined = DeterminedIndex::new(narrow);
                // side-position variables are exempt from symmetric-group pruning
                let exempt: Vec<Term> = if oc.sym_groups.is_empty() {
                    Vec::new()
                } else {
                    match oc.body[side_pos] {
                        Pred::Concept { t, .. } => vec![t],
                        Pred::Role { s, t, .. } => vec![s, t],
                    }
                };
                self.hyper_join(
                    id,
                    side_id,
                    oci,
                    side,
                    oc,
                    &candidates,
                    &order,
                    0,
                    &mut sigma,
                    &exempt,
                    &mut chosen,
                    root,
                    &mut determined,
                    &mut out,
                );
            }
        }
        out
    }

    /// Recursive backtracking enumeration helper for `hyper` (see its comment).
    /// `order[depth]` is the body position bound at this level; `chosen[pos]` is
    /// the index into `candidates[pos]` selected for the resolvent build.
    #[allow(clippy::too_many_arguments)]
    fn hyper_join(
        &self,
        id: usize,
        side_id: Option<u32>,
        ontology_index: usize,
        side: &ContextClause,
        oc: &OntologyClause,
        candidates: &[Vec<(usize, Pred)>],
        order: &[usize],
        depth: usize,
        sigma: &mut CentralSubst,
        exempt: &[Term],
        chosen: &mut Vec<usize>,
        root: bool,
        determined: &mut DeterminedIndex,
        out: &mut Vec<(ContextClause, Option<CbLiveRuleEvidence>)>,
    ) {
        if depth == order.len() {
            if let Some(c) =
                self.build_hyper_resolvent(id, side, oc, sigma, candidates, chosen, root)
            {
                // Ordinary runs do not retain certificate history. Constructing
                // several owned provenance vectors for every prospective
                // resolvent only to discard them adds allocations to nominal joins.
                // The resolvent and enumeration order are identical; certified
                // runs retain the exact same evidence as before.
                let evidence = self.certificate_history.as_ref().map(|_| {
                    let context_clause_ids = candidates
                        .iter()
                        .enumerate()
                        .map(|(position, choices)| {
                            let selected = choices[chosen[position]].0;
                            if selected == usize::MAX {
                                side_id.unwrap_or(u32::MAX)
                            } else {
                                selected as u32
                            }
                        })
                        .collect();
                    let matched_predicates = candidates
                        .iter()
                        .enumerate()
                        .map(|(position, choices)| choices[chosen[position]].1.into())
                        .collect();
                    let substitution = sigma
                        .map
                        .iter()
                        .map(|&(variable_id, value)| CbLiveSubstitution { variable_id, value })
                        .collect();
                    let instantiated_source = CbLiveClause {
                        body: oc
                            .body
                            .iter()
                            .map(|predicate| {
                                CbLiveLit::from(predicate.apply(&|term| sigma.apply(term)))
                            })
                            .collect(),
                        head: oc
                            .head
                            .iter()
                            .map(|literal| {
                                CbLiveLit::from(literal.apply(&|term| sigma.apply(term)))
                            })
                            .collect(),
                    };
                    CbLiveRuleEvidence::Hyper {
                        ontology_index,
                        instantiated_source,
                        context_clause_ids,
                        matched_predicates,
                        substitution,
                    }
                });
                out.push((c, evidence));
            }
            return;
        }
        let pos = order[depth];
        // Fast path: the premises bound so far already determine every term of
        // this body atom, so `unify` can succeed only on the one instantiated
        // predicate and binds nothing new.  Look those candidates up instead of
        // rescanning (and re-unifying) the whole posting — the difference
        // between O(posting) and O(matches) per visit of this level, which on
        // the cardinality shape is paid once per partial filler assignment.
        //
        // Exactly the candidates the generic scan accepts, in the same order
        // (`DeterminedIndex::hits` keeps candidate-list order), and the shared
        // substitution is extended by the same single `unify` call — done once
        // here because every hit carries the identical predicate — so both the
        // resolvents and their sequence are unchanged.
        if determined.enabled {
            if let Some(wanted) = hyper_determined_instance(&oc.body[pos], sigma) {
                let mut hits: SmallVec<[u32; 4]> = SmallVec::new();
                determined.hits(pos, candidates, &wanted, &mut hits);
                if hits.is_empty() {
                    return;
                }
                let mark = sigma.mark();
                if unify(sigma, &oc.body[pos], &wanted)
                    && (oc.sym_groups.is_empty() || sym_groups_ok(oc, exempt, sigma))
                {
                    for &j in &hits {
                        chosen[pos] = j as usize;
                        self.hyper_join(
                            id,
                            side_id,
                            ontology_index,
                            side,
                            oc,
                            candidates,
                            order,
                            depth + 1,
                            sigma,
                            exempt,
                            chosen,
                            root,
                            determined,
                            out,
                        );
                    }
                }
                sigma.rollback(mark);
                return;
            }
        }
        for (j, &(_ci, p)) in candidates[pos].iter().enumerate() {
            // Extend the shared substitution in place and undo it on backtrack
            // via the append-only trail, instead of cloning `sigma` per
            // candidate.  `mark`/`rollback` restore the exact prior bindings, so
            // the resolvent built at every leaf — and their enumeration order —
            // is identical to the clone-per-candidate join.
            let mark = sigma.mark();
            if unify(sigma, &oc.body[pos], &p)
                && (oc.sym_groups.is_empty() || sym_groups_ok(oc, exempt, sigma))
            {
                chosen[pos] = j;
                self.hyper_join(
                    id,
                    side_id,
                    ontology_index,
                    side,
                    oc,
                    candidates,
                    order,
                    depth + 1,
                    sigma,
                    exempt,
                    chosen,
                    root,
                    determined,
                    out,
                );
            }
            sigma.rollback(mark);
        }
    }

    /// Allocate or retrieve the disjoint witness block for one exact Nom
    /// firing. `None` marks the whole run truncated when the configured budget
    /// or tagged-individual range cannot hold the complete block.
    fn nom_terms(&self, key: NomFiringKey, width: usize) -> Option<Vec<Term>> {
        if let Some(terms) = self.nom_table.borrow().get(&key) {
            return Some(terms.clone());
        }
        let allocated = self.nom_allocated.get();
        let next = self.nom_next.get();
        let width_i32 = i32::try_from(width).ok();
        // Fresh nominals also appear inside packed `f(o)` terms, so the block
        // must fit the active composite individual field as well as the
        // individual id range; otherwise the run is marked truncated instead
        // of overflowing the packing.
        let composite_limit =
            crate::calc::comp_individual_capacity(crate::calc::active_comp_fn_bits()) as i64;
        let range_ok = width_i32
            .and_then(|count| next.checked_add(count))
            .is_some_and(|end| end <= (FTERM_BASE - X) as i32 && i64::from(end) <= composite_limit);
        if allocated.saturating_add(width) > self.nom_budget || !range_ok {
            if !self.nom_truncated.replace(true) {
                eprintln!(
                    "WARNING: kobayashi-marust additional-nominal budget ({}) exhausted; \
                     further Nom conclusions dropped — classification may be incomplete.",
                    self.nom_budget
                );
            }
            return None;
        }
        let terms: Vec<Term> = (0..width)
            .map(|offset| ind_term(next + offset as i32))
            .collect();
        self.nom_next.set(next + width as i32);
        self.nom_allocated.set(allocated + width);
        self.nom_table.borrow_mut().insert(key, terms.clone());
        Some(terms)
    }

    /// Allocate or reuse a nominal witness block, sharing an existing block
    /// when a prior firing in the same context already covers a subset of
    /// `(body, kept_head)` (`Nominals.nom_shared_cover_sound`).
    fn nom_terms_covered(
        &self,
        key: NomFiringKey,
        width: usize,
        body: &[Pred],
        kept_head: &[Lit],
    ) -> Option<Vec<Term>> {
        if let Some(terms) = self.nom_table.borrow().get(&key) {
            return Some(terms.clone());
        }
        if let Some(cover) = self.nom_covers.borrow().iter().find(|cover| {
            cover.context == key.context
                && subset_pred(&cover.body, body)
                && subset_lit(&cover.kept_head, kept_head)
        }) {
            return Some(cover.terms.clone());
        }
        let terms = self.nom_terms(key.clone(), width)?;
        self.nom_covers.borrow_mut().push(NomCover {
            context: key.context,
            body: body.to_vec(),
            kept_head: kept_head.to_vec(),
            terms: terms.clone(),
        });
        Some(terms)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_hyper_resolvent(
        &self,
        id: usize,
        side: &ContextClause,
        oc: &OntologyClause,
        sigma: &CentralSubst,
        candidates: &[Vec<(usize, Pred)>],
        idxs: &[usize],
        root: bool,
    ) -> Option<ContextClause> {
        // Nom rule (arXiv:1805.01396 Table 3): in the ground context with
        // σ(x) = o, head a-equalities instantiating to `y ≈ y` or `y ≈ f(o')`
        // constrain the *unnamed predecessors* of o (the premise clauses come
        // from different r-Succ senders).  Dropping `y ≈ y` as a tautology —
        // the pre-nominal behaviour — loses exactly that constraint; instead
        // the whole group is replaced by `⋁_{k=1}^K y ≈ o'_{ρ·S^k}` over fresh
        // additional nominals, where S is the role of a matched `S(o,y)` /
        // `S(y,o)` premise atom.  Only fires when nominals, inverse roles and
        // number restrictions interact; inert otherwise.
        let ground_o = if self.ground_ctx == Some(id) {
            sigma.get(X).filter(|t| is_individual(*t))
        } else {
            None
        };
        let subst = |t: Term| sigma.apply(t);
        // head: ontology head substituted, filtered
        let mut head: Vec<Lit> = Vec::new();
        let mut nom_pending = false;
        let mut has_yy = false;
        // Distinct `f(o')` right-hand terms among the replaced `y ≈ f(o')`
        // literals (K''): an anonymous predecessor may be pinned to any of
        // those values, and each needs its own additional nominal to cover
        // it.  The Table-3 statement uses K disjuncts and its soundness proof
        // K' = max(K, K''); the bound with a direct pigeonhole proof (any
        // n_y distinct candidates outside the pinned values violate the
        // counting clause, so |candidates| ≤ (n_y − 1) + K'' ≤ K + K'') is
        // the SUM, which is what the Lean certification proves (`nom_cover`
        // in `Nominals.lean`).  When `!has_yy` (`n_y = 1`, `n = 0` in
        // `nom_cover`), the repeat slot count is 0 and `k_eff = K''`.
        let mut nom_rhs: Vec<Term> = Vec::new();
        for l in &oc.head {
            let ls = l.apply(&subst);
            if ground_o.is_some() {
                if let Lit::Eq { s, t } = ls {
                    if (s == Y && t == Y) || (is_comp(s) && t == Y) {
                        nom_pending = true;
                        if s == Y && t == Y {
                            has_yy = true;
                        } else if is_comp(s) && !nom_rhs.contains(&s) {
                            nom_rhs.push(s);
                        }
                        continue;
                    }
                }
            }
            if ls.is_valid_equation() {
                return None;
            }
            if ls.is_invalid_equation() {
                continue;
            }
            if let Lit::P(p) = ls {
                if self.sig.is_nothing_pred(&p) {
                    continue;
                }
            }
            head.push(ls);
        }
        // plus each candidate clause's head minus the matched predicate
        let arena = &self.cc_arena[root as usize];
        // Direction B unit-propagation mode (`branch_ordered`): suppress a
        // resolvent that combines TWO OR MORE derived disjunctions (premise
        // clauses with a multi-literal head). That fact×fact resolution is the
        // multiplication that blows up the per-branch closure. With exhaustive
        // splitting the missing consequence is recovered by splitting one of the
        // disjunctive premises — it becomes a unit, then resolves normally — so
        // suppressing it keeps the closure tame without losing completeness on
        // the split-recovered fragment (validated by A/B vs the default engine).
        // The ontology rule head is NOT counted: a single rule application
        // introducing a fresh disjunction is bounded; only derived×derived blows
        // up. Inert when `branch_ordered` is false (the default/fallback engine).
        if branch_ordered() {
            let mut disj_premises = 0usize;
            for i in 0..candidates.len() {
                let (ci, _) = candidates[i][idxs[i]];
                let clause = if ci == usize::MAX { side } else { &arena[ci] };
                if clause.head.len() > 1 {
                    disj_premises += 1;
                    if disj_premises >= 2 {
                        return None;
                    }
                }
            }
        }
        let mut body: Vec<Pred> = Vec::new();
        for i in 0..candidates.len() {
            let (ci, matched) = candidates[i][idxs[i]];
            let clause = if ci == usize::MAX { side } else { &arena[ci] };
            for l in &clause.head {
                if *l != Lit::P(matched) {
                    head.push(*l);
                }
            }
            body.extend_from_slice(&clause.body);
        }
        if nom_pending {
            let o = ground_o.unwrap();
            let n_y = sigma
                .map
                .iter()
                .filter(|&&(k, v)| !is_central(k) && v == Y)
                .count();
            let repeat_slots = if has_yy {
                n_y.saturating_sub(1).max(1).min(self.nom_k)
            } else {
                0
            };
            let k_eff = repeat_slots + nom_rhs.len();
            // The matched premise atom S(o,y) / S(y,o) supplies the role label.
            let mut labelled = false;
            'outer: for i in 0..candidates.len() {
                let (_, matched) = candidates[i][idxs[i]];
                if let Pred::Role { s, t, .. } = matched {
                    let fwd = s == o && t == Y;
                    let bwd = t == o && s == Y;
                    if fwd || bwd {
                        body.sort();
                        body.dedup();
                        head.sort();
                        head.dedup();
                        let key = NomFiringKey {
                            context: id,
                            source_body: oc.body.clone(),
                            source_head: oc.head.clone(),
                            side_body: side.body.clone(),
                            side_head: side.head.clone(),
                            selected: (0..candidates.len())
                                .map(|position| candidates[position][idxs[position]])
                                .collect(),
                            substitution: sigma.map.to_vec(),
                        };
                        for nominal in self.nom_terms_covered(key, k_eff, &body, &head)? {
                            head.push(Lit::eq(Y, nominal));
                        }
                        labelled = true;
                        break 'outer;
                    }
                }
            }
            if !labelled {
                // No connecting role premise: the y-equality cannot be
                // expressed against additional nominals; the conclusion
                // degenerates to the pre-nominal tautology drop.
                return None;
            }
        }
        Some(ContextClause::new(body, head, root, &self.sig))
    }

    /// Local Pred rule: resolve pred clauses (pushed from successors) whose body
    /// predicates are maximal in the head of clauses with the function term.
    /// Here `max` is a head predicate of `side` containing a function term; we
    /// resolve any neighbour pred clause whose body contains `max`.
    fn pred_local(
        &self,
        id: usize,
        side: &ContextClause,
        max: Pred,
        root: bool,
    ) -> Vec<ContextClause> {
        if !self.prof_time {
            return self.pred_local_inner_opts(id, side, max, root, true);
        }
        let t = std::time::Instant::now();
        let r = self.pred_local_inner_opts(id, side, max, root, true);
        prof_add(&PREDLOCAL_NS, t);
        r
    }

    #[cfg(test)]
    fn pred_local_inner(
        &self,
        id: usize,
        side: &ContextClause,
        max: Pred,
        root: bool,
    ) -> Vec<ContextClause> {
        self.pred_local_inner_opts(id, side, max, root, false)
    }

    fn pred_local_inner_opts(
        &self,
        id: usize,
        side: &ContextClause,
        max: Pred,
        root: bool,
        prune_ctx: bool,
    ) -> Vec<ContextClause> {
        let mut out = PredResultBuffer::default();
        let ctx = &self.contexts[id];
        let arena = &self.cc_arena[root as usize];
        let sigs = &self.cc_sig[root as usize];
        let can_prune = prune_ctx && sigs.len() == arena.len();
        let relevant = match ctx.neighbor_pred_body_index.get(&max) {
            Some(relevant) => relevant.as_slice(),
            None => return out.into_vec(),
        };
        for &pid in relevant {
            let pc = &self.pred_interned[pid as usize];
            // For each nonground body predicate, candidate clauses with that
            // predicate maximal in head; `max` is provided by `side`. Ground
            // body atoms (nominal mode) are copied to the resolvent body.
            let mut ground: Vec<Pred> = Vec::new();
            let mut candidates: Vec<Vec<(usize, Pred)>> = Vec::with_capacity(pc.body.len());
            let mut ok = true;
            for &bp in &pc.body {
                // Sequoia Context.PredRule pins the occurrence equal to the
                // currently processed maximal predicate to `sideConditionToUse`.
                // Older providers for the same predicate fired when they were
                // worked off; a Pred clause arriving later is handled by
                // `pred_from_neighbor` against the complete worked-off index.
                // Including them here only repeats prior Cartesian products.
                if bp == max {
                    candidates.push(vec![(usize::MAX, bp)]);
                    continue;
                }
                let mut v = Vec::new();
                v.extend(ctx.max_head_pred(bp).iter().map(|ci| (ci as usize, bp)));
                if v.is_empty() {
                    if pc.copies_verbatim(bp) {
                        ground.push(bp);
                        continue;
                    }
                    ok = false;
                    break;
                }
                candidates.push(v);
            }
            if !ok {
                continue;
            }
            trace_pred_product("local", id, Some(max), pc, &ground, &candidates);
            // Enumerate the product directly when it is small: staging an
            // antichain buffer per premise costs more than the handful of
            // selections it would filter, and the overwhelming majority of
            // local Pred joins are one- or two-candidate premises.
            //
            // Direction B (`KM_SPLIT`) always takes this path: it counts how
            // many premises of ONE product element carry a disjunctive head,
            // which is a property of the whole selection and not of any prefix
            // of it.  That mode is a gated diagnostic and never runs in the
            // default engine.
            let product = candidates.iter().fold(1u64, |acc, dimension| {
                acc.saturating_mul(dimension.len() as u64)
            });
            if branch_ordered() || product <= SMALL_PRED_PRODUCT {
                let n = candidates.len();
                let mut idxs = vec![0usize; n];
                loop {
                    if let Some(c) =
                        self.build_pred_resolvent(id, side, pc, &ground, &candidates, &idxs, root)
                    {
                        push_nonredundant_pred_result(&mut out, c);
                    }
                    let mut k = 0;
                    loop {
                        if k == n {
                            idxs[0] = usize::MAX;
                            break;
                        }
                        idxs[k] += 1;
                        if idxs[k] < candidates[k].len() {
                            break;
                        }
                        idxs[k] = 0;
                        k += 1;
                    }
                    if n == 0 || idxs[0] == usize::MAX {
                        break;
                    }
                }
                continue;
            }
            // Left-deep antichain join, identical in form and justification to
            // `pred_from_neighbor`: after each premise, drop the partial unions
            // that another partial already strengthens.  If partial P
            // strengthens Q then `P ∪ R` strengthens `Q ∪ R` for every choice R
            // from the remaining premises, so every pruned extension has a
            // stronger extension in the full product — the retained antichain,
            // and therefore the context fixpoint, is unchanged.
            //
            // The explicit product this replaces is what stalls the qualified
            // cardinality clauses of ontologies like ORE 1194, where one
            // `≤n R.C` premise set has several thousand-candidate dimensions:
            // the product was enumerated in full and every element was pushed
            // through the redundancy trie, even though the surviving antichain
            // after each dimension is small.
            //
            // A smaller dimension first normally minimizes the live antichain;
            // dimension order cannot affect the set union represented by a
            // complete selection from the product.
            order_pred_dimensions(&mut candidates, pred_join_wide_first());
            // `filter_head` is a per-literal filter with a single whole-head
            // veto (a `s ≈ s` tautology), so filtering each prefix agrees with
            // filtering the concatenation once at the end.
            let Some(head) = self.filter_head(pc.head.clone()) else {
                continue;
            };
            let seed = ContextClause::new(ground, head, root, &self.sig);
            if can_prune && ctx.fwd_subsumed(arena, sigs, &seed, None) {
                continue;
            }
            let mut partials = vec![seed];
            for dimension in &candidates {
                let mut next = PredResultBuffer::default();
                for partial in &partials {
                    for &(ci, matched) in dimension {
                        // The pinned position for `max` is provided by the side
                        // clause, which has no arena id.
                        let provider = if ci == usize::MAX { side } else { &arena[ci] };
                        let body = merge_sorted_unique(&partial.body, &provider.body, None);
                        let head = merge_sorted_unique(
                            &partial.head,
                            &provider.head,
                            Some(Lit::P(matched)),
                        );
                        if let Some(head) = self.filter_head(head) {
                            let candidate =
                                ContextClause::from_sorted_unique(body, head, root, &self.sig);
                            if !can_prune || !ctx.fwd_subsumed(arena, sigs, &candidate, None) {
                                push_nonredundant_pred_result(&mut next, candidate);
                            }
                        }
                    }
                }
                partials = next.into_vec();
                if partials.is_empty() {
                    break;
                }
            }
            // Merging each premise's antichain into the shared buffer keeps the
            // same result as pushing every product element: an element dropped
            // as redundant is strengthened by one that was kept, so the
            // antichain of the union is unchanged.
            for clause in partials {
                push_nonredundant_pred_result(&mut out, clause);
            }
        }
        out.into_vec()
    }

    /// Reference implementation of local Pred: enumerate the whole Cartesian
    /// product of premise providers and keep its strengthening antichain.  This
    /// is what `pred_local_inner` did before the left-deep join replaced it, and
    /// it is the oracle the join is tested against.
    #[cfg(test)]
    fn pred_local_full_product_reference(
        &self,
        id: usize,
        side: &ContextClause,
        max: Pred,
        root: bool,
    ) -> Vec<ContextClause> {
        let mut out = PredResultBuffer::default();
        let ctx = &self.contexts[id];
        let relevant = match ctx.neighbor_pred_body_index.get(&max) {
            Some(relevant) => relevant.as_slice(),
            None => return out.into_vec(),
        };
        for &pid in relevant {
            let pc = &self.pred_interned[pid as usize];
            let mut ground: Vec<Pred> = Vec::new();
            let mut candidates: Vec<Vec<(usize, Pred)>> = Vec::with_capacity(pc.body.len());
            let mut ok = true;
            for &bp in &pc.body {
                if bp == max {
                    candidates.push(vec![(usize::MAX, bp)]);
                    continue;
                }
                let mut v = Vec::new();
                v.extend(ctx.max_head_pred(bp).iter().map(|ci| (ci as usize, bp)));
                if v.is_empty() {
                    if pc.copies_verbatim(bp) {
                        ground.push(bp);
                        continue;
                    }
                    ok = false;
                    break;
                }
                candidates.push(v);
            }
            if !ok {
                continue;
            }
            let n = candidates.len();
            let mut idxs = vec![0usize; n];
            loop {
                if let Some(c) =
                    self.build_pred_resolvent(id, side, pc, &ground, &candidates, &idxs, root)
                {
                    push_nonredundant_pred_result(&mut out, c);
                }
                let mut k = 0;
                loop {
                    if k == n {
                        idxs[0] = usize::MAX;
                        break;
                    }
                    idxs[k] += 1;
                    if idxs[k] < candidates[k].len() {
                        break;
                    }
                    idxs[k] = 0;
                    k += 1;
                }
                if n == 0 || idxs[0] == usize::MAX {
                    break;
                }
            }
        }
        out.into_vec()
    }

    fn build_pred_resolvent(
        &self,
        id: usize,
        side: &ContextClause,
        pc: &PredClause,
        ground: &[Pred],
        candidates: &[Vec<(usize, Pred)>],
        idxs: &[usize],
        root: bool,
    ) -> Option<ContextClause> {
        let _ = id;
        let arena = &self.cc_arena[root as usize];
        let mut head: Vec<Lit> = pc.head.clone();
        let mut body: Vec<Pred> = ground.to_vec();
        for i in 0..candidates.len() {
            let (ci, matched) = candidates[i][idxs[i]];
            let clause = if ci == usize::MAX { side } else { &arena[ci] };
            for l in &clause.head {
                if *l != Lit::P(matched) {
                    head.push(*l);
                }
            }
            body.extend_from_slice(&clause.body);
        }
        let head = self.filter_head(head)?;
        Some(ContextClause::new(body, head, root, &self.sig))
    }

    /// Join cases 1+2 conclusion: resolve the ground body atom `a` of
    /// `consumer` against `provider` (which has `a` maximal in its head):
    /// `Γ ∧ Γ' → Δ ∨ Δ' ∨ Δ''`.
    fn join_resolvent(
        &self,
        consumer: &ContextClause,
        a: Pred,
        provider: &ContextClause,
        root: bool,
    ) -> Option<ContextClause> {
        let body: Vec<Pred> = consumer
            .body
            .iter()
            .filter(|p| **p != a)
            .chain(provider.body.iter())
            .copied()
            .collect();
        let mut head: Vec<Lit> = consumer.head.clone();
        for l in &provider.head {
            if *l != Lit::P(a) {
                head.push(*l);
            }
        }
        let head = self.filter_head(head)?;
        let c = ContextClause::new(body, head, root, &self.sig);
        if c.is_head_tautology() {
            return None;
        }
        Some(c)
    }

    /// Join case 3 conclusion: discharge the ground body atom `a = A'{x↦o}` of
    /// `consumer` via the body-empty `provider` (`⊤ → Δ' ∨ A'`) and the
    /// body-empty `bridge` (`⊤ → Δ'' ∨ x ≈ o`): `Γ → Δ ∨ Δ' ∨ Δ''`.
    fn join_resolvent3(
        &self,
        consumer: &ContextClause,
        a: Pred,
        provider: &ContextClause,
        aprime: Pred,
        bridge: &ContextClause,
        o: Term,
        root: bool,
    ) -> Option<ContextClause> {
        let body: Vec<Pred> = consumer.body.iter().filter(|p| **p != a).copied().collect();
        let mut head: Vec<Lit> = consumer.head.clone();
        for l in &provider.head {
            if *l != Lit::P(aprime) {
                head.push(*l);
            }
        }
        let bl = Lit::Eq { s: o, t: X };
        for l in &bridge.head {
            if *l != bl {
                head.push(*l);
            }
        }
        let head = self.filter_head(head)?;
        let c = ContextClause::new(body, head, root, &self.sig);
        if c.is_head_tautology() {
            return None;
        }
        Some(c)
    }

    /// Join case 3 firings for one ground body atom `a` of `consumer`: each
    /// way of writing `a = A'{x↦o}` (with `A'` a plain x-form, no composite
    /// terms) is tried against the indexed bridges `⊤ → Δ'' ∨ x ≈ o` and the
    /// body-empty providers with `A'` maximal.
    fn join_case3_for(
        &self,
        ctx: &Context,
        arena: &[ContextClause],
        consumer_clause_id: u32,
        consumer: &ContextClause,
        a: Pred,
        root: bool,
        out: &mut Vec<(ContextClause, CbLiveRuleEvidence)>,
    ) {
        let mut variants: Vec<(Pred, Term)> = Vec::new();
        match a {
            Pred::Concept { iri, t } if is_individual(t) => {
                variants.push((Pred::Concept { iri, t: X }, t));
            }
            Pred::Role { iri, s, t } if is_individual(s) && is_individual(t) => {
                variants.push((Pred::Role { iri, s: X, t }, s));
                variants.push((Pred::Role { iri, s, t: X }, t));
                if s == t {
                    variants.push((Pred::Role { iri, s: X, t: X }, s));
                }
            }
            _ => {}
        }
        for (aprime, o) in variants {
            let bridges = ctx.bridge(o);
            if bridges.is_empty() {
                continue;
            }
            let cands = match aprime {
                Pred::Concept { iri, .. } => ctx.head_concept(iri),
                Pred::Role { iri, .. } => ctx.head_role(iri),
            };
            for pi in cands.iter() {
                let pcl = &arena[pi as usize];
                if !pcl.body.is_empty() {
                    continue; // Γ' = ⊤ required
                }
                if !pcl.max_head_predicates().any(|(p, _)| p == aprime) {
                    continue;
                }
                for bi in bridges.iter() {
                    if bi == pi {
                        continue;
                    }
                    let bcl = &arena[bi as usize];
                    if let Some(r) = self.join_resolvent3(consumer, a, pcl, aprime, bcl, o, root) {
                        out.push((
                            r,
                            CbLiveRuleEvidence::Join3 {
                                consumer_clause_id,
                                provider_clause_id: pi,
                                bridge_clause_id: bi,
                                ground: a.into(),
                                general: aprime.into(),
                                term: o,
                            },
                        ));
                    }
                }
            }
        }
    }

    /// Join rule (arXiv:1805.01396 Table 3): in-context resolution on a ground
    /// atom.  Cases 1+2 resolve a clause `A ∧ Γ → Δ` (ground body atom `A`,
    /// arising from the verbatim-copied `C_i` of Pred/r-Pred) against a clause
    /// with `A` maximal in its head; case 3 discharges `A = A'{x↦o}` via a
    /// provider over `x` and an `x ≈ o` bridge.  Fired at work-off from every
    /// arrival order (consumer, provider, or bridge last).  Inert without
    /// individuals: all the indexes involved are then empty.
    fn join_with_evidence(
        &self,
        id: usize,
        side_clause_id: u32,
        side: &ContextClause,
        root: bool,
    ) -> Vec<(ContextClause, CbLiveRuleEvidence)> {
        let mut out = Vec::new();
        let ctx = &self.contexts[id];
        if ctx.join_indexes_empty() {
            return out;
        }
        let arena = &self.cc_arena[root as usize];
        // (a) `side` as provider: a maximal ground head atom resolves the
        // ground body atom of every indexed consumer.
        for (p, _) in side.max_head_predicates() {
            if p.is_ground() {
                for ci in ctx.ground_body(p).iter() {
                    if let Some(r) = self.join_resolvent(&arena[ci as usize], p, side, root) {
                        out.push((
                            r,
                            CbLiveRuleEvidence::JoinResolve {
                                consumer_clause_id: ci,
                                provider_clause_id: side_clause_id,
                                ground: p.into(),
                            },
                        ));
                    }
                }
            }
        }
        // (b) `side` as consumer: each ground body atom resolves against
        // worked-off providers with that atom maximal, or via case 3.
        for &a in side.body.iter().filter(|p| p.is_ground()) {
            let cands = match a {
                Pred::Concept { iri, .. } => ctx.head_concept(iri),
                Pred::Role { iri, .. } => ctx.head_role(iri),
            };
            for ci in cands.iter() {
                let c = &arena[ci as usize];
                if c.max_head_predicates().any(|(p, _)| p == a) {
                    if let Some(r) = self.join_resolvent(side, a, c, root) {
                        out.push((
                            r,
                            CbLiveRuleEvidence::JoinResolve {
                                consumer_clause_id: side_clause_id,
                                provider_clause_id: ci,
                                ground: a.into(),
                            },
                        ));
                    }
                }
            }
            self.join_case3_for(ctx, arena, side_clause_id, side, a, root, &mut out);
        }
        // (c) `side` as a late-arriving case-3 bridge or provider.
        if side.body.is_empty() {
            for l in side.max_head() {
                match l {
                    Lit::Eq { s, t } if is_individual(s) && t == X => {
                        // bridge arrival: complete triples over individual s
                        let o = s;
                        for atom in ctx.ground_body_keys() {
                            let mut inds: Vec<Term> = Vec::new();
                            pred_inds(&atom, &mut inds);
                            if !inds.contains(&o) {
                                continue;
                            }
                            for ci in ctx.ground_body(atom).iter() {
                                let consumer = &arena[ci as usize];
                                // re-run case 3 for this consumer/atom against
                                // all bridges (now including `side`, which is
                                // not yet indexed): inline the variant loop
                                // with `side` as the bridge.
                                let mut variants: Vec<(Pred, Term)> = Vec::new();
                                match atom {
                                    Pred::Concept { iri, t } if t == o => {
                                        variants.push((Pred::Concept { iri, t: X }, o));
                                    }
                                    Pred::Role { iri, s: rs, t: rt }
                                        if is_individual(rs) && is_individual(rt) =>
                                    {
                                        if rs == o {
                                            variants.push((Pred::Role { iri, s: X, t: rt }, o));
                                        }
                                        if rt == o {
                                            variants.push((Pred::Role { iri, s: rs, t: X }, o));
                                        }
                                        if rs == o && rt == o {
                                            variants.push((Pred::Role { iri, s: X, t: X }, o));
                                        }
                                    }
                                    _ => {}
                                }
                                for (aprime, _) in variants {
                                    let pcands = match aprime {
                                        Pred::Concept { iri, .. } => ctx.head_concept(iri),
                                        Pred::Role { iri, .. } => ctx.head_role(iri),
                                    };
                                    for pi in pcands.iter() {
                                        let pcl = &arena[pi as usize];
                                        if !pcl.body.is_empty()
                                            || !pcl.max_head_predicates().any(|(p, _)| p == aprime)
                                        {
                                            continue;
                                        }
                                        if let Some(r) = self.join_resolvent3(
                                            consumer, atom, pcl, aprime, side, o, root,
                                        ) {
                                            out.push((
                                                r,
                                                CbLiveRuleEvidence::Join3 {
                                                    consumer_clause_id: ci,
                                                    provider_clause_id: pi,
                                                    bridge_clause_id: side_clause_id,
                                                    ground: atom.into(),
                                                    general: aprime.into(),
                                                    term: o,
                                                },
                                            ));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    Lit::P(p) if !p.is_ground() && p.is_function_free() => {
                        // provider arrival: for each indexed bridge individual
                        // o, `p{x↦o}` may be a consumer's ground body atom.
                        let mentions_x = match p {
                            Pred::Concept { t, .. } => t == X,
                            Pred::Role { s, t, .. } => s == X || t == X,
                        };
                        if !mentions_x {
                            continue;
                        }
                        let bridge_os: Vec<Term> = ctx.bridge_keys();
                        for o in bridge_os {
                            let a = p.apply(&|t| if t == X { o } else { t });
                            if !a.is_ground() {
                                continue;
                            }
                            let consumers = ctx.ground_body(a);
                            if consumers.is_empty() {
                                continue;
                            }
                            for bi in ctx.bridge(o).iter() {
                                let bcl = &arena[bi as usize];
                                for ci in consumers.iter() {
                                    let consumer = &arena[ci as usize];
                                    if let Some(r) =
                                        self.join_resolvent3(consumer, a, side, p, bcl, o, root)
                                    {
                                        out.push((
                                            r,
                                            CbLiveRuleEvidence::Join3 {
                                                consumer_clause_id: ci,
                                                provider_clause_id: side_clause_id,
                                                bridge_clause_id: bi,
                                                ground: a.into(),
                                                general: p.into(),
                                                term: o,
                                            },
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        out
    }

    /// Factor rule (Table 2): from a clause whose head contains two equalities
    /// `s ≈ t` and `s ≈ t'` with the same maximal side `s`, derive the clause
    /// with `s ≈ t` replaced by `t ≉ t'`.  Sound: if `s = t` and `s ≠ t'` then
    /// `t ≠ t'`.  Needed for `≤ n` value-partition clashes.
    fn factor_with_evidence(
        &self,
        source_clause_id: u32,
        clause: &ContextClause,
        root: bool,
    ) -> Vec<(ContextClause, CbLiveRuleEvidence)> {
        let mut out = Vec::new();
        let heads = &clause.head;
        for i in 0..heads.len() {
            let (s, t) = match heads[i] {
                Lit::Eq { s, t } => (s, t),
                _ => continue,
            };
            for j in 0..heads.len() {
                if i == j {
                    continue;
                }
                if let Lit::Eq { s: s2, t: t2 } = heads[j] {
                    if s2 == s && t2 != t {
                        // drop head[i] (= s≈t), keep head[j] (= s≈t'), add t≉t'
                        let mut newhead: Vec<Lit> = heads
                            .iter()
                            .enumerate()
                            .filter(|(k, _)| *k != i)
                            .map(|(_, l)| *l)
                            .collect();
                        newhead.push(Lit::ineq(t, t2));
                        if let Some(h) = self.filter_head(newhead) {
                            let c = ContextClause::new(clause.body.clone(), h, root, &self.sig);
                            if !c.is_head_tautology() {
                                out.push((
                                    c,
                                    CbLiveRuleEvidence::Factor {
                                        source_clause_id,
                                        common: s,
                                        first: t,
                                        second: t2,
                                    },
                                ));
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// Eq rule where the max literal is a predicate containing a rewritable term,
    /// resolved against worked-off equality clauses.
    fn eq_from_pred(
        &self,
        id: usize,
        side_clause_id: u32,
        side: &ContextClause,
        max: Lit,
        root: bool,
    ) -> Vec<(ContextClause, CbLiveRuleEvidence)> {
        let mut out = Vec::new();
        let ctx = &self.contexts[id];
        let arena = &self.cc_arena[root as usize];
        // Every rewrite position of `max`, not only its maximal term: a ground
        // role atom `R(o, f(o'))` is rewritten at `o` by a maximal `o ≈ o''`
        // (Lean `GroundEqKM.KClosed.supR`: `OnS` at either end).
        // `eq_from_equation` already rewrites both ends when the equation
        // arrives second; an atom arriving after the equation kept its
        // non-maximal end (s42 dump d59: `r(o3,f2(o3))` and `o3 ≈ o1` never
        // gave `r(o1,f2(o3))`).
        let positions: SmallVec<[Term; 2]> = match max {
            Lit::P(Pred::Role { s, t, .. }) if s != t => SmallVec::from_slice(&[s.max(t), s.min(t)]),
            _ => SmallVec::from_slice(&[max.max_term()]),
        };
        for mterm in positions {
            let candidates = ctx.max_head_term(mterm);
            for ci in candidates.iter() {
                let c = &arena[ci as usize];
                for l in c.max_head() {
                    if let Lit::Eq { s, t } = l {
                        if s == mterm && max.contains_at_rewrite_position(s) {
                            if let Some(res) =
                                self.build_eq(side_clause_id, side, max, ci, c, s, t, l, root)
                            {
                                out.push(res);
                            }
                        }
                    }
                }
            }
        }
        out
    }

    /// Eq rule where the max literal is itself an equality/inequality.
    fn eq_from_equation(
        &self,
        id: usize,
        side_clause_id: u32,
        side: &ContextClause,
        max: Lit,
        root: bool,
    ) -> Vec<(ContextClause, CbLiveRuleEvidence)> {
        let mut out = Vec::new();
        let ctx = &self.contexts[id];
        let arena = &self.cc_arena[root as usize];
        let s = match max {
            Lit::Eq { s, .. } | Lit::Ineq { s, .. } => s,
            _ => return out,
        };
        let candidates = ctx.max_head_term(s);
        for ci in candidates.iter() {
            let c = &arena[ci as usize];
            for l in c.max_head() {
                if l.contains_at_rewrite_position(s) && l != max {
                    if let Lit::Eq { s: es, t: et } = max {
                        // side provides equality es==et, rewrite l
                        if let Some(res) =
                            self.build_eq(ci, c, l, side_clause_id, side, es, et, max, root)
                        {
                            out.push(res);
                        }
                    }
                }
            }
        }
        out
    }

    /// Build the Eq-rule conclusion rewriting `max` (in `clause`) using equality
    /// `s == t` (the max literal of `eq_clause`).
    #[allow(clippy::too_many_arguments)]
    fn build_eq(
        &self,
        other_clause_id: u32,
        clause: &ContextClause,
        max: Lit,
        equality_clause_id: u32,
        eq_clause: &ContextClause,
        s: Term,
        t: Term,
        equality: Lit,
        root: bool,
    ) -> Option<(ContextClause, CbLiveRuleEvidence)> {
        let mut head: Vec<Lit> = Vec::new();
        // rewrite max's s-occurrence to t
        match max {
            Lit::P(_) => {
                if let Some(r) = max.rewrite(s, t) {
                    head.push(r);
                }
            }
            Lit::Eq { s: ms, t: t2 } if ms == s => {
                if t == t2 {
                    return None; // redundant
                }
                if let Some(r) = max.rewrite(s, t) {
                    head.push(r);
                }
            }
            Lit::Ineq { s: ms, t: t2 } if ms == s => {
                if t != t2 {
                    if let Some(r) = max.rewrite(s, t) {
                        head.push(r);
                    }
                }
            }
            _ => return None,
        }
        for l in &clause.head {
            if *l != max {
                head.push(*l);
            }
        }
        for l in &eq_clause.head {
            if *l != equality {
                head.push(*l);
            }
        }
        let mut body = clause.body.clone();
        body.extend_from_slice(&eq_clause.body);
        let head = self.filter_head(head)?;
        let c = ContextClause::new(body, head, root, &self.sig);
        if c.is_head_tautology() {
            None
        } else {
            Some((
                c,
                CbLiveRuleEvidence::Paramodulate {
                    equality_clause_id,
                    other_clause_id,
                    left: s,
                    right: t,
                    literal: max.into(),
                },
            ))
        }
    }

    // -------------------- inter-context propagation ------------------------

    /// The successor context for function symbol `f` (pay-as-you-go strategy).
    /// Each distinct `f` gets its own empty-core context, created lazily.  These
    /// are tracked in `successor_ctxs` rather than `core_index`, because every
    /// successor context shares the empty core and must not be deduplicated into
    /// one (that is precisely the trivial strategy this replaces).
    fn successor_for(&mut self, f: Term) -> usize {
        if let Some(&s) = self.successor_ctxs.get(&f) {
            return s;
        }
        // Disabled via KM_NO_SHARE for A/B measurement; default on.
        if std::env::var_os("KM_NO_SHARE").is_some() || self.certificate_history.is_some() {
            let id = self.contexts.len();
            let ctx = Context::new(id, vec![], false, None);
            self.contexts.push(ctx);
            self.successor_ctxs.insert(f, id);
            self.init_context(id);
            return id;
        }
        // Compute the shared closure (and its base layer) BEFORE creating this
        // context: `ensure_shared_closure` pushes and pops a throwaway context
        // at the current end of `self.contexts`, and the pre-base-layer code
        // did this first too.  Preserving the order keeps every context id
        // identical to the flat representation's.
        self.prepare_shared_base(false);
        let id = self.contexts.len();
        let ctx = Context::new(id, vec![], false, None);
        self.contexts.push(ctx);
        self.successor_ctxs.insert(f, id);
        // Seed the shared context-independent closure directly into worked-off
        // (already mutually saturated, so it fires no rules here).  This replaces
        // `init_context` for successor contexts: the ontology facts are part of
        // the closure, and the empty core contributes no core clauses.  The
        // hypothesis clause that arrives via the first Succ message (apply_succ)
        // then saturates against this seeded closure, deriving exactly the
        // context-specific consequences.
        self.attach_shared_base(id);
        id
    }

    /// Central strategy: the successor context whose core is exactly `core`
    /// (the σ-image of a pushed trigger set), created on first use.  Seeded
    /// with the shared non-root closure (facts+TBox consequences) plus the
    /// Core rule for its core atoms.
    fn central_successor_for_core(&mut self, core: Vec<Pred>, seed_from: Option<usize>) -> usize {
        self.central_successor_for_key(core, Vec::new(), seed_from)
    }

    /// Central successor keyed by the FACT core plus the sorted set of
    /// conditionally derived single triggers (`extra`, see
    /// `cond_trigger_sets`). Only the fact core is
    /// asserted (`-> p`, appended to every back-pushed clause); the
    /// conditional triggers arrive as `p -> p` hypotheses and condition a
    /// back-pushed clause only when its derivation used them. Keying by
    /// `extra` as well keeps one successor per full trigger set, the
    /// granularity of the original central strategy, so contexts with
    /// different conditional triggers do not pool their hypotheses.
    /// Conditional triggers of edge `f` of context `id` (in successor
    /// coordinates) that need no hypothesis at the successor: within a
    /// condition class (triggers pushed by clauses with the same body and the
    /// same other head literals), a member `p` is dropped when a kept member
    /// `q` derives it through a single-premise ontology clause `q → p`
    /// (inverse role, role inclusion, told subclass). The successor derives
    /// `p` from the hypothesis `q`, so every consequence of `p` returns
    /// conditioned on `q`; `q` and `p` share the source condition, so Pred
    /// resolves both to the same predecessor clause. A member is dropped only
    /// on account of a member not dropped before it, and of two members that
    /// derive each other the smaller is kept, so the kept set derives every
    /// dropped member.
    fn redundant_class_hypotheses(&self, id: usize, f: Term, core: &[Pred]) -> Vec<Pred> {
        if std::env::var_os("KM_NO_CLASS_SUBSUMPTION").is_some() {
            return Vec::new();
        }
        let ctx = &self.contexts[id];
        let members: Vec<(Pred, &(Vec<Pred>, Vec<Lit>))> = ctx.cond_trigger_sets.get(&f).into_iter().flatten()
            .filter_map(|p| ctx.cond_trigger_condition.get(p).map(|c| (p.apply(&|v| forwards(f, v)), c)))
            .filter(|(q, _)| !core.contains(q))
            .collect();
        let mut out: Vec<Pred> = Vec::new();
        for (i, (p, cp)) in members.iter().enumerate() {
            if ctx.cond_mixed.contains(&p.apply(&|v| backwards(f, v))) {
                continue;
            }
            let dropped = members.iter().enumerate().any(|(j, (q, cq))| {
                j != i && cq == cp && !out.contains(q)
                    && self.ont.single_premise_entails(q, p)
                    && !(self.ont.single_premise_entails(p, q) && p < q)
            });
            if dropped {
                out.push(*p);
            }
        }
        self.class_dropped_hypotheses.set(self.class_dropped_hypotheses.get() + out.len() as u64);
        out
    }

    fn central_successor_for_key(&mut self, core: Vec<Pred>, extra: Vec<Pred>, seed_from: Option<usize>) -> usize {
        let h = content_hash(&(core.clone(), extra.clone()));
        if let Some(ids) = self.central_index.get(&h) {
            for &cand in ids {
                if self.contexts[cand].core == core
                    && self.central_key_extra.get(&cand).map(Vec::as_slice).unwrap_or(&[]) == extra.as_slice()
                {
                    return cand;
                }
            }
        }
        let id = self.contexts.len();
        let ctx = Context::new(id, core, false, None);
        self.contexts.push(ctx);
        if !extra.is_empty() {
            self.central_key_extra.insert(id, extra);
        }
        self.central_index.entry(h).or_default().push(id);
        if std::env::var_os("KM_NO_SHARE").is_some() || self.certificate_history.is_some() {
            self.init_context(id);
        } else if let Some(src) = seed_from {
            // KM_SEED_FROM_SUBSET: the caller guarantees the source context's core
            // is a subset of this core, so every clause `src` has worked off was
            // derived from facts that also hold here — seed them directly instead
            // of re-deriving the shared closure + the chain prefix.  `src`'s
            // worked-off already includes the shared closure, so this subsumes the
            // usual seed.  Sound + fixpoint-preserving (only re-derivable clauses
            // are pre-seeded; the saturation then derives the remaining delta).
            //
            // Keep this path flat even when ordinary contexts use a shared base.
            // Pred/Succ pools are append-only after back-subsumption, whereas
            // the historical subset seed copied only the source's *live*
            // worked-off sequence. Inheriting a base plus its removal mask would
            // also inherit retired base pool entries and could therefore emit
            // propagation that the flat subset seed never scheduled.
            let wo: Vec<u32> = self.contexts[src].worked_off().iter().collect();
            for c in wo {
                self.seed_worked_off(id, c);
            }
            self.add_core(id);
        } else {
            self.attach_shared_base(id);
            self.add_core(id);
        }
        id
    }

    /// Give context `id` the shared closure for its ordering domain.
    ///
    /// With the base layer on (the default) this attaches an `Arc` to the
    /// prebuilt `ClauseLayer`; with KM_NO_BASE_LAYER it replays the old
    /// per-context seeding loop into the context's `delta`.  The two are
    /// observationally identical: the base layer *is* the state that loop
    /// produces (`ensure_shared_base` runs the same `ClauseLayer::seed` over the
    /// same ids in the same order), and a freshly created context has an empty
    /// delta and an empty mask, so its combined view is exactly the base.
    fn attach_shared_base(&mut self, id: usize) {
        let root = self.contexts[id].root;
        if !self.base_layer {
            let closure = self.ensure_shared_closure_ids(root);
            for c in closure {
                self.seed_worked_off(id, c);
            }
            return;
        }
        let base = self.ensure_shared_base(root);
        let rsucc = self.ensure_shared_rsucc(root);
        let ctx = &mut self.contexts[id];
        debug_assert!(
            ctx.base.is_none()
                && ctx.delta.worked_off.is_empty()
                && ctx.delta.clause_keys.is_empty()
                && ctx.base_removed.is_empty(),
            "the shared base must be attached to a pristine context"
        );
        ctx.base = Some(base);
        // The base's clauses are worked off here exactly as if seeded flat, so
        // they join this context's r-Succ pool as `seed_worked_off` does.
        ctx.rsucc_pool.extend_from_slice(&rsucc);
        ctx.dirty = true;
    }

    /// The r-Succ-eligible closure ids of one ordering domain (empty unless
    /// r-Succ is on), computed once per base (see `shared_rsucc`).
    fn ensure_shared_rsucc(&mut self, root: bool) -> Arc<Vec<u32>> {
        let d = root as usize;
        if let Some(ids) = &self.shared_rsucc[d] {
            return Arc::clone(ids);
        }
        let ids: Vec<u32> = if self.sig.rsucc {
            let closure = self.ensure_shared_closure_ids(root);
            let arena = &self.cc_arena[d];
            closure
                .into_iter()
                // The shared base never belongs to the ground context, which
                // is seeded on its own (`ground_context`).
                .filter(|&cid| rsucc_pool_eligible(&self.sig, &arena[cid as usize], false))
                .collect()
        } else {
            Vec::new()
        };
        let ids = Arc::new(ids);
        self.shared_rsucc[d] = Some(Arc::clone(&ids));
        ids
    }

    /// Force the shared closure (and, when the base layer is on, its indexed
    /// image) for one ordering domain to exist, without attaching it anywhere.
    fn prepare_shared_base(&mut self, root: bool) {
        if self.base_layer {
            self.ensure_shared_base(root);
        } else if root {
            self.ensure_shared_root_closure();
        } else {
            self.ensure_shared_closure();
        }
    }

    /// The shared closure id list for one ordering domain, computing it on
    /// first use.
    fn ensure_shared_closure_ids(&mut self, root: bool) -> Vec<u32> {
        if root {
            self.ensure_shared_root_closure();
            self.shared_root_closure.as_ref().unwrap().clone()
        } else {
            self.ensure_shared_closure();
            self.shared_closure.as_ref().unwrap().clone()
        }
    }

    /// Build (once per ordering domain) the fully-indexed base layer of the
    /// shared closure.  Replaying `ClauseLayer::seed` over the closure ids in
    /// closure order is precisely what `Engine::seed_worked_off` used to do per
    /// context, so every posting in the resulting layer holds the same ids in
    /// the same order the per-context copies did.
    fn ensure_shared_base(&mut self, root: bool) -> Arc<ClauseLayer> {
        let d = root as usize;
        if let Some(base) = &self.shared_base[d] {
            return Arc::clone(base);
        }
        let closure = self.ensure_shared_closure_ids(root);
        let mut layer = ClauseLayer::default();
        {
            let arena = &self.cc_arena[d];
            for cid in closure {
                layer.seed(arena, cid);
            }
        }
        let base = Arc::new(layer);
        self.shared_base[d] = Some(Arc::clone(&base));
        base
    }

    /// Compute the context-independent closure once: saturate a throwaway
    /// empty-core, non-root context from the ontology facts + TBox alone, then
    /// snapshot its worked-off clauses and discard the context.  No messages are
    /// generated (propagation is never run on it), so the snapshot is purely the
    /// facts/TBox consequences shared by every successor context.
    fn ensure_shared_closure(&mut self) {
        if self.shared_closure.is_some() {
            return;
        }
        let id = self.contexts.len();
        let ctx = Context::new(id, vec![], false, None);
        self.contexts.push(ctx);
        self.init_context(id); // seeds empty-body ontology facts (no core)
        self.saturate(id);
        let closure: Vec<u32> = self.contexts[id].worked_off().iter().collect();
        // Discard the throwaway: nothing references `id` (no edges, not in
        // `successor_ctxs`/`core_index`, no query), so popping it keeps the
        // context vector and counts clean.
        debug_assert_eq!(id, self.contexts.len() - 1);
        self.contexts.pop();
        self.shared_closure = Some(closure);
    }

    /// Place an already-derived clause into context `id`'s worked-off set without
    /// firing any rules: mirrors the bookkeeping tail of `saturate` (clause-key
    /// set, semi-naive Pred/Succ pools, head indexes, dirty flag) so the seeded
    /// clause participates in later resolution and propagation exactly as if it
    /// had been worked off normally.
    fn seed_worked_off(&mut self, id: usize, cid: u32) {
        let d = self.contexts[id].root as usize;
        // Dedup against the COMBINED view: a clause the base already
        // contributes must not be duplicated into the delta.  A base clause
        // that this context masked out is not "present", so it is re-seeded
        // into the delta — exactly where the flat representation would have
        // re-appended it after the removal.
        if self.contexts[id].has_clause(cid) {
            return;
        }
        let arena = &self.cc_arena[d];
        let rsucc = rsucc_pool_eligible(&self.sig, &arena[cid as usize], self.ground_ctx == Some(id));
        let ctx = &mut self.contexts[id];
        if ctx.delta.seed(arena, cid) && rsucc {
            // Same r-Succ pool feed as `saturate`: a seeded clause is a
            // worked-off clause of this context and must be offered to its
            // successors like one derived here.
            ctx.rsucc_pool.push(cid);
        }
        ctx.dirty = true;
    }

    /// `true` if context `sid` has derived concept `iri` on its central
    /// variable as an unconditional fact (`⊤ → iri(x)`).  Used by the
    /// redundant-trigger skip to detect a push-back the successor already knows.
    fn ctx_derives_central(&self, sid: usize, iri: Iri) -> bool {
        let ctx = &self.contexts[sid];
        let arena = &self.cc_arena[ctx.root as usize];
        for ci in ctx.head_concept(iri).iter() {
            let c = &arena[ci as usize];
            if c.body.is_empty()
                && c.head.len() == 1
                && matches!(c.head[0], Lit::P(Pred::Concept { iri: i, t }) if i == iri && is_central(t))
            {
                return true;
            }
        }
        false
    }

    /// After saturating context `id`, generate Succ and Pred messages.
    fn propagate(&mut self, id: usize) {
        if !self.prof_time {
            return self.propagate_inner(id);
        }
        let t = std::time::Instant::now();
        self.propagate_inner(id);
        prof_add(&PROPAGATE_NS, t);
    }

    fn propagate_inner(&mut self, id: usize) {
        if !self.contexts[id].dirty {
            return;
        }
        self.stat_propagate += 1;
        self.contexts[id].dirty = false;
        // ---- Succ ---- (semi-naive: scan only pool entries added since the last
        // propagate; succ triggers only arise from new worked-off clauses, and
        // `pushed_succ` still dedups within and across scans).
        let mut new_succ: Vec<(Pred, bool, bool)> = Vec::new();
        let mut cond_conditions: Vec<(Pred, (Vec<Pred>, Vec<Lit>))> = Vec::new();
        // Every (maximal succ trigger, clause) pair of this scan: a conditional
        // trigger pushed again under another condition becomes `cond_mixed`.
        let mut cond_seen: Vec<(Pred, u32)> = Vec::new();
        // r-Succ (nominal calculus): ground max-head atoms about an
        // individual push their y-form to the ground context, edge labelled
        // by the individual.
        let mut ground_succ: Vec<(Pred, Term)> = Vec::new();
        let succ_start = self.contexts[id].succ_hwm;
        self.stat_succ_scans += (self.contexts[id].succ_pool_len() - succ_start) as u64;
        {
            let ctx = &self.contexts[id];
            let arena = &self.cc_arena[ctx.root as usize];
            for ci in ctx.succ_pool_from(succ_start) {
                let c = &arena[ci as usize];
                // Core-eligibility: a trigger may enter the successor core only
                // if it is the SOLE succ-trigger over its function term in this
                // clause's head.  A core atom is discharged by cutting it from
                // its source clause (residue literals accumulate in the
                // resolvent), which works for any single trigger — body
                // conditions and other-term disjuncts ride along.  But two
                // triggers over the same f from ONE head (e.g. the
                // `… → A2(f)|A3(f)|Q` of a min-card case split) cannot both be
                // cut from the same clause, so conditioning a push-back on both
                // at once loses the per-disjunct refutations completeness
                // needs; such triggers stay hypotheses (`p → p` at the target).
                let mut multi: Vec<Term> = Vec::new();
                {
                    let mut seen: Vec<Term> = Vec::new();
                    for l in &c.head {
                        if let Lit::P(p) = l {
                            let t = p.max_term();
                            if is_function(t) && p.is_succ_trigger(&self.sig) {
                                if seen.contains(&t) {
                                    if !multi.contains(&t) {
                                        multi.push(t);
                                    }
                                } else {
                                    seen.push(t);
                                }
                            }
                        }
                    }
                }
                for (p, _) in c.max_head_predicates() {
                    if is_function(p.max_term()) && p.is_succ_trigger(&self.sig) {
                        cond_seen.push((p, ci));
                    }
                    if is_function(p.max_term())
                        && p.is_succ_trigger(&self.sig)
                        && !ctx.pushed_succ.contains(&p)
                    {
                        // Only an UNCONDITIONAL trigger (a unit clause `→ p`)
                        // may enter the successor core: back-pushed clauses
                        // carry the whole sender core, so a conditional core
                        // atom conditions every refutation of the shared
                        // successor, including those that never used it.
                        let unconditional = c.body.is_empty() && c.head.len() == 1;
                        let single = !multi.contains(&p.max_term());
                        if !unconditional && single {
                            let rest: Vec<Lit> = c.head.iter().copied().filter(|l| *l != Lit::P(p)).collect();
                            cond_conditions.push((p, (c.body.to_vec(), rest)));
                        }
                        new_succ.push((p, unconditional && single, !unconditional && single));
                    } else if Some(id) != self.ground_ctx {
                        if let Some((yform, o)) = root_succ_form(&p) {
                            if !ctx.pushed_succ.contains(&yform)
                                && !rsucc_blocked(ctx, arena, c, &p)
                                && !self.rsucc_covered(id, c, &p)
                            {
                                ground_succ.push((yform, o));
                            }
                        }
                    }
                }
            }
        }
        let merge_hyps = self.merge_hypotheses(id);
        if !merge_hyps.is_empty() {
            let target = self.ground_context();
            for (p, o) in merge_hyps {
                self.note_root_label(id, o);
                self.msgs.push_back(Msg::Succ {
                    from: pack_msg_context(id),
                    f: o,
                    p,
                    target: pack_msg_context(target),
                });
            }
        }
        if !ground_succ.is_empty() {
            let target = self.ground_context();
            for (p, o) in ground_succ {
                if self.contexts[id].pushed_succ.insert(p) {
                    self.note_root_label(id, o);
                    self.msgs.push_back(Msg::Succ {
                        from: pack_msg_context(id),
                        f: o,
                        p,
                        target: pack_msg_context(target),
                    });
                }
            }
        }
        self.contexts[id].succ_hwm = self.contexts[id].succ_pool_len();
        if !self.central {
            // Legacy pay-as-you-go strategy: one empty-core successor per `f`.
            for (p, _, _) in new_succ {
                let f = p.max_term();
                let target = self.successor_for(f);
                // forward map: f -> x, x -> y
                let psigma = p.apply(&|v| forwards(f, v));
                self.contexts[id].pushed_succ.insert(p);
                if self.contexts[id].successors.insert(f, target) != Some(target) {
                    // New / re-targeted edge: the r-Succ cross-step must offer it
                    // the reach set (see `rsucc_edges_grew`).
                    self.contexts[id].rsucc_edges_grew = true;
                }
                self.msgs.push_back(Msg::Succ {
                    from: pack_msg_context(id),
                    f,
                    p: psigma,
                    target: pack_msg_context(target),
                });
            }
        } else {
            // Central strategy: group the new triggers by `f`, extend each
            // trigger set, and (re-)target the successor context whose core is
            // the σ-image of the full set.  A grown set yields a new target and
            // the WHOLE set is re-sent there (the new context needs every
            // pushed predicate for its edge bookkeeping and hypotheses); the
            // previous (smaller-core) context simply stops receiving — its
            // earlier back-pushed consequences remain sound because apply_pred
            // conditions them on that context's own core.
            let mut grew: Vec<Term> = Vec::new();
            let mut new_by_f: HashMap<Term, Vec<Pred>> = HashMap::default();
            {
                // Redundant-trigger skip (KM_NO_TRIGSKIP to disable): a concept
                // trigger `C(f)` whose successor context for `f` already derives
                // `C` on its own central is a redundant push-back — growing `f`'s
                // core to `{filler, C}` would just duplicate the `{filler}`
                // context (C is derivable from the filler), so it adds churn with
                // no new consequence.  Skipping it keeps the successor mapped to
                // its existing context (whose edge already delivers every
                // consequence) and stops the grown-core cascade that otherwise
                // overruns the message budget on transitive/role-chain onts.
                // Genuinely-new concepts (not yet derived by the successor) still
                // grow the core, so completeness is preserved.
                let trigskip = self.trigskip;
                let mut redundant: Vec<Pred> = Vec::new();
                if trigskip {
                    for (p, _, _) in &new_succ {
                        if let Pred::Concept { iri, t } = *p {
                            let f = t;
                            if let Some(&sid) = self.contexts[id].successors.get(&f) {
                                if self.ctx_derives_central(sid, iri) {
                                    redundant.push(*p);
                                }
                            }
                        }
                    }
                }
                let ctx = &mut self.contexts[id];
                for (p, condition) in cond_conditions.drain(..) {
                    ctx.cond_trigger_condition.entry(p).or_insert(condition);
                }
                for (p, is_fact, is_cond) in new_succ {
                    // Always mark pushed so we never re-process this trigger.
                    ctx.pushed_succ.insert(p);
                    if redundant.contains(&p) {
                        continue; // redundant push-back: do not grow the core
                    }
                    let f = p.max_term();
                    sorted_pred_insert(ctx.trigger_sets.entry(f).or_default(), p);
                    if is_fact {
                        sorted_pred_insert(ctx.fact_trigger_sets.entry(f).or_default(), p);
                    }
                    if is_cond {
                        sorted_pred_insert(ctx.cond_trigger_sets.entry(f).or_default(), p);
                    }
                    new_by_f.entry(f).or_default().push(p);
                    if !grew.contains(&f) {
                        grew.push(f);
                    }
                }
            }
            // A trigger is dropped only while every clause that pushed it (with
            // it maximal) shares its recorded condition. One that turns mixed is
            // sent to the current successor at once, since it may have been
            // withheld there.
            if !cond_seen.is_empty() {
                let mut newly: Vec<Pred> = Vec::new();
                {
                    let ctx = &self.contexts[id];
                    let arena = &self.cc_arena[ctx.root as usize];
                    for &(p, ci) in &cond_seen {
                        if ctx.cond_mixed.contains(&p) || newly.contains(&p) {
                            continue;
                        }
                        if let Some((b, r)) = ctx.cond_trigger_condition.get(&p) {
                            let c = &arena[ci as usize];
                            let same = c.body.as_slice() == b.as_slice()
                                && c.head.len() == r.len() + 1
                                && c.head.iter().filter(|l| **l != Lit::P(p)).eq(r.iter());
                            if !same {
                                newly.push(p);
                            }
                        }
                    }
                }
                for p in newly {
                    self.contexts[id].cond_mixed.insert(p);
                    let f = p.max_term();
                    if let Some(&target) = self.contexts[id].successors.get(&f) {
                        let q = p.apply(&|v| forwards(f, v));
                        self.msgs.push_back(Msg::Succ {
                            from: pack_msg_context(id),
                            f,
                            p: q,
                            target: pack_msg_context(target),
                        });
                    }
                }
            }
            for f in grew {
                let raw = self.contexts[id].trigger_sets[&f].clone();
                // The successor core is the σ-image of the FACT triggers only;
                // disjunctively/conditionally derived triggers stay hypotheses
                // (see `fact_trigger_sets`).
                let mut core: Vec<Pred> = self.contexts[id]
                    .fact_trigger_sets
                    .get(&f)
                    .map(|s| s.iter().map(|p| p.apply(&|v| forwards(f, v))).collect())
                    .unwrap_or_default();
                core.sort();
                core.dedup();
                if self.minimal_core {
                    self.minimize_successor_core(&mut core);
                }
                // KM_CORE_CAP: bound the successor core size. The excess fact
                // triggers stay in `raw` and arrive as `p→p` hypotheses at the
                // target (their consequences come back conditioned on `p` alone),
                // so completeness is preserved while the number of distinct cores
                // (hence the core-growth cascade) is bounded.
                if self.core_cap > 0 && core.len() > self.core_cap {
                    core.truncate(self.core_cap);
                }
                // KM_SEED_FROM_SUBSET: seed the new (grown-core) successor from the
                // previous target for this edge, but only when its core is a subset
                // of the new core (so every seeded clause is valid here). Saves
                // re-deriving the chain prefix.
                let seed_src = if self.seed_from_subset {
                    match self.contexts[id].successors.get(&f).copied() {
                        Some(old) if self.contexts[old].core.iter().all(|p| core.contains(p)) => {
                            Some(old)
                        }
                        _ => None,
                    }
                } else {
                    None
                };
                let mut extra: Vec<Pred> = self.contexts[id]
                    .cond_trigger_sets
                    .get(&f)
                    .map(|s| s.iter().map(|p| p.apply(&|v| forwards(f, v))).collect())
                    .unwrap_or_default();
                extra.retain(|p| !core.contains(p));
                extra.sort();
                extra.dedup();
                let redundant_hyps = self.redundant_class_hypotheses(id, f, &core);
                let target = self.central_successor_for_key(core, extra, seed_src);
                let prev = self.contexts[id].successors.insert(f, target);
                if prev != Some(target) {
                    // New / re-targeted edge: the r-Succ cross-step must offer it
                    // the reach set (see `rsucc_edges_grew`).
                    self.contexts[id].rsucc_edges_grew = true;
                    // New target (first push or fact-core growth): send the full
                    // set so the new context's edge records every pushed
                    // predicate.
                    for p in &raw {
                        let q = p.apply(&|v| forwards(f, v));
                        if redundant_hyps.contains(&q) {
                            continue;
                        }
                        self.msgs.push_back(Msg::Succ {
                            from: pack_msg_context(id),
                            f,
                            p: q,
                            target: pack_msg_context(target),
                        });
                    }
                } else {
                    // Same target (hypothesis-only growth): send just the new
                    // triggers so the target gains their edge bookkeeping and
                    // hypothesis clauses.
                    for p in &new_by_f[&f] {
                        let q = p.apply(&|v| forwards(f, v));
                        if redundant_hyps.contains(&q) {
                            continue;
                        }
                        self.msgs.push_back(Msg::Succ {
                            from: pack_msg_context(id),
                            f,
                            p: q,
                            target: pack_msg_context(target),
                        });
                    }
                }
            }
        }
        // ---- r-Succ forward push (KM_RSUCC) ----
        // Forward this context's CENTRAL reachability facts (`__trans/__chain(x)`)
        // to every successor as edge-conditioned neighbour facts `reach(y)`.  This
        // is the missing step for transitive+inverse reconstruction: a successor
        // `h` needs its predecessor's `reach` visible as `reach(y)` to fire e.g.
        // `reach(y) ∧ hp(x,y) → reach(x)` across the inverse back-edge `hp(x,y)`
        // it already receives.  Pushed via the ordinary Succ message (so the
        // target gains the hypothesis `reach(y) → reach(y)` AND records `reach(y)`
        // in this edge's pushed set).  Soundness under the shared-successor central
        // strategy: the successor's conclusion is conditioned on `reach(y)` in its
        // body, and the Pred routing sends it back ONLY to predecessor edges whose
        // pushed set contains `reach(y)` — i.e. only to predecessors that actually
        // vouched for `reach`; a co-sharing predecessor that did not is unaffected.
        if self.sig.rsucc && !self.contexts[id].rsucc_pool.is_empty() {
            // Semi-naive: extend the persistent reach set from only the
            // `rsucc_pool` entries appended since the last scan (`rsucc_hwm`).
            // Because `rsucc_pool` is append-only and its reach extraction never
            // consults `clause_keys`, the accumulated `rsucc_reach` is exactly
            // the ordered-unique list the former full rescan produced, so the
            // reach × successor cross-product below (still gated by
            // `pushed_rsucc`) emits an identical set and order of Succ messages.
            {
                // Immutable pass: gather the reach predicates from only the new
                // pool tail (in pool order, duplicates tolerated by the fold).
                let new_reach = {
                    let ctx = &self.contexts[id];
                    let arena = &self.cc_arena[ctx.root as usize];
                    rsucc_reach_tail(arena, &ctx.rsucc_pool[ctx.rsucc_hwm..], &self.sig)
                };
                // Mutable pass: fold the tail into the persistent ordered-unique
                // accumulator (first occurrence wins, matching a full rescan).
                let ctx = &mut self.contexts[id];
                fold_reach_unique(&mut ctx.rsucc_reach, &mut ctx.rsucc_reach_set, new_reach);
                ctx.rsucc_hwm = ctx.rsucc_pool.len();
            }
            // Semi-naive cross-product DRIVER gate: run the `successors × reach`
            // sweep only on a genuine delta — reach grew, or a successor edge was
            // added/re-targeted since the last sweep.  When neither holds, every
            // current edge already has `hwm == rsucc_reach.len()` (the prior sweep
            // advanced it), so `rsucc_cross_step` would fire nothing; skipping it
            // drops only the O(|successors|) hwm scan + the `successors` Vec
            // allocation on the (common) rounds a context is re-dirtied by
            // unrelated predecessor / Pred churn.  Because `successors` is
            // insert-only, `rsucc_edges_grew` can only over-approximate growth, so
            // the guard never skips a round that would fire — the emitted
            // `Msg::Succ` set/order (hence the fixpoint) is identical to running
            // the sweep unconditionally.
            let reach_len = self.contexts[id].rsucc_reach.len();
            let run =
                self.contexts[id].rsucc_edges_grew || reach_len > self.contexts[id].rsucc_offered;
            if run {
                let successors: Vec<(Term, usize)> = self.contexts[id]
                    .successors
                    .iter()
                    .map(|(&f, &t)| (f, t))
                    .collect();
                // Semi-naive cross-product: for each successor edge scan only the
                // reach preds it has not yet been offered (`reach[hwm(edge)..]`),
                // still gated by `pushed_rsucc`.  `rsucc_reach` only grew in the
                // scan above (not in this loop) so its length is stable;
                // `rsucc_cross_step` reproduces the former full `successors ×
                // reach` rescan's fired triples and order exactly (see its
                // doc-comment).  Disjoint field borrows let it read `rsucc_reach`
                // while mutating the two maps.
                // Mark the new reach entries that the ground context holds as
                // unconditional facts (KM_RSUCC_KEEP_GROUND_UNITS=1 keeps them).
                if self.sig.individual_labels_every_edge
                    && !keep_ground_units()
                {
                    let have = self.contexts[id].rsucc_reach_unit.len();
                    let marks: Vec<bool> = match self.ground_ctx {
                        Some(g) => self.contexts[id].rsucc_reach[have..reach_len]
                            .iter()
                            .map(|&p| matches!(p, Pred::Concept { t, .. } if is_individual(t)) && self.ground_unit(g, p))
                            .collect(),
                        None => vec![false; reach_len - have],
                    };
                    self.contexts[id].rsucc_reach_unit.extend(marks);
                }
                let fired = {
                    let sig = &self.sig;
                    let ctx = &mut self.contexts[id];
                    rsucc_cross_step(
                        sig,
                        &successors,
                        &ctx.rsucc_reach,
                        &mut ctx.rsucc_pair_reach_hwm,
                        &mut ctx.pushed_rsucc,
                        &ctx.rsucc_reach_unit,
                    )
                };
                // Every current edge is now offered `rsucc_reach[..reach_len]`;
                // record it so the next round can skip an unchanged sweep.
                self.contexts[id].rsucc_offered = reach_len;
                self.contexts[id].rsucc_edges_grew = false;
                let demand = self.demand_active();
                for (f, target, p) in fired {
                    let psigma = p.apply(&|v| forwards(f, v)); // reach(x) -> reach(y)
                    // Hold back a label of an individual until the target
                    // needs it (Lean `CBRSuccClosure.DemandView.deferred`).
                    if demand {
                        if let Pred::Concept { iri, t } = psigma {
                            if is_individual(t)
                                && Some(target) != self.ground_ctx
                                && !self.sig.label_always.get(iri as usize).copied().unwrap_or(true)
                                && !self.contexts[target].demand_needs.contains(&(iri, t))
                                && !self.contexts[target].demand_needs.contains(&(DEMAND_ALL, t))
                            {
                                self.contexts[target].demand_deferred.entry((iri, t)).or_default().push((id, f, psigma));
                                continue;
                            }
                        }
                    }
                    self.msgs.push_back(Msg::Succ {
                        from: pack_msg_context(id),
                        f,
                        p: psigma,
                        target: pack_msg_context(target),
                    });
                }
            }
        } else if self.contexts[id].rsucc_reach.is_empty() {
            // No reach predicate exists (r-Succ is off or the pool is empty;
            // `rsucc_reach` grows only in the branch above). The
            // `successors × reach` sweep over an empty reach set fires
            // nothing and leaves every edge's hwm at 0 = `rsucc_reach.len()`,
            // so it has already run: record that, as the branch above does
            // after a sweep. Without this, a context that gains a successor
            // edge but never an r-Succ pool entry keeps `rsucc_edges_grew`
            // set at the fixpoint, and its terminal snapshot claims a pending
            // sweep that does not exist (the source-bound closure checkers
            // reject it). No message changes: once reach grows,
            // `reach_len > rsucc_offered` (= 0) triggers the sweep and every
            // edge is offered `reach[0..]`, exactly as before.
            self.contexts[id].rsucc_edges_grew = false;
        }
        // ---- Pred ---- (semi-naive).  The Pred-eligible clauses live in
        // `pred_pool` (function-free, predicate-only head — built when a clause is
        // worked off, see `saturate`). The pool is an append-only derivation log,
        // but only entries still present in `clause_keys` may be pushed. This
        // mirrors Sequoia's `predClausesOnLastRound.removeRedundant`: an
        // intermediate clause back-subsumed before the end-of-round push is not
        // sent to predecessors. A `(clause, edge)`
        // covered-check `c.body ⊆ pushed[edge]` can only flip from fail to pass
        // when `pushed[edge]` gains a predicate, so we re-check a pair only when
        // the clause is new (index ≥ `pred_hwm`) or the edge's pushed-set grew
        // since `edge_seen`.  `pushed_pred` still dedups actual sends.  This
        // replaces the per-propagate full `worked_off × predecessors` rescan that
        // dominated runtime on existential-rich ontologies.
        let mut to_send: Vec<((usize, Term), u32)> = Vec::new();
        let mut pred_checks = 0u64;
        let ground_sender = Some(id) == self.ground_ctx;
        let new_edge_seen: Vec<((usize, Term), usize)>;
        {
            let ctx = &self.contexts[id];
            let arena = &self.cc_arena[ctx.root as usize];
            let hwm = ctx.pred_hwm;
            // edges with a freshness flag (pushed-set grew since last scan)
            let edges: Vec<(&(usize, Term), &HashSet<Pred>, bool)> = ctx
                .predecessors
                .iter()
                .map(|(e, pushed)| {
                    let seen = *ctx.edge_seen.get(e).unwrap_or(&0);
                    (e, pushed, pushed.len() > seen)
                })
                .collect();
            // Distinct source contexts and per-source freshness for the
            // ground-sender (r-Pred) path: a source is dirty when any of its
            // individual-labelled edges gained a pushed predicate.
            let mut sources: Vec<(usize, Term, bool)> = Vec::new();
            // Ground sender: per source context u, the positions in `edges`
            // of its individual-labelled edges.
            let mut source_edges: HashMap<usize, Vec<usize>> = HashMap::default();
            let mut bound_of: HashMap<usize, Term> = HashMap::default();
            if ground_sender && !pair_r2() {
                let all = !self.nom_table.borrow().is_empty();
                for (e, _, _) in &edges {
                    let b = bound_of.entry(e.0).or_insert(Term::MIN);
                    *b = if all { Term::MAX } else { (*b).max(e.1) };
                }
            }
            if ground_sender {
                for (k, (e, _, dirty)) in edges.iter().enumerate() {
                    source_edges.entry(e.0).or_default().push(k);
                    match sources.iter_mut().find(|(u, _, _)| *u == e.0) {
                        Some(s) => {
                            s.2 |= *dirty;
                            if e.1 < s.1 {
                                s.1 = e.1; // smallest label as the stable representative
                            }
                        }
                        None => sources.push((e.0, e.1, *dirty)),
                    }
                }
            }
            // Positions (in `edges` order) of the edges whose pushed set grew.
            // An old clause is only re-checked against these, so iterating
            // them alone skips exactly the pairs the loop below `continue`s.
            let dirty_edges: Vec<usize> = edges
                .iter()
                .enumerate()
                .filter_map(|(k, (_, _, dirty))| dirty.then_some(k))
                .collect();
            // New clauses are checked against every edge. When there are many
            // of both, index the edges by pushed predicate: an edge can pass
            // only if its pushed set holds the clause's first body atom, so
            // the edges listed under that atom (ascending, i.e. in `edges`
            // order) are exactly the ones whose full check can succeed, and
            // the sends keep their order.
            let new_clauses = ctx.pred_pool_len().saturating_sub(hwm);
            let total_pushed: usize = edges.iter().map(|(_, pushed, _)| pushed.len()).sum();
            let edges_by_pred: Option<HashMap<&Pred, Vec<usize>>> = (new_clauses
                .saturating_mul(edges.len())
                > total_pushed.saturating_mul(4).saturating_add(4096))
            .then(|| {
                let mut index: HashMap<&Pred, Vec<usize>> = HashMap::default();
                for (k, (_, pushed, _)) in edges.iter().enumerate() {
                    for p in pushed.iter() {
                        index.entry(p).or_default().push(k);
                    }
                }
                index
            });
            for (i, ci) in ctx.pred_pool_iter().enumerate() {
                // An old clause on a non-ground sender with no grown edge
                // has no pair left to check.
                if !ground_sender && i < hwm && dirty_edges.is_empty() {
                    continue;
                }
                // Back-subsumption removes the arena id from `clause_keys`.
                // Skipping it here is not an inference change: the retained
                // strengthening entails the dead clause and is itself eligible
                // for this round's Pred push.
                if !ctx.has_clause(ci) {
                    continue;
                }
                let c = &arena[ci as usize];
                let new_clause = i >= hwm;
                // r-Pred (ground sender, x-free clauses): each body atom may be
                // discharged over a DIFFERENT individual-labelled edge of the
                // same source u (the paper's ⟨u, v_r, o_i⟩ per A_i), or — when
                // ground — copied verbatim (the C_i) provided u announced its
                // individuals.  Head individuals (e.g. Nom's fresh additional
                // nominals) need no edge: requiring one made every Nom
                // conclusion undeliverable.  Clauses mentioning x keep the
                // per-edge path below: their x is instantiated by the edge
                // label, so each edge yields a different conclusion.
                if ground_sender && !cc_mentions_x(c) {
                    for &(u, label, dirty_u) in &sources {
                        if !new_clause && !dirty_u {
                            continue;
                        }
                        pred_checks += 1;
                        // Every body atom must be DISCHARGED over u's edge
                        // labelled by that atom's individual (the paper's
                        // ⟨u, v_r, o_i⟩ per A_i, multi-edge per source), and
                        // every individual the clause mentions must be one u
                        // has announced (an edge per individual) — EXCEPT
                        // additional nominals (id ≥ nom_base), which no
                        // context can have announced: they are exactly what
                        // the Nom conclusions carry back.  Without the
                        // announcement guard, body-empty ground facts pass
                        // the discharge check vacuously and spray to every
                        // context with any root edge (livelock on ABox-heavy
                        // ontologies: ore_ont_10594, ~1900 individuals).
                        // Looser variants tried and rejected: verbatim C_i
                        // copies (announced-only) and no head filter — both
                        // unbounded on 10594.
                        let mut ok = true;
                        for b in &c.body {
                            let mut inds: Vec<Term> = Vec::new();
                            pred_inds(b, &mut inds);
                            // An individual-free body atom is a predecessor
                            // label `B(y)` offered over the root edges of u
                            // (`offer_root_reach`): it is discharged when one
                            // of u's edges carries it.
                            let discharged = if inds.is_empty() {
                                source_edges
                                    .get(&u)
                                    .is_some_and(|ks| ks.iter().any(|&k| edges[k].1.contains(b)))
                            } else {
                                inds.iter().any(|o| {
                                    ctx.predecessors
                                        .get(&(u, *o))
                                        .map_or(false, |s| s.contains(b))
                                })
                            };
                            if !discharged {
                                ok = false;
                                break;
                            }
                        }
                        if ok {
                            let mut inds: Vec<Term> = Vec::new();
                            for p in &c.body {
                                pred_inds(p, &mut inds);
                            }
                            for l in &c.head {
                                lit_inds(l, &mut inds);
                            }
                            let announced = |o: Term| {
                                o >= self.nom_base || ground_guard_off() || ctx.predecessors.contains_key(&(u, o))
                            };
                            ok = inds.iter().all(|&o| announced(o))
                                || (eq_announce()
                                    && inds.iter().any(|o| ctx.predecessors.contains_key(&(u, *o)))
                                    && if eq_closure_announce() {
                                        in_announced_interface(c, announced, bound_of.get(&u).copied().unwrap_or(Term::MIN))
                                    } else {
                                        ground_unit_equality(c)
                                    });
                        }
                        if ok {
                            let edge = (u, label);
                            let sent = ctx
                                .pushed_pred
                                .get(&edge)
                                .map_or(false, |s| s.contains(&(i as u32)));
                            if !sent {
                                to_send.push((edge, i as u32));
                            }
                        }
                    }
                    continue;
                }
                // (old clause, unchanged edge): already checked at this
                // edge's pushed-length — only grown edges are visited.
                let candidates: Option<&[usize]> = if new_clause {
                    match (&edges_by_pred, c.body.first()) {
                        (Some(index), Some(first)) => {
                            Some(index.get(first).map_or(&[][..], Vec::as_slice))
                        }
                        _ => None,
                    }
                } else {
                    Some(dirty_edges.as_slice())
                };
                let checked = candidates.map_or(edges.len(), <[usize]>::len);
                for k in 0..checked {
                    let (edge, pushed, _) = &edges[candidates.map_or(k, |list| list[k])];
                    pred_checks += 1;
                    // Every body atom must be backed by this edge's pushed set
                    // (for the ground context these are the r-Succ hypotheses
                    // — the paper's "same u for every o_i" condition); and a
                    // ground-context clause only flows to a context that has
                    // announced every individual it mentions (an edge per
                    // individual), which keeps ground conclusions from being
                    // sprayed across unrelated contexts.
                    if c.body.iter().all(|b| pushed.contains(b))
                        && (!ground_sender || {
                            let mut inds: Vec<Term> = Vec::new();
                            for p in &c.body {
                                pred_inds(p, &mut inds);
                            }
                            for l in &c.head {
                                lit_inds(l, &mut inds);
                            }
                            inds.iter()
                                .all(|o| ctx.predecessors.contains_key(&(edge.0, *o)))
                        })
                    {
                        let sent = ctx
                            .pushed_pred
                            .get(*edge)
                            .map_or(false, |s| s.contains(&(i as u32)));
                        if !sent {
                            to_send.push((**edge, i as u32));
                        }
                    }
                }
            }
            // Record the pushed length of every edge whose length moved; an
            // unchanged edge already stores it (a missing entry reads as 0).
            new_edge_seen = ctx
                .predecessors
                .iter()
                .filter(|(e, pushed)| *ctx.edge_seen.get(e).unwrap_or(&0) != pushed.len())
                .map(|(e, pushed)| (*e, pushed.len()))
                .collect();
        }
        self.stat_pred_checks += pred_checks;
        self.contexts[id].pred_hwm = self.contexts[id].pred_pool_len();
        for (e, len) in new_edge_seen {
            self.contexts[id].edge_seen.insert(e, len);
        }
        if !self.stat_pred_out_by_ctx.is_empty() && !to_send.is_empty() {
            if self.stat_pred_out_by_ctx.len() <= id {
                self.stat_pred_out_by_ctx.resize(id + 1, 0);
            }
            self.stat_pred_out_by_ctx[id] += to_send.len() as u64;
        }
        self.subscribe_merge_individuals(id);
        self.offer_root_reach(id);
        for (edge, pool_idx) in to_send {
            self.contexts[id]
                .pushed_pred
                .entry(edge)
                .or_default()
                .insert(pool_idx);
            self.msgs.push_back(Msg::Pred {
                to: pack_msg_context(edge.0),
                from: pack_msg_context(id),
                edge_label: edge.1,
                pool_idx,
            });
        }
    }

    /// Exchange cut (docs/PER-CONTEXT-ORDERING.md section 14): the r-Succ
    /// push of the maximal ground atom `a` of clause `c = Γ → Δ ∨ a` of
    /// context `id` to the ground context is unnecessary when the ground
    /// context holds a worked-off clause `e` that strengthens `c` modulo the
    /// hypotheses of `id`: every head literal of `e` is a head literal of `c`,
    /// and every body atom of `e` is a hypothesis `id` pushed to the ground
    /// context that is a body atom of `c` or a merge hypothesis `K(o)` of
    /// `id` with a body-free bridge `⊤ → Δ'' ∨ x ≈ o` of `id` whose other
    /// literals are head literals of `c` other than `a` (Join case 3 read as
    /// the clause `⊤ → Δ'' ∨ K(o)`). Every clause the receiver delivers
    /// verbatim is such an `e` for itself. Because the literal order is the
    /// same in both contexts, a model of the receiver in which `c` produces
    /// `a` makes the body of `e` true and every head literal of `e` other
    /// than `a` false and smaller than `a`, so the ground model built under
    /// the receiver's true hypotheses satisfies `e` only through `a`
    /// (`lean/ContextCalculus/ExchangeCut.lean`, `cut_exchange_complete`).
    /// The check is monotone: the ground context removes `e` only for a
    /// strengthening, which again strengthens `c` modulo the hypotheses.
    /// `KM_NO_EXCHANGE_CUT` disables it (diagnostic); the cut is off under
    /// the experimental root-dependent orders (`KM_ROOT_ORDERED`,
    /// `KM_ROOT_ONLY_INCOMP`), where the two contexts' orders differ.
    /// The `KM_DIAG_LOOP` report (see `diag_loop`).
    fn report_loop_diag(&self) {
        if !diag_loop() {
            return;
        }
        let covers = DIAG_CUT_COVERS.with(|v| std::mem::take(&mut *v.borrow_mut()));
        let Some(g) = self.ground_ctx else {
            eprintln!("KM_DIAG_LOOP ground=none cut_hits={}", covers.len());
            return;
        };
        let gctx = &self.contexts[g];
        let garena = &self.cc_arena[gctx.root as usize];
        let mut uniq = covers.clone();
        uniq.sort_unstable();
        uniq.dedup();
        let covers_deleted = uniq.iter().filter(|&&ei| !gctx.has_clause(ei)).count();
        let mut seen: HashSet<Pred> = HashSet::default();
        let (mut hyps, mut hyps_deleted) = (0usize, 0usize);
        for set in gctx.predecessors.values() {
            for h in set {
                if !seen.insert(*h) {
                    continue;
                }
                hyps += 1;
                let present = gctx.worked_off().iter().any(|ci| {
                    let c = &garena[ci as usize];
                    gctx.has_clause(ci as u32)
                        && c.body.len() == 1
                        && c.body[0] == *h
                        && c.head.len() == 1
                        && c.head[0] == Lit::P(*h)
                });
                if !present {
                    hyps_deleted += 1;
                }
            }
        }
        eprintln!(
            "KM_DIAG_LOOP cut_hits={} covers={} covers_deleted={} hypotheses={} hypotheses_deleted={}",
            covers.len(),
            uniq.len(),
            covers_deleted,
            hyps,
            hyps_deleted
        );
    }

    fn rsucc_covered(&self, id: usize, c: &ContextClause, a: &Pred) -> bool {
        if !exchange_cut_on() || !a.is_ground() {
            return false;
        }
        let Some(g) = self.ground_ctx else { return false };
        if g == id {
            return false;
        }
        let gctx = &self.contexts[g];
        let garena = &self.cc_arena[gctx.root as usize];
        let u = &self.contexts[id];
        let uarena = &self.cc_arena[u.root as usize];
        let target = Lit::P(*a);
        let rest_in_c = |l: &Lit| *l != target && c.head.contains(l);
        // A hypothesis `id` pushed to the ground context: an edge `(id, o)`
        // whose pushed set holds `h`.
        let pushed = |h: &Pred| {
            let mut inds: Vec<Term> = Vec::new();
            pred_inds(h, &mut inds);
            inds.iter().any(|&o| gctx.predecessors.get(&(id, o)).is_some_and(|set| set.contains(h)))
        };
        let body_ok = |h: &Pred| {
            if !pushed(h) {
                return false;
            }
            if c.body.contains(h) {
                return true;
            }
            let Pred::Concept { iri, t: o } = *h else { return false };
            if !is_individual(o)
                || !u.merge_hyp_inds.contains(&o)
                || !u.core.contains(&Pred::Concept { iri, t: X })
            {
                return false;
            }
            let bl = Lit::Eq { s: o, t: X };
            u.bridge(o).iter().any(|bi| {
                if !u.has_clause(bi) {
                    return false;
                }
                let b = &uarena[bi as usize];
                b.body.is_empty() && b.head.iter().all(|l| *l == bl || rest_in_c(l))
            })
        };
        let mut seen: Vec<Pred> = Vec::new();
        for l in &c.head {
            let Lit::P(p) = *l else { continue };
            if !p.is_ground() || seen.contains(&p) {
                continue;
            }
            seen.push(p);
            for ei in gctx.max_head_pred(p).iter() {
                if !gctx.has_clause(ei) {
                    continue;
                }
                let e = &garena[ei as usize];
                if cc_mentions_x(e) || !e.head.iter().all(|l| c.head.contains(l)) {
                    continue;
                }
                if e.body.iter().all(&body_ok) {
                    if diag_loop() {
                        DIAG_CUT_COVERS.with(|v| v.borrow_mut().push(ei));
                    }
                    return true;
                }
            }
        }
        if diag_cut() {
            eprintln!(
                "KM_DIAG_CUT miss ctx={} root={} a={:?} body={:?} head={:?}",
                id, u.root, a, c.body, c.head
            );
        }
        false
    }

    /// The rank bound `m` of the ranked R3 (docs/PER-CONTEXT-ORDERING.md
    /// section 11) for receiver `u` of the ground context `g`: the largest
    /// individual `u` announced (an individual-labelled edge), or every
    /// individual once additional nominals exist (they count as announced
    /// for every receiver, so the bound must cover them). `Term::MIN` under
    /// the diagnostic `KM_CONTEXT_PAIR_R2` (the guard of 7c238e52).
    fn rank_bound(&self, g: &Context, u: usize) -> Term {
        if pair_r2() {
            return Term::MIN;
        }
        if !self.nom_table.borrow().is_empty() {
            return Term::MAX;
        }
        g.predecessors
            .keys()
            .filter(|(src, o)| *src == u && is_individual(*o))
            .map(|&(_, o)| o)
            .max()
            .unwrap_or(Term::MIN)
    }

    /// Merge hypotheses (docs/NOMINALS-CB.md section 10): a query context
    /// `u` with core `K(x)` whose element may be the individual `o` (a
    /// body-free merge clause `⊤ → Δ'' ∨ x ≈ o`, the Join case 3 bridge)
    /// pushes the hypotheses `K(o) → K(o)` to the ground context, on the
    /// edge labelled `o`. Side condition (*) blocks every r-Succ push of
    /// such a context, and a query context has no predecessor that could
    /// carry its labels to `o` (an ordinary context's merge `f(x) ≈ o` reaches
    /// its predecessor, which rewrites `f(x)` to `o` and pushes the ground
    /// atoms itself), so without these hypotheses the ground context never
    /// reasons under the assumption that `o` is an instance of the query
    /// (seed r1600, `tests/merge_hypotheses.rs`). The ground context returns
    /// its conclusions `K(o) ∧ Γ → Δ` with the body atom `K(o)` copied
    /// verbatim (no clause of `u` has `K(o)` maximal), and Join case 3
    /// resolves `K(o)` against the core clause `⊤ → K(x)` and the bridge.
    fn merge_hypotheses(&mut self, id: usize) -> Vec<(Pred, Term)> {
        if Some(id) == self.ground_ctx
            || !self.contexts[id].root
            || self.ont.individuals.is_empty()
            || !merge_hypotheses_on()
        {
            return Vec::new();
        }
        let bridges = self.contexts[id].bridge_keys();
        let mut out: Vec<(Pred, Term)> = Vec::new();
        for o in bridges {
            if self.contexts[id].merge_hyp_inds.contains(&o) {
                continue;
            }
            let core = self.contexts[id].core.clone();
            let mut atoms: Vec<Pred> = Vec::new();
            for p in &core {
                let plain = |t: Term| t == X || is_individual(t);
                let ok = match *p {
                    Pred::Concept { t, .. } => t == X,
                    Pred::Role { s, t, .. } => (s == X || t == X) && plain(s) && plain(t),
                };
                if !ok {
                    continue;
                }
                let a = p.apply(&|v| if v == X { o } else { v });
                // Exchange cut for the Join case 3 clause `⊤ → Δ'' ∨ K(o)`
                // (docs/PER-CONTEXT-ORDERING.md section 14): the hypothesis
                // is not needed when the ground context already covers that
                // clause for some bridge of `o`, typically by
                // `K(o') → K(o) ∨ Φ` for a bridge `o` that the receiver
                // derived from the bridge of `o'` and `o ≈ o' ∨ Φ`.
                if self.merge_hypothesis_covered(id, o, a) {
                    continue;
                }
                atoms.push(a);
            }
            self.contexts[id].merge_hyp_inds.push(o);
            for a in atoms {
                let mut inds: Vec<Term> = Vec::new();
                pred_inds(&a, &mut inds);
                for i in inds {
                    out.push((a, i));
                }
            }
        }
        out
    }

    /// Whether the merge hypothesis `a = K(o)` of query context `id` is
    /// covered (`rsucc_covered`) for the clause `⊤ → Δ'' ∨ K(o)` of some
    /// body-free bridge `⊤ → Δ'' ∨ x ≈ o` of `id`.
    fn merge_hypothesis_covered(&self, id: usize, o: Term, a: Pred) -> bool {
        if !exchange_cut_on() || std::env::var_os("KM_NO_MERGE_CUT").is_some() {
            return false;
        }
        let u = &self.contexts[id];
        let arena = &self.cc_arena[u.root as usize];
        let bl = Lit::Eq { s: o, t: X };
        u.bridge(o).iter().any(|bi| {
            if !u.has_clause(bi) {
                return false;
            }
            let b = &arena[bi as usize];
            if !b.body.is_empty() || !b.head.contains(&bl) {
                return false;
            }
            let head: Vec<Lit> = b.head.iter().map(|l| if *l == bl { Lit::P(a) } else { *l }).collect();
            let v = ContextClause::new(Vec::new(), head, u.root, &self.sig);
            self.rsucc_covered(id, &v, &a)
        })
    }

    /// r-Pred with no `A_i` (arXiv:1805.01396 Table 3, n = 0) for contexts
    /// that are tied to an individual by a merge clause `Γ → Δ ∨ x ≈ o`.
    /// Such a context never opens an r-Succ edge for `o` (side condition (*)
    /// blocks every push while the merge clause holds), so it never announced
    /// `o` and the ground context's body-free conclusions about `o` (e.g. a
    /// fact derived after `o` merged with another individual) could not reach
    /// it; Eq then rewrites them onto `x`. The context subscribes once per
    /// individual with an edge that carries no hypotheses: the ground context
    /// sends it exactly the clauses its announced-individual guard admits
    /// (body atoms must still be discharged by pushed hypotheses, so only
    /// body-free ground clauses pass), the existing ones immediately and later
    /// ones from its ordinary r-Pred scan.
    fn subscribe_merge_individuals(&mut self, id: usize) {
        if self.ont.ground_facts.is_empty()
            || Some(id) == self.ground_ctx
            || std::env::var_os("KM_NO_MERGE_SUBSCRIPTION").is_some()
        {
            return;
        }
        let new: Vec<Term> = {
            let ctx = &self.contexts[id];
            let arena = &self.cc_arena[ctx.root as usize];
            let mut out: Vec<Term> = Vec::new();
            for mi in ctx.merge_clauses().iter() {
                if !ctx.has_clause(mi) {
                    continue;
                }
                for l in &arena[mi as usize].head {
                    if let Lit::Eq { s, t } = *l {
                        let o = if is_central(s) && is_individual(t) {
                            t
                        } else if is_central(t) && is_individual(s) {
                            s
                        } else {
                            continue;
                        };
                        if !ctx.merge_subscriptions.contains(&o) && !out.contains(&o) {
                            out.push(o);
                        }
                    }
                }
            }
            out
        };
        if new.is_empty() {
            return;
        }
        let g = self.ground_context();
        for &o in &new {
            self.contexts[id].merge_subscriptions.insert(o);
            self.contexts[g].predecessors.entry((id, o)).or_default();
            self.note_root_label(id, o);
        }
        // Deliver the ground context's current body-free x-free clauses whose
        // individuals this context has all announced (the guard of the
        // ground-sender r-Pred path).
        let mut sends: Vec<((usize, Term), u32)> = Vec::new();
        {
            let gctx = &self.contexts[g];
            let arena = &self.cc_arena[gctx.root as usize];
            for (i, ci) in gctx.pred_pool_iter().enumerate() {
                if !gctx.has_clause(ci) {
                    continue;
                }
                let c = &arena[ci as usize];
                if !c.body.is_empty() || cc_mentions_x(c) {
                    continue;
                }
                let mut inds: Vec<Term> = Vec::new();
                for l in &c.head {
                    lit_inds(l, &mut inds);
                }
                let Some(&label) = inds.iter().find(|o| new.contains(o)) else { continue };
                // Context regime: a ground (in)equality of the clause needs
                // only one announced side (R3, `in_announced_interface`,
                // docs/PER-CONTEXT-ORDERING.md section 8).
                let announced =
                    |o: Term| o >= self.nom_base || ground_guard_off() || gctx.predecessors.contains_key(&(id, o));
                if !inds.iter().all(|&o| announced(o))
                    && !(eq_announce()
                        && if eq_closure_announce() {
                            in_announced_interface(c, announced, self.rank_bound(gctx, id))
                        } else {
                            ground_unit_equality(c)
                        })
                {
                    continue;
                }
                let edge = (id, label);
                if gctx.pushed_pred.get(&edge).is_some_and(|s| s.contains(&(i as u32))) {
                    continue;
                }
                sends.push((edge, i as u32));
            }
        }
        for (edge, pool_idx) in sends {
            self.contexts[g].pushed_pred.entry(edge).or_default().insert(pool_idx);
            self.msgs.push_back(Msg::Pred {
                to: pack_msg_context(edge.0),
                from: pack_msg_context(g),
                edge_label: edge.1,
                pool_idx,
            });
        }
    }

    /// Record that context `id` has an edge labelled `o` to the ground
    /// context (see `Context::root_labels`).
    fn note_root_label(&mut self, id: usize, o: Term) {
        let ctx = &mut self.contexts[id];
        if ctx.root_label_set.insert(o) {
            ctx.root_labels.push(o);
        }
    }

    /// Predecessor labels over root edges (docs/NOMINALS-CB.md section 12).
    /// The ground context reads every element linked to an individual as its
    /// predecessor variable `y`. Its Hyper can only match a body atom `B(z)`
    /// at such an element when `B(y)` is a hypothesis there, and r-Succ as
    /// stated in arXiv:1805.01396 (`Su^r = {B(o), S(y,o), S(o,y)}`) never
    /// provides one, so an at-most at an individual whose filler `B` must
    /// hold at a linked element (`{b} ⊑ ≤1 p.B`, or the frontend's `⊤`
    /// definer filler of `{b} ⊑ ≤1 p`) never fires Nom. With r-Succ on, this
    /// offers every central label `B(x)` of `id` (`rsucc_reach`, the labels
    /// an ordinary successor receives) over each root edge as the hypothesis
    /// `B(y) → B(y)`, exactly as `rsucc_cross_step` does over a successor
    /// edge. The hypothesis is a tautology; r-Pred resolves a ground-context
    /// body atom `B(y)` against a clause of the receiver with `B(x)` maximal,
    /// which exists because the receiver offered `B(y)`.
    fn offer_root_reach(&mut self, id: usize) {
        if !self.sig.rsucc
            || self.sig.rsucc_labels_only
            || self.contexts[id].root_labels.is_empty()
            || root_reach_off()
        {
            return;
        }
        let Some(g) = self.ground_ctx else { return };
        if g == id {
            return;
        }
        let mut fired: Vec<(Term, Pred)> = Vec::new();
        {
            let ctx = &mut self.contexts[id];
            let n = ctx.rsucc_reach.len();
            for &o in &ctx.root_labels {
                let start = ctx.root_reach_hwm.get(&o).copied().unwrap_or(0);
                if start >= n {
                    continue;
                }
                for &p in &ctx.rsucc_reach[start..n] {
                    // Root edges carry central labels only (section 12;
                    // `CBRSuccClosure.isGroundedLabel` is false on a constant
                    // edge). Since labels of individuals share the reach set
                    // (13.1), a label `B(o')` there must not go to the ground
                    // context as a hypothesis (docs/NOMINALS-CB.md 13.3).
                    if root_reach_individuals() || matches!(p, Pred::Concept { t, .. } if is_central(t)) {
                        fired.push((o, p.apply(&|v| forwards(o, v))));
                    }
                }
                ctx.root_reach_hwm.insert(o, n);
            }
        }
        for (o, p) in fired {
            self.msgs.push_back(Msg::Succ {
                from: pack_msg_context(id),
                f: o,
                p,
                target: pack_msg_context(g),
            });
        }
    }

    /// Apply a Succ message: record the edge and add the hypothesis clause.
    /// Returns the target id; the caller saturates and propagates each touched
    /// target once after the whole message batch. Accumulating messages before
    /// saturation mirrors Sequoia's context work queue and avoids replaying an
    /// otherwise identical saturation tail once per incoming edge predicate.
    /// The fixpoint is unchanged: every added clause remains in `todo`, and the
    /// batch-end saturation processes their union before any propagation.
    /// Whether the ground context `g` holds the unconditional fact `→ p`.
    fn ground_unit(&self, g: usize, p: Pred) -> bool {
        let root = self.contexts[g].root;
        let unit = ContextClause::new(vec![], vec![Lit::P(p)], root, &self.sig);
        let (_, existing) = self.cc_lookup(root, &unit);
        existing.is_some_and(|cid| self.contexts[g].has_clause(cid))
    }

    fn apply_succ(&mut self, from: usize, f: Term, p: Pred, target: usize) -> usize {
        // A new edge into a context that needs labels: its source needs them.
        if self.demand_active()
            && !self.contexts[target].demand_needs.is_empty()
            && !self.contexts[target].predecessors.contains_key(&(from, f))
        {
            let needs: Vec<(Iri, Term)> = self.contexts[target].demand_needs.iter().copied().collect();
            for (b, o) in needs {
                self.demand_note(from, b, o);
            }
        }
        // record predecessor edge
        self.contexts[target]
            .predecessors
            .entry((from, f))
            .or_default()
            .insert(p);
        // a new edge / pushed predicate may let existing worked-off clauses be
        // pushed back to this predecessor, so the next propagate must re-scan.
        self.contexts[target].dirty = true;
        // Succ rule: add hypothesis clause p -> p. The batch driver saturates
        // the target unconditionally after all messages have been accumulated:
        // under the central strategy a FACT trigger's hypothesis is subsumed by
        // the core's `-> p` (add_clause returns false), while a disjunctively
        // derived trigger's hypothesis is genuinely new and saturates — its
        // consequences come back conditioned on `p` alone, which is what the
        // per-disjunct cuts need.  Either way the core clauses seeded at
        // context creation still sit in `todo` and must be worked off.
        let root = self.contexts[target].root;
        let c = ContextClause::new(vec![p], vec![Lit::P(p)], root, &self.sig);
        self.add_clause_with_rule(target, c, Some("succ"), None);
        target
    }

    /// Apply a Pred message: back-substitute and add the resulting pred clause /
    /// resolvents. Returns `to`; the caller saturates and propagates it once at
    /// the end of the message batch (see `apply_succ`).
    fn apply_pred(&mut self, to: usize, from: usize, edge_label: Term, pool_idx: u32) -> usize {
        let origin = PredOrigin {
            sender_context_index: from,
            sender_clause_id: self.contexts[from].pred_pool_at(pool_idx as usize),
            edge_label,
        };
        if !self.prof_time {
            let pc = self.pred_payload(from, edge_label, pool_idx);
            return self.apply_pred_payload(to, pc, origin);
        }
        let t = std::time::Instant::now();
        let pc = self.pred_payload(from, edge_label, pool_idx);
        prof_add(&PREDPAYLOAD_NS, t);
        let t = std::time::Instant::now();
        let r = self.apply_pred_payload(to, pc, origin);
        prof_add(&PREDARRIVAL_NS, t);
        r
    }

    /// The sender-side half of a Pred message: back-substitute the sender's
    /// pool entry + core into the pred clause that crosses the edge. Reads only
    /// the (immutable) sender context `from` — `&self`, no mutation — so it is
    /// safe to call for every batched message up front, before any target is
    /// mutated. Isolating this read is what lets `apply_pred_payload` run in
    /// parallel across distinct targets without a sender/target aliasing race on
    /// the sender's append-only `pred_pool`.
    fn pred_payload(&self, from: usize, edge_label: Term, pool_idx: u32) -> PredClause {
        // Back-substitute: y -> x, x -> f(x).  The sender's pool entry and core
        // are immutable once created, so resolving them here reads exactly the
        // snapshot a send-time copy would have carried.
        let from_ctx = &self.contexts[from];
        let arena = &self.cc_arena[from_ctx.root as usize];
        let clause = &arena[from_ctx.pred_pool_at(pool_idx as usize) as usize];
        let f = edge_label;
        let subst = |v: Term| backwards(f, v);
        let mut body: Vec<Pred> = clause.body.iter().map(|p| p.apply(&subst)).collect();
        for p in &from_ctx.core {
            body.push(p.apply(&subst));
        }
        // On a composite edge `f(o)` the images of the sender's atoms over `x`
        // are the premises `A_iσ`; the sender's own ground atoms are the
        // labels `C_i`. An image that coincides with a label stays copyable.
        let mut resolve: Vec<Pred> = Vec::new();
        if is_comp(f) && !pred_copy_all() {
            let mentions_x = |p: &Pred| match *p {
                Pred::Concept { t, .. } => t == X,
                Pred::Role { s, t, .. } => s == X || t == X,
            };
            let senders = clause.body.iter().chain(from_ctx.core.iter());
            let labels: Vec<Pred> = senders.clone().filter(|p| p.is_ground()).copied().collect();
            for p in senders {
                if mentions_x(p) {
                    let image = p.apply(&subst);
                    if !labels.contains(&image) {
                        resolve.push(image);
                    }
                }
            }
            resolve.sort();
            resolve.dedup();
        }
        // Full literals: pool-eligible heads are predicates plus (nominal
        // mode) the individual equality forms; `x ≈ o` crosses as
        // `f(x) ≈ o`, which the receiver's Eq rule then rewrites.
        // Substitution plus the appended sender core can collapse predicates
        // that were distinct before crossing the edge.  PredClause denotes
        // conjunction/disjunction sets, exactly like ContextClause, so
        // normalize here before interning and before the receiver constructs a
        // Cartesian join.  Leaving duplicates in `body` enumerated the same
        // logical premise combination exponentially many times.
        body.sort();
        body.dedup();
        let mut head: Vec<Lit> = clause.head.iter().map(|l| l.apply(&subst)).collect();
        head.sort();
        head.dedup();
        PredClause { body, head, resolve }
    }

    /// The receiver-side half of a Pred message: intern the back-substituted
    /// clause, dedup against prior arrivals, and fire the Pred rule against
    /// `to`'s already-worked-off clauses. Newly added local clauses remain in
    /// `todo`; batch-end saturation both processes them and fires local Pred
    /// against every neighbor clause received in this batch. Mutates only
    /// context `to` (plus the shared arena / intern tables). Returns `to`.
    /// Choose a smaller core with the same unary-source closure. Remove one
    /// predicate at a time so implication cycles retain a generating member.
    /// Only source clauses C(x) -> D(x) are used; ground and neighbor atoms
    /// cannot authorize a deletion. Raw Succ triggers remain unchanged.
    fn minimize_successor_core(&self, core: &mut Vec<Pred>) {
        let mut index = core.len();
        while index > 0 {
            index -= 1;
            let Pred::Concept { iri: target, t: X } = core[index] else { continue };
            let mut known = HashSet::default();
            let mut queue = Vec::new();
            for (other, predicate) in core.iter().enumerate() {
                if other == index { continue }
                if let Pred::Concept { iri, t: X } = *predicate {
                    if known.insert(iri) { queue.push(iri); }
                }
            }
            while let Some(source) = queue.pop() {
                if known.contains(&target) { break }
                for &cid in self.ont.concept_clauses.get(&source).into_iter().flatten() {
                    let clause = &self.ont.clauses[cid];
                    if clause.body.as_slice() != [Pred::Concept { iri: source, t: X }] {
                        continue;
                    }
                    if let [Lit::P(Pred::Concept { iri, t: X })] = clause.head.as_slice() {
                        if known.insert(*iri) { queue.push(*iri); }
                    }
                }
            }
            if known.contains(&target) { core.remove(index); }
        }
    }

    #[cfg(test)]
    fn check_minimal_core_example() {
        let mut sig = Sig::default();
        let cx = |iri, t| Pred::Concept { iri, t };
        let a = cx(sig.concept("A"), X);
        let b = cx(sig.concept("B"), X);
        let c = cx(sig.concept("C"), X);
        let d = cx(sig.concept("D"), X);
        let neighbor = cx(sig.concept("Neighbor"), Y);
        let implications = vec![
            OntologyClause::new(vec![a], vec![Lit::P(b)]),
            OntologyClause::new(vec![b], vec![Lit::P(a)]),
            OntologyClause::new(vec![b], vec![Lit::P(c)]),
            // An implication with an extra premise cannot remove D.
            OntologyClause::new(vec![a, neighbor], vec![Lit::P(d)]),
        ];
        let engine = Engine::new(sig, implications, 0);
        let mut core = vec![a, b, c, d, neighbor];
        engine.minimize_successor_core(&mut core);
        assert_eq!(core, vec![a, d, neighbor]);
        // The retained A generates the removed B and C through source clauses;
        // D and the neighbor survive because the restricted proof cannot
        // establish them from the other central predicates.
    }

    fn apply_pred_payload(&mut self, to: usize, pc: PredClause, origin: PredOrigin) -> usize {
        // Pred batches can grow storage for a long interval before the next
        // saturation boundary. Sample there as well as during clause workoff.
        self.probe_retained_storage();
        let pid = self.intern_pred(pc);
        if self.certificate_history.is_some() {
            if self.pred_origins.len() < self.pred_interned.len() {
                self.pred_origins.resize(self.pred_interned.len(), None);
            }
            self.pred_origins[pid as usize].get_or_insert(origin);
        }
        let msgprof = !self.stat_pred_out_by_ctx.is_empty();
        // Duplicate arrival (same substituted clause already received, e.g. from
        // a successor's pre- and post-growth contexts): everything it could
        // contribute was already derived, so skip the re-derivation.
        if !self.contexts[to].neighbor_pred_seen.insert(pid) {
            if msgprof {
                self.stat_pred_dup_arrival += 1;
            }
            return to;
        }
        for &predicate in &self.pred_interned[pid as usize].body {
            self.contexts[to]
                .neighbor_pred_body_index
                .entry(predicate)
                .or_default()
                .push(pid);
        }
        // Apply Pred rule against worked-off clauses of `to`.
        let root = self.contexts[to].root;
        let results = {
            let pc = &self.pred_interned[pid as usize];
            self.pred_from_neighbor(to, pc, root)
        };
        if msgprof {
            if results.is_empty() {
                self.stat_pred_empty_join += 1;
            }
            self.stat_pred_conclusions += results.len() as u64;
        }
        for r in results {
            let evidence = self.pred_rule_evidence(to, &[pid], None, &r, root);
            let fresh = self.add_clause_with_rule(to, r, Some("pred-arrival"), evidence);
            if msgprof && fresh {
                self.stat_pred_conclusions_new += 1;
            }
        }
        to
    }

    /// Pred rule for a freshly received neighbor pred clause: resolve its
    /// body predicates against worked-off clauses of context `id`. Ground
    /// body atoms (nominal mode) resolve like the others when a provider
    /// exists and are otherwise copied verbatim to the resolvent body (the
    /// C_i of arXiv:1805.01396 Pred / r-Pred).
    ///
    /// Sequoia's `Rules.Pred` enumerates the full Cartesian product and retains
    /// only its strengthening antichain. We compute exactly that antichain as a
    /// left-deep join: after each premise, remove redundant partial unions before
    /// joining the next premise. If partial P strengthens Q, then P union R
    /// strengthens Q union R for every choice R from all remaining premises.
    /// Consequently every extension pruned here has a stronger extension in the
/// final product. This changes join order and allocation only, not the Pred
    /// conclusions admitted to the context fixpoint.
    fn pred_from_neighbor(&self, id: usize, pc: &PredClause, root: bool) -> Vec<ContextClause> {
        self.pred_from_neighbor_ordered(id, pc, root, pred_join_wide_first())
    }

    fn pred_from_neighbor_ordered(
        &self, id: usize, pc: &PredClause, root: bool, wide_first: bool,
    ) -> Vec<ContextClause> {
        let ctx = &self.contexts[id];
        let arena = &self.cc_arena[root as usize];
        let mut ground: Vec<Pred> = Vec::new();
        let mut candidates: Vec<Vec<(usize, Pred)>> = Vec::with_capacity(pc.body.len());
        for &bp in &pc.body {
            let mut v = Vec::new();
            v.extend(ctx.max_head_pred(bp).iter().map(|ci| (ci as usize, bp)));
            if v.is_empty() {
                if pc.copies_verbatim(bp) {
                    ground.push(bp);
                    continue;
                }
                return Vec::new(); // a body predicate has no provider: no resolvent
            }
            candidates.push(v);
        }
        trace_pred_product("arrival", id, None, pc, &ground, &candidates);
        // A smaller dimension first normally minimizes the live partial
        // antichain. Dimension order cannot affect the set union represented by
        // a complete selection from the Cartesian product.
        order_pred_dimensions(&mut candidates, wide_first);

        let Some(head) = self.filter_head(pc.head.clone()) else {
            return Vec::new();
        };
        let sigs = &self.cc_sig[root as usize];
        let can_prune = sigs.len() == arena.len();
        let seed = ContextClause::new(ground, head, root, &self.sig);
        if can_prune && ctx.fwd_subsumed(arena, sigs, &seed, None) {
            return Vec::new();
        }
        let mut partials = vec![seed];
        let trace_join = pred_join_trace_enabled();
        for (stage, dimension) in candidates.into_iter().enumerate() {
            let mut next = PredResultBuffer::default();
            let mut pairs = 0u64;
            for partial in partials {
                for &(ci, matched) in &dimension {
                    let provider = &arena[ci];
                    let body = merge_sorted_unique(&partial.body, &provider.body, None);
                    let head =
                        merge_sorted_unique(&partial.head, &provider.head, Some(Lit::P(matched)));
                    if let Some(head) = self.filter_head(head) {
                        let candidate =
                            ContextClause::from_sorted_unique(body, head, root, &self.sig);
                        if !can_prune || !ctx.fwd_subsumed(arena, sigs, &candidate, None) {
                            push_nonredundant_pred_result(&mut next, candidate);
                        }
                    }
                    if trace_join {
                        pairs = pairs.saturating_add(1);
                        if pairs >= 65_536 && pairs.is_power_of_two() {
                            trace_pred_join_progress(id, stage, dimension.len(), pairs, &next);
                        }
                    }
                }
            }
            if trace_join {
                trace_pred_join_progress(id, stage, dimension.len(), pairs, &next);
            }
            partials = next.into_vec();
            if partials.is_empty() {
                break;
            }
        }
        partials
    }

    fn find_pred_provider_path(
        &self,
        root: bool,
        target: &ContextClause,
        dimensions: &[Vec<(u32, Pred)>],
        index: usize,
        current: ContextClause,
        chosen: &mut Vec<(u32, Pred)>,
    ) -> Option<Vec<(u32, Pred)>> {
        if index == dimensions.len() {
            return (current.body == target.body && current.head == target.head)
                .then(|| chosen.clone());
        }
        let arena = &self.cc_arena[root as usize];
        for &(clause_id, matched) in &dimensions[index] {
            let provider = &arena[clause_id as usize];
            // The provider's body is kept whole, as in production Pred
            // (`pred_from_neighbor`, `merge_sorted_unique(.., None)`): omitting
            // `matched` from it let a hypothesis `p → p` "resolve" `p` away and
            // record a provider path production never took
            // (docs/CB-RUST-REFINEMENT.md, ore_ont_5404 event 11453).
            let body = merge_sorted_unique(&current.body, &provider.body, None);
            let head = merge_sorted_unique(&current.head, &provider.head, Some(Lit::P(matched)));
            let Some(head) = self.filter_head(head) else {
                continue;
            };
            if head.iter().any(|literal| !target.head.contains(literal)) {
                continue;
            }
            chosen.push((clause_id, matched));
            let next = ContextClause::from_sorted_unique(body, head, root, &self.sig);
            if let Some(path) =
                self.find_pred_provider_path(root, target, dimensions, index + 1, next, chosen)
            {
                return Some(path);
            }
            chosen.pop();
        }
        None
    }

    /// Reconstruct one exact provider path for a live Pred conclusion. This is
    /// used only while retaining certification history. It follows the same
    /// left-deep resolution semantics as production and prunes any partial
    /// head that already contains a literal absent from the target.
    fn pred_rule_evidence(
        &self,
        id: usize,
        candidate_payload_ids: &[u32],
        pinned: Option<(u32, Pred)>,
        target: &ContextClause,
        root: bool,
    ) -> Option<CbLiveRuleEvidence> {
        let ctx = &self.contexts[id];
        for &payload_id in candidate_payload_ids {
            let payload = self.pred_interned.get(payload_id as usize)?;
            let origin = self
                .pred_origins
                .get(payload_id as usize)
                .and_then(|origin| *origin)?;
            let mut ground = Vec::new();
            let mut dimensions = Vec::new();
            let mut possible = true;
            for &body_predicate in &payload.body {
                if let Some((side_clause_id, pinned_predicate)) = pinned {
                    if body_predicate == pinned_predicate {
                        dimensions.push(vec![(side_clause_id, body_predicate)]);
                        continue;
                    }
                }
                let providers: Vec<(u32, Pred)> = ctx
                    .max_head_pred(body_predicate)
                    .iter()
                    .map(|clause_id| (clause_id, body_predicate))
                    .collect();
                if providers.is_empty() {
                    if payload.copies_verbatim(body_predicate) {
                        ground.push(body_predicate);
                    } else {
                        possible = false;
                        break;
                    }
                } else {
                    dimensions.push(providers);
                }
            }
            if !possible {
                continue;
            }
            dimensions.sort_by_key(Vec::len);
            let Some(head) = self.filter_head(payload.head.clone()) else {
                continue;
            };
            let initial = ContextClause::new(ground, head, root, &self.sig);
            let Some(path) = self.find_pred_provider_path(
                root,
                target,
                &dimensions,
                0,
                initial,
                &mut Vec::new(),
            ) else {
                continue;
            };
            return Some(CbLiveRuleEvidence::Pred {
                sender_context_index: origin.sender_context_index,
                sender_clause_id: origin.sender_clause_id,
                edge_label: origin.edge_label,
                payload: CbLiveClause {
                    body: payload.body.iter().copied().map(Into::into).collect(),
                    head: payload.head.iter().copied().map(Into::into).collect(),
                },
                provider_clause_ids: path.iter().map(|(clause_id, _)| *clause_id).collect(),
                matched_predicates: path
                    .into_iter()
                    .map(|(_, predicate)| predicate.into())
                    .collect(),
            });
        }
        None
    }

    fn pred_local_rule_evidence(
        &self,
        id: usize,
        side_clause_id: u32,
        matched: Pred,
        target: &ContextClause,
        root: bool,
    ) -> Option<CbLiveRuleEvidence> {
        let payload_ids = self.contexts[id].neighbor_pred_body_index.get(&matched)?;
        self.pred_rule_evidence(
            id,
            payload_ids,
            Some((side_clause_id, matched)),
            target,
            root,
        )
    }

    // ------------------------------ driver ---------------------------------

    /// All queryable (non-internal, or inert-role ABox probe; non-Nothing)
    /// concepts, i.e. the default query set.
    pub fn named_queries(&self) -> Vec<Iri> {
        (0..self.sig.concept_names.len() as Iri)
            .filter(|&i| self.sig.is_query_concept(i) && !self.sig.is_nothing_concept(i))
            .collect()
    }

    pub fn run(&mut self) {
        let named = self.named_queries();
        self.run_for(&named);
    }

    /// Classify exactly the given query concepts (seed one root context each,
    /// then run the inter-context message fixpoint).  Each query's subsumptions
    /// are independent of which other queries are co-classified -- the shared
    /// successor context is only an optimisation -- so classifying a subset is
    /// sound and yields identical results for those concepts.  This is what lets
    /// classification be parallelised across disjoint concept chunks.
    /// KM_MSGPROF diagnostic: which contexts emit the Pred traffic.  Prints the
    /// `n` heaviest senders with the shape that explains the volume
    /// (`pool` x `preds` is the per-round upper bound on a sender's fan-out).
    /// Inert unless `KM_MSGPROF` armed `stat_pred_out_by_ctx`.
    fn report_pred_pressure(&self, n: usize) {
        if self.stat_pred_out_by_ctx.is_empty() {
            return;
        }
        let mut rank: Vec<(u64, usize)> = self
            .stat_pred_out_by_ctx
            .iter()
            .enumerate()
            .filter(|&(_, &v)| v > 0)
            .map(|(i, &v)| (v, i))
            .collect();
        rank.sort_unstable_by(|a, b| b.cmp(a));
        let total: u64 = rank.iter().map(|&(v, _)| v).sum();
        eprintln!(
            "KM_MSGPROF arrivals dup={} empty_join={} conclusions={} conclusions_new={} ({:.2}% new) | arena[succ]={} arena[root]={} pred_interned={} ctx_clause_slots={}",
            self.stat_pred_dup_arrival,
            self.stat_pred_empty_join,
            self.stat_pred_conclusions,
            self.stat_pred_conclusions_new,
            100.0 * self.stat_pred_conclusions_new as f64
                / self.stat_pred_conclusions.max(1) as f64,
            self.cc_arena[0].len(),
            self.cc_arena[1].len(),
            self.pred_interned.len(),
            self.contexts.iter().map(|c| c.clause_keys_len()).sum::<usize>(),
        );
        for &(sent, id) in rank.iter().take(n) {
            let c = &self.contexts[id];
            eprintln!(
                "KM_MSGPROF sender ctx={} root={} query={:?} pred_sent={} ({:.1}%) pool={} preds={} wo={} core={}",
                id,
                c.root,
                c.query,
                sent,
                100.0 * sent as f64 / total.max(1) as f64,
                c.pred_pool_len(),
                c.predecessors.len(),
                c.worked_off_len(),
                c.core.len(),
            );
        }
    }

    /// Stop `run_for` as soon as a context whose empty clause means global
    /// inconsistency (the ground context, or the ⊤ root context) has worked
    /// off the empty clause. The published answer of an inconsistent
    /// ontology is fixed, `inconsistent()` stays true under further
    /// saturation (the empty clause is never removed), and the remaining
    /// messages can only add clauses to other contexts. The engine is then
    /// not saturated, so callers that read anything beyond `inconsistent()`
    /// (retained or certified engines, incremental reuse) must leave this
    /// off; `subsumptions()` of a stopped engine lists only what was derived.
    pub fn set_stop_on_global_refutation(&mut self, on: bool) {
        self.stop_on_global_refutation = on;
    }

    #[inline]
    fn global_refutation_stops(&self) -> bool {
        self.stop_on_global_refutation && self.global_refutation
    }

    pub fn run_for(&mut self, queries: &[Iri]) {
        let prof = std::env::var("KM_PROF").is_ok();
        if std::env::var_os("KM_MSGPROF").is_some() && self.stat_pred_out_by_ctx.is_empty() {
            self.stat_pred_out_by_ctx = vec![0u64; self.contexts.len().max(1)];
        }
        // KM_CTXSPLIT: one-shot diagnostic for the shared-successor parallel
        // strategy. Splits wall time into root-seeding (per-query, parallelisable)
        // vs the inter-context message fixpoint (builds the query-independent
        // successor graph), and splits worked-off clauses into root vs successor
        // contexts. Tells whether sharing the successor graph across query-parallel
        // workers can recover the central-OOM cluster, or whether the bottleneck
        // is the (sequential) successor build itself.
        let ctxsplit = std::env::var("KM_CTXSPLIT").is_ok();
        let t_start = std::time::Instant::now();
        // Ground (nominal root) context: eager when the ontology has ground
        // facts — a contradiction among the individuals alone (detected only
        // here) is global inconsistency, independent of any query.
        if !self.ont.ground_facts.is_empty() {
            let gid = self.ground_context();
            self.propagate(gid);
        }
        self.complete_nominal_enumeration_queries(queries);
        // Root contexts: one per named (query) concept.
        for (qi, &iri) in queries.iter().enumerate() {
            if self.global_refutation_stops() {
                break;
            }
            if self.nominal_shortcuts.contains_key(&iri) {
                continue;
            }
            let core = vec![Pred::Concept { iri, t: X }];
            let id = self.get_or_create_context(core, true, Some(iri));
            self.saturate(id);
            self.propagate(id);
            crate::orchestrate::anytime::engine_progress(|| (self.subsumptions(), self.inconsistent()));
            if prof && (qi + 1) % 50 == 0 {
                eprintln!(
                    "KM_PROF seeding query {}/{} contexts={} msgs_pending={} saturate_calls={}",
                    qi + 1,
                    queries.len(),
                    self.contexts.len(),
                    self.msgs.len(),
                    self.stat_saturate
                );
            }
        }
        if prof {
            eprintln!(
                "KM_PROF seeded all {} queries; contexts={} msgs_pending={} saturate_calls={}",
                queries.len(),
                self.contexts.len(),
                self.msgs.len(),
                self.stat_saturate
            );
        }
        // Always seed the ⊤ (empty-core) context so a *global* inconsistency
        // (owl:Thing unsatisfiable) is detected regardless of which concepts are
        // named in the input (audit M2). It carries query=None, so `subsumptions`
        // skips it and it never contributes to the classification output.
        if !self.global_refutation_stops() {
            let top = self.get_or_create_context(vec![], true, None);
            self.saturate(top);
            self.propagate(top);
        }
        let t_seed = t_start.elapsed();
        // Process inter-context messages to fixpoint, *batched*: drain the whole
        // pending set, apply every message as a clause/edge delta, record the
        // touched contexts, then saturate and propagate each touched context
        // exactly once. Applying a message never enqueues new messages (only
        // `propagate` does), so a batch is self-contained and the next batch is
        // the propagation output. Completing once per target and batch avoids
        // replaying saturation and re-scanning predecessor-edge and Succ/Pred
        // pools thousands of times on assertion-heavy or role-chain ontologies.
        // The fixpoint is unchanged: saturation is monotone and confluent, so
        // the derived clause set is independent of the completion schedule.
        let mut guard = 0usize;
        let (mut nsucc_msgs, mut npred_msgs) = (0u64, 0u64);
        let trace = std::env::var("KM_TRACE").is_ok();
        // Hard safety cap on the inter-context message fixpoint (backstop against
        // a runaway central-strategy core-growth cascade). Configurable via
        // KM_MSG_CAP; default 25M. Raising it trades time/memory for completeness
        // on heavy role-chain/transitive ontologies whose fixpoint is large but
        // finite -- e.g. ore_ont_9944 needs ~13.8M messages to converge (and
        // derives ~15k more subsumptions than the truncated 5M run); the per-run
        // time/memory limits remain the real guard for genuinely pathological
        // inputs, so honest convergence is preferred over silent truncation.
        let msg_cap: usize = std::env::var("KM_MSG_CAP")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(25_000_000);
        // Diagnostic opt-out retains the former one-saturation-per-message
        // schedule for byte/result A/B checks of batched completion.
        let batch_completion = std::env::var_os("KM_NO_BATCH_COMPLETION").is_none();
        let mut truncated = false;
        // Context ids are dense vector indices. Record first touch in a round
        // with an epoch mark instead of hashing every delivered message into a
        // freshly allocated set. The accompanying list retains exactly the
        // former first-touch order used for saturation and propagation.
        let mut touched: Vec<usize> = Vec::new();
        let mut touched_epoch: Vec<u32> = vec![0; self.contexts.len()];
        let mut round_epoch = 0u32;
        while !self.msgs.is_empty() {
            if self.cancel_requested() {
                // Abandoned run: its answer is never read.
                self.msgs.clear();
                break;
            }
            // Anytime mode only: snapshot what the root contexts have derived
            // so far (read-only; nothing derived changes).
            crate::orchestrate::anytime::engine_progress(|| (self.subsumptions(), self.inconsistent()));
            // Apply this round directly from the pending deque. The previous
            // `drain(..).collect::<Vec<_>>()` retained the deque allocation and
            // allocated a second full message buffer, then copied every message
            // into it. Large role-chain rounds can contain millions of messages.
            // Taking the deque preserves FIFO order and leaves `self.msgs`
            // empty while messages are applied (application itself never
            // enqueues). Once consumed, swap its allocation back before
            // propagation so the next round reuses the same storage.
            let mut batch = std::mem::take(&mut self.msgs);
            touched.clear();
            round_epoch = round_epoch.wrapping_add(1);
            if round_epoch == 0 {
                touched_epoch.fill(0);
                round_epoch = 1;
            }
            while let Some(msg) = batch.pop_front() {
                if self.global_refutation_stops() {
                    // The ontology is inconsistent (see
                    // `set_stop_on_global_refutation`); the remaining work
                    // cannot change the answer.
                    batch.clear();
                    break;
                }
                guard += 1;
                if guard > msg_cap {
                    // Hard safety cap on the inter-context message fixpoint.
                    // Hitting it means the run was truncated, so the
                    // classification may be INCOMPLETE -- never silently: warn on
                    // stderr (audit L1/L2). Sound (only consequences are
                    // dropped), but completeness is not guaranteed for this run.
                    eprintln!(
                        "WARNING: kobayashi-marust message fixpoint hit the {} cap; \
                         classification may be incomplete (truncated). {} pending messages dropped.",
                        msg_cap,
                        batch.len() + self.msgs.len()
                    );
                    truncated = true;
                    self.message_truncated = true;
                    break;
                }
                if prof && guard % 20000 == 0 {
                    let gwo = self
                        .ground_ctx
                        .map(|g| self.contexts[g].worked_off_len())
                        .unwrap_or(0);
                    eprintln!(
                        "KM_PROF msgloop guard={} contexts={} msgs_pending={} saturate_calls={} succ={} pred={} ground_wo={}",
                        guard, self.contexts.len(), self.msgs.len(), self.stat_saturate,
                        nsucc_msgs, npred_msgs, gwo
                    );
                    self.report_pred_pressure(8);
                    if self.prof_time {
                        let ms = |cell: &'static std::thread::LocalKey<std::cell::Cell<u64>>| {
                            cell.with(|value| value.get()) as f64 / 1e6
                        };
                        eprintln!(
                            "KM_PROF[time-ms] msgloop pred_payload={:.1} pred_arrival={:.1} propagate={:.1} | add_clause={:.1} (lookup={:.1} fwdsub={:.1} backsub={:.1} index={:.1}) hyper={:.1} subsume={:.1} pred_local={:.1} eq={:.1} saturate={:.1}",
                            ms(&PREDPAYLOAD_NS),
                            ms(&PREDARRIVAL_NS),
                            ms(&PROPAGATE_NS),
                            ms(&ADDCLAUSE_NS),
                            ms(&ADD_LOOKUP_NS),
                            ms(&ADD_FWDSUB_NS),
                            ms(&ADD_BACKSUB_NS),
                            ms(&ADD_INDEX_NS),
                            ms(&HYPER_NS),
                            ms(&SUBSUME_NS),
                            ms(&PREDLOCAL_NS),
                            ms(&EQRULE_NS),
                            ms(&SATURATE_NS),
                        );
                    }
                }
                if trace && guard % 200_000 == 0 {
                    let (mut maxb, mut totwo) = (0usize, 0usize);
                    // Head-size histogram (h1/h2/h3/h4plus) + max head, to tell a
                    // disjunctive-blowup (many incomparable multi-head clauses) from
                    // a Horn one. `topwo` = largest single-context worked_off.
                    let (mut h1, mut h2, mut h3, mut h4p, mut maxh, mut topwo) =
                        (0usize, 0usize, 0usize, 0usize, 0usize, 0usize);
                    for c in &self.contexts {
                        let arena = &self.cc_arena[c.root as usize];
                        totwo += c.worked_off_len();
                        if c.worked_off_len() > topwo {
                            topwo = c.worked_off_len();
                        }
                        for ci in c.worked_off().iter() {
                            let cl = &arena[ci as usize];
                            if cl.body.len() > maxb {
                                maxb = cl.body.len();
                            }
                            if cl.head.len() > maxh {
                                maxh = cl.head.len();
                            }
                            match cl.head.len() {
                                0 | 1 => h1 += 1,
                                2 => h2 += 1,
                                3 => h3 += 1,
                                _ => h4p += 1,
                            }
                        }
                    }
                    eprintln!(
                        "KM_TRACE guard={} contexts={} msgs_pending={} worked_off_total={} \
                         max_body_len={} max_head_len={} top_ctx_wo={} head[<=1={} 2={} 3={} >=4={}]",
                        guard, self.contexts.len(), self.msgs.len(), totwo, maxb, maxh,
                        topwo, h1, h2, h3, h4p
                    );
                }
                let t = match msg {
                    Msg::Succ { from, f, p, target } => {
                        nsucc_msgs += 1;
                        self.apply_succ(from as usize, f, p, target as usize)
                    }
                    Msg::Pred {
                        to,
                        from,
                        edge_label,
                        pool_idx,
                    } => {
                        npred_msgs += 1;
                        self.apply_pred(to as usize, from as usize, edge_label, pool_idx)
                    }
                };
                if !batch_completion {
                    self.saturate(t);
                }
                if t >= touched_epoch.len() {
                    touched_epoch.resize(self.contexts.len().max(t + 1), 0);
                }
                if touched_epoch[t] != round_epoch {
                    touched_epoch[t] = round_epoch;
                    touched.push(t);
                }
            }
            if truncated {
                break;
            }
            if self.global_refutation_stops() {
                self.msgs.clear();
                break;
            }
            debug_assert!(batch.is_empty());
            // Demand releases deferred offers while messages are applied
            // (`demand_note` from `apply_succ` and from `add_clause`); keep
            // them. Without demand nothing is enqueued during application.
            batch.append(&mut self.msgs);
            std::mem::swap(&mut self.msgs, &mut batch);
            // Message application above only accumulates edge data and local
            // clauses. Complete each touched context once for this round, then
            // propagate its combined delta. Saturation is monotone and local
            // Pred joins every newly worked-off clause with all neighbor clauses
            // accumulated in the batch, so this schedule reaches the same
            // fixpoint as saturating after every individual message.
            if batch_completion {
                for &id in &touched {
                    self.saturate(id);
                }
            }
            for &id in &touched {
                self.propagate(id);
            }
        }
        if ctxsplit {
            let t_total = t_start.elapsed();
            let t_fix = t_total.saturating_sub(t_seed);
            // Per-class context + worked-off + pred-pool split.
            let (mut qroot_n, mut other_root_n, mut succ_n) = (0usize, 0usize, 0usize);
            let (mut qroot_wo, mut other_root_wo, mut succ_wo) = (0usize, 0usize, 0usize);
            let (mut qroot_np, mut succ_np) = (0usize, 0usize);
            // largest successor contexts (the shared-build hot spots)
            let mut succ_sizes: Vec<usize> = Vec::new();
            let mut top_succ: usize = 0;
            for c in &self.contexts {
                let wo = c.worked_off_len();
                let np = c.neighbor_pred_seen.len();
                if c.root && c.query.is_some() {
                    qroot_n += 1;
                    qroot_wo += wo;
                    qroot_np += np;
                } else if c.root {
                    other_root_n += 1;
                    other_root_wo += wo;
                } else {
                    succ_n += 1;
                    succ_wo += wo;
                    succ_np += np;
                    succ_sizes.push(wo);
                    if wo > top_succ {
                        top_succ = wo;
                    }
                }
            }
            succ_sizes.sort_unstable_by(|a, b| b.cmp(a));
            let top10_succ_wo: usize = succ_sizes.iter().take(10).sum();
            let total_wo = qroot_wo + other_root_wo + succ_wo;
            eprintln!(
                "KM_CTXSPLIT queries={} | t_seed_ms={} t_msgfix_ms={} t_total_ms={} \
                 (seed={:.0}% fix={:.0}%) | succ_msgs={} pred_msgs={} guard={}",
                queries.len(),
                t_seed.as_millis(),
                t_fix.as_millis(),
                t_total.as_millis(),
                100.0 * t_seed.as_secs_f64() / t_total.as_secs_f64().max(1e-9),
                100.0 * t_fix.as_secs_f64() / t_total.as_secs_f64().max(1e-9),
                nsucc_msgs,
                npred_msgs,
                guard
            );
            eprintln!(
                "KM_CTXSPLIT contexts: qroot={} other_root={} succ={} | \
                 worked_off: qroot={} ({:.0}%) other_root={} succ={} ({:.0}%) total={} | \
                 succ neighbor_pred={} qroot neighbor_pred={} | top_succ_wo={} top10_succ_wo={}",
                qroot_n,
                other_root_n,
                succ_n,
                qroot_wo,
                100.0 * qroot_wo as f64 / (total_wo.max(1)) as f64,
                other_root_wo,
                succ_wo,
                100.0 * succ_wo as f64 / (total_wo.max(1)) as f64,
                total_wo,
                succ_np,
                qroot_np,
                top_succ,
                top10_succ_wo
            );
        }
        if std::env::var("KM_DUMP_WO").is_ok() {
            let fmt_t = |t: Term| -> String {
                if t == X {
                    "x".to_string()
                } else if t == Y {
                    "y".to_string()
                } else if is_neighbour(t) {
                    format!("z{}", Y - t)
                } else if is_individual(t) {
                    format!("o{}", ind_id(t))
                } else if is_comp(t) {
                    let (f, o) = comp_parts(t);
                    format!("f{}(o{})", f - FTERM_BASE, ind_id(o))
                } else {
                    format!("f{}(x)", t)
                }
            };
            let fmt_p = |p: &Pred| -> String {
                match *p {
                    Pred::Concept { iri, t } => {
                        format!("{}({})", self.sig.concept_names[iri as usize], fmt_t(t))
                    }
                    Pred::Role { iri, s, t } => format!(
                        "{}({},{})",
                        self.sig.role_names[iri as usize],
                        fmt_t(s),
                        fmt_t(t)
                    ),
                }
            };
            let fmt_l = |l: &Lit| -> String {
                match *l {
                    Lit::P(p) => fmt_p(&p),
                    Lit::Eq { s, t } => format!("{}={}", fmt_t(s), fmt_t(t)),
                    Lit::Ineq { s, t } => format!("{}!={}", fmt_t(s), fmt_t(t)),
                }
            };
            // The signature in interning order (the iri is the position) and the
            // literal-order regime, so that offline ports of the ground model
            // (tools/cb_differential/s45_probes) can use KM's real order: internal
            // concepts (marked `*`) are ordered by iri under the Sequoia regime.
            eprintln!(
                "== sig seq={} concepts=[{}] roles=[{}]",
                crate::calc::seq_order_state(),
                self.sig
                    .concept_names
                    .iter()
                    .enumerate()
                    .map(|(i, n)| if self.sig.is_internal(i as Iri) { format!("*{n}") } else { n.clone() })
                    .collect::<Vec<_>>()
                    .join(" "),
                self.sig.role_names.join(" ")
            );
            for ctx in &self.contexts {
                let core: Vec<String> = ctx.core.iter().map(&fmt_p).collect();
                eprintln!(
                    "== ctx {} root={} query={:?} core=[{}] wo={}",
                    ctx.id,
                    ctx.root,
                    ctx.query
                        .map(|i| self.sig.concept_names[i as usize].clone()),
                    core.join(", "),
                    ctx.worked_off_len()
                );
                let arena = &self.cc_arena[ctx.root as usize];
                for ci in ctx.worked_off().iter() {
                    let c = &arena[ci as usize];
                    let b: Vec<String> = c.body.iter().map(&fmt_p).collect();
                    let h: Vec<String> = c.head.iter().map(&fmt_l).collect();
                    eprintln!(
                        "   {} -> {}",
                        if b.is_empty() {
                            "T".to_string()
                        } else {
                            b.join(" & ")
                        },
                        if h.is_empty() {
                            "F".to_string()
                        } else {
                            h.join(" | ")
                        }
                    );
                }
            }
        }
        self.report_loop_diag();
        if let Ok(pat) = std::env::var("KM_TRACE_C") {
            // Substring-filtered context dump: only contexts whose core or
            // worked-off set mentions a concept/role name containing any of the
            // comma-separated needles.  Keeps output tractable on full ORE onts
            // when tracing one query's reachability propagation.
            let needles: Vec<String> = pat.split(',').map(|s| s.to_string()).collect();
            let fmt_t = |t: Term| -> String {
                if t == X {
                    "x".to_string()
                } else if t == Y {
                    "y".to_string()
                } else if is_neighbour(t) {
                    format!("z{}", Y - t)
                } else if is_individual(t) {
                    format!("o{}", ind_id(t))
                } else if is_comp(t) {
                    let (f, o) = comp_parts(t);
                    format!("f{}(o{})", f - FTERM_BASE, ind_id(o))
                } else {
                    format!("f{}(x)", t)
                }
            };
            let nm_c = |iri: u32| self.sig.concept_names[iri as usize].clone();
            let nm_r = |iri: u32| self.sig.role_names[iri as usize].clone();
            let fmt_p = |p: &Pred| -> String {
                match *p {
                    Pred::Concept { iri, t } => format!("{}({})", nm_c(iri), fmt_t(t)),
                    Pred::Role { iri, s, t } => format!("{}({},{})", nm_r(iri), fmt_t(s), fmt_t(t)),
                }
            };
            let fmt_l = |l: &Lit| -> String {
                match *l {
                    Lit::P(p) => fmt_p(&p),
                    Lit::Eq { s, t } => format!("{}={}", fmt_t(s), fmt_t(t)),
                    Lit::Ineq { s, t } => format!("{}!={}", fmt_t(s), fmt_t(t)),
                }
            };
            let hit = |p: &Pred| -> bool {
                let n = match *p {
                    Pred::Concept { iri, .. } => nm_c(iri),
                    Pred::Role { iri, .. } => nm_r(iri),
                };
                needles.iter().any(|nd| n.contains(nd.as_str()))
            };
            for ctx in &self.contexts {
                let arena = &self.cc_arena[ctx.root as usize];
                let touch = ctx.core.iter().any(&hit)
                    || ctx.worked_off().iter().any(|ci| {
                        let c = &arena[ci as usize];
                        c.body.iter().any(&hit)
                            || c.head.iter().any(|l| matches!(l, Lit::P(p) if hit(p)))
                    });
                if !touch {
                    continue;
                }
                let core: Vec<String> = ctx.core.iter().map(&fmt_p).collect();
                eprintln!(
                    "== ctx {} root={} query={:?} core=[{}] preds={} wo={}",
                    ctx.id,
                    ctx.root,
                    ctx.query.map(|i| nm_c(i)),
                    core.join(", "),
                    ctx.predecessors.len(),
                    ctx.worked_off_len()
                );
                let mut succs: Vec<String> = ctx
                    .successors
                    .iter()
                    .map(|(f, sid)| format!("f{}->{}", f, sid))
                    .collect();
                succs.sort();
                eprintln!("   SUCC: {}", succs.join(" "));
                let mut preds: Vec<String> = ctx
                    .predecessors
                    .keys()
                    .map(|(pid, f)| format!("{}@f{}", pid, f))
                    .collect();
                preds.sort();
                eprintln!("   PRED-OF: {}", preds.join(" "));
                for ci in ctx.worked_off().iter() {
                    let c = &arena[ci as usize];
                    // only print clauses mentioning a needle (keeps it focused)
                    let rel = c.body.iter().any(&hit)
                        || c.head.iter().any(|l| matches!(l, Lit::P(p) if hit(p)));
                    if !rel {
                        continue;
                    }
                    let b: Vec<String> = c.body.iter().map(&fmt_p).collect();
                    let h: Vec<String> = c.head.iter().map(&fmt_l).collect();
                    eprintln!(
                        "   {} -> {}",
                        if b.is_empty() {
                            "T".to_string()
                        } else {
                            b.join(" & ")
                        },
                        if h.is_empty() {
                            "F".to_string()
                        } else {
                            h.join(" | ")
                        }
                    );
                }
            }
        }
        if std::env::var("KM_STATS").is_ok() {
            let nroot = self.contexts.iter().filter(|c| c.root).count();
            let nsucc = self.contexts.iter().filter(|c| !c.root).count();
            let root_wo: usize = self
                .contexts
                .iter()
                .filter(|c| c.root)
                .map(|c| c.worked_off_len())
                .sum();
            let succ_wo: usize = self
                .contexts
                .iter()
                .filter(|c| !c.root)
                .map(|c| c.worked_off_len())
                .sum();
            let top_wo = self
                .contexts
                .iter()
                .find(|c| c.root && c.core.is_empty())
                .map(|c| c.worked_off_len())
                .unwrap_or(0);
            eprintln!(
                "KM_STATS contexts={} roots={} succs={} root_wo_total={} succ_wo_total={} top_wo={} avg_root_wo={:.0}",
                self.contexts.len(), nroot, nsucc, root_wo, succ_wo, top_wo,
                root_wo as f64 / nroot.max(1) as f64
            );
            eprintln!(
                "KM_STATS propagate={} pred_checks={} succ_scans={} hyper_calls={} saturate={}",
                self.stat_propagate,
                self.stat_pred_checks,
                self.stat_succ_scans,
                HYPER_CALLS.with(|c| c.get()),
                self.stat_saturate
            );
            if self.prof_time {
                let ms = |c: &'static std::thread::LocalKey<std::cell::Cell<u64>>| {
                    c.with(|x| x.get()) as f64 / 1e6
                };
                eprintln!(
                    "KM_STATS[time-ms] subsume={:.1} hyper={:.1} pred_local={:.1} add_clause={:.1} eq={:.1} propagate={:.1}",
                    ms(&SUBSUME_NS),
                    ms(&HYPER_NS),
                    ms(&PREDLOCAL_NS),
                    ms(&ADDCLAUSE_NS),
                    ms(&EQRULE_NS),
                    ms(&PROPAGATE_NS),
                );
            }
        }
        if std::env::var("KM_MEMSTATS").is_ok() {
            // Exact-ish accounting of where context memory sits (heap data via
            // capacity(); hash-table load factors not modelled, so map/set
            // figures are lower bounds). Diagnostics only -- no effect on
            // reasoning.
            use std::mem::size_of;
            let szp = size_of::<Pred>();
            let szl = size_of::<Lit>();
            let szcc = size_of::<ContextClause>();
            let cc_heap = |c: &ContextClause| {
                // max_head is now a u64 mask inside the struct (no heap).
                c.body.capacity() * szp + c.head.capacity() * szl
            };
            let mut cat: Vec<(&str, usize, usize)> = Vec::new(); // (name, count, bytes)
            let mut add = |name: &'static str, n: usize, b: usize| {
                if let Some(e) = cat.iter_mut().find(|e| e.0 == name) {
                    e.1 += n;
                    e.2 += b;
                } else {
                    cat.push((name, n, b));
                }
            };
            for ctx in &self.contexts {
                add("core", ctx.core.len(), ctx.core.capacity() * szp);
                add(
                    "worked_off(ids)",
                    ctx.worked_off_len(),
                    ctx.delta.worked_off.capacity() * 4 + ctx.base_removed.len() * 12,
                );
                add(
                    "clause_keys(ids)",
                    ctx.clause_keys_len(),
                    ctx.delta.clause_keys.len() * 12,
                );
                // Only the DELTA layer is charged per context: the base layer is
                // one shared `Arc` (counted once under `shared_base(engine)`),
                // which is the whole point of the base-plus-delta split.
                add(
                    "head_indexes",
                    ctx.delta.head_concept_index.len()
                        + ctx.delta.head_role_index.len()
                        + ctx.delta.max_head_pred_index.len()
                        + ctx.delta.max_head_term_index.len(),
                    layer_head_index_bytes(&ctx.delta, szp),
                );
                add(
                    "redundancy_postings",
                    ctx.delta.active_empty_head.len()
                        + ctx
                            .delta
                            .active_head_lit_index
                            .values()
                            .map(|posting| posting.len())
                            .sum::<usize>()
                        + ctx
                            .delta
                            .active_min_head_lit_index
                            .values()
                            .map(|posting| posting.len())
                            .sum::<usize>(),
                    layer_redundancy_bytes(&ctx.delta),
                );
                add("todo", ctx.todo.len(), ctx.todo.capacity() * 4);
                add(
                    "neighbor_pred(ids)",
                    ctx.neighbor_pred_seen.len(),
                    ctx.neighbor_pred_seen.len() * 12,
                );
                add(
                    "trigger_sets",
                    ctx.trigger_sets.values().map(|s| s.len()).sum::<usize>()
                        + ctx
                            .fact_trigger_sets
                            .values()
                            .map(|s| s.len())
                            .sum::<usize>(),
                    ctx.trigger_sets
                        .values()
                        .map(|s| 24 + s.capacity() * szp)
                        .sum::<usize>()
                        + ctx
                            .fact_trigger_sets
                            .values()
                            .map(|s| 24 + s.capacity() * szp)
                            .sum::<usize>(),
                );
                add(
                    "predecessor_edges(pushed)",
                    ctx.predecessors.values().map(|s| s.len()).sum(),
                    ctx.predecessors
                        .values()
                        .map(|s| 24 + s.len() * (szp + 8))
                        .sum(),
                );
                add(
                    "pushed_succ",
                    ctx.pushed_succ.len(),
                    ctx.pushed_succ.len() * (szp + 8),
                );
                add(
                    "pushed_pred(idx)",
                    ctx.pushed_pred.values().map(|s| s.len()).sum(),
                    ctx.pushed_pred.values().map(|s| 40 + s.len() * 12).sum(),
                );
                add(
                    "pred_pool(ids)",
                    ctx.pred_pool_len(),
                    ctx.delta.pred_pool.capacity() * 4,
                );
                add(
                    "succ_pool(ids)",
                    ctx.succ_pool_len(),
                    ctx.delta.succ_pool.capacity() * 4,
                );
                add(
                    "edges_misc",
                    ctx.successors.len() + ctx.edge_seen.len(),
                    ctx.successors.len() * 24 + ctx.edge_seen.len() * 32,
                );
            }
            // The shared base layers, counted once for the whole engine.  The
            // per-context rows above deliberately exclude them; the ratio of
            // this row to `head_indexes`/`redundancy_postings` is the sharing
            // factor the base-plus-delta representation buys.
            for base in self.shared_base.iter().flatten() {
                add(
                    "shared_base(engine)",
                    base.worked_off.len(),
                    base.worked_off.capacity() * 4
                        + base.clause_keys.len() * 12
                        + base.pred_pool.capacity() * 4
                        + base.succ_pool.capacity() * 4
                        + base.merge_clauses.capacity() * 4
                        + layer_head_index_bytes(base, szp)
                        + layer_redundancy_bytes(base),
                );
            }
            add(
                "core_index(engine)",
                self.core_index.len(),
                self.core_index.len() * 40
                    + self
                        .core_index
                        .values()
                        .map(|v| v.capacity() * 8)
                        .sum::<usize>(),
            );
            add(
                "pred_interned(engine)",
                self.pred_interned.len(),
                self.pred_interned.capacity() * 48
                    + self
                        .pred_interned
                        .iter()
                        .map(|p| (p.body.capacity() + p.head.capacity()) * szp)
                        .sum::<usize>()
                    + self.pred_intern_idx.len() * 32
                    + self
                        .pred_intern_idx
                        .values()
                        .map(|posting| posting.heap_capacity() * 4)
                        .sum::<usize>(),
            );
            add(
                "cc_arena(engine)",
                self.cc_arena[0].len() + self.cc_arena[1].len(),
                self.cc_arena
                    .iter()
                    .map(|a| a.capacity() * szcc + a.iter().map(&cc_heap).sum::<usize>())
                    .sum::<usize>()
                    + self
                        .cc_intern_idx
                        .iter()
                        .map(|m| m.len() * 40 + m.values().map(|v| v.capacity() * 4).sum::<usize>())
                        .sum::<usize>(),
            );
            cat.sort_by(|a, b| b.2.cmp(&a.2));
            let total: usize = cat.iter().map(|e| e.2).sum();
            eprintln!(
                "KM_MEMSTATS sizeof Pred={} Lit={} ContextClause={} | contexts={} | accounted={:.1} MB",
                szp, szl, szcc, self.contexts.len(), total as f64 / 1e6
            );
            for (name, n, b) in &cat {
                eprintln!(
                    "KM_MEMSTATS {:>9.1} MB {:>5.1}% n={:<12} {}",
                    *b as f64 / 1e6,
                    100.0 * *b as f64 / total.max(1) as f64,
                    n,
                    name
                );
            }
        }
        if std::env::var("SROIQ_DEBUG").is_ok() {
            for ctx in &self.contexts {
                let arena = &self.cc_arena[ctx.root as usize];
                eprintln!(
                    "ctx {} root={} core={:?} #wo={}",
                    ctx.id,
                    ctx.root,
                    ctx.core,
                    ctx.worked_off_len()
                );
                for ci in ctx.worked_off().iter() {
                    let c = &arena[ci as usize];
                    eprintln!("    {:?} -> {:?}", c.body, c.head);
                }
            }
        }
    }

    /// KM_CHECK_SUCC_COVER: check, on the final state, the generalised Succ
    /// condition of the Lean model (`SuccCov`/`Covers` in
    /// lean/ContextCalculus/CBAlg/Basic.lean).  For every clause `c` of a
    /// context `u` and every maximal head atom `a` over a Skolem term `f(x)`
    /// (a concept on `f(x)` or a role between `x` and `f(x)`), the current
    /// successor `v` of `u` for `f` must hold a clause `d` that covers `(c, a)`:
    /// `d` is function-free; every body atom `b` of `d` has a clause `e` of
    /// `u` with `up(b)` maximal, `e.body ⊆ c.body` and
    /// `e.head \ {up(b)} ⊆ c.head \ {a}`; every head atom `b ≠ down(a)` of `d`
    /// has `up(b) ∈ c.head \ {a}`; and `down(a)`, if in `d`'s head, is maximal
    /// there.  The hypothesis `down(a) → down(a)` is the standard cover; units
    /// `→ down(a)` (trigger skip), partner hypotheses (class-hypothesis
    /// dropping) and function-free clauses of the successor (unpushed
    /// reachability concepts) are the others.  Returns (obligations, met by
    /// the hypothesis itself, failures).  Clauses with equality literals are
    /// out of the model's scope and skipped.
    fn check_succ_cover(&self) -> (u64, u64, Vec<String>) {
        fn fmt_term(t: Term) -> String {
            if t == X {
                "x".to_string()
            } else if t == Y {
                "y".to_string()
            } else {
                format!("f{t}(x)")
            }
        }
        let mut n = 0u64;
        let mut nhyp = 0u64;
        let mut fails = Vec::new();
        let pfree = |p: &Pred| match *p {
            Pred::Concept { t, .. } => t == X || t == Y,
            Pred::Role { s, t, .. } => (s == X || s == Y) && (t == X || t == Y),
        };
        for u in 0..self.contexts.len() {
            if Some(u) == self.ground_ctx {
                continue;
            }
            let cu = &self.contexts[u];
            let au = &self.cc_arena[cu.root as usize];
            let wu: Vec<u32> = cu.worked_off().iter().collect();
            let mut by_max: HashMap<Pred, Vec<u32>> = HashMap::default();
            for &ei in &wu {
                let e = &au[ei as usize];
                for (p, _) in e.max_head_predicates() {
                    by_max.entry(p).or_default().push(ei);
                }
            }
            for &ci in &wu {
                let c = &au[ci as usize];
                if c.head.iter().any(|l| !matches!(l, Lit::P(_))) {
                    continue;
                }
                for (a, _) in c.max_head_predicates() {
                    let f = a.max_term();
                    if !is_function(f) || is_comp(f) {
                        continue;
                    }
                    let shaped = match a {
                        Pred::Concept { t, .. } => t == f,
                        Pred::Role { s, t, .. } => (s == X && t == f) || (s == f && t == X),
                    };
                    if !shaped {
                        continue;
                    }
                    n += 1;
                    let Some(&v) = cu.successors.get(&f) else {
                        fails.push(format!("ctx {u} clause {c:?} atom {a:?}: no successor"));
                        continue;
                    };
                    let cv = &self.contexts[v];
                    let av = &self.cc_arena[cv.root as usize];
                    let da = a.apply(&|t| forwards(f, t));
                    let up = |b: &Pred| b.apply(&|t| backwards(f, t));
                    let in_rest = |l: &Lit| *l != Lit::P(a) && c.head.contains(l);
                    let mut hyp_found = false;
                    let covered = cv.worked_off().iter().any(|di| {
                        let d = &av[di as usize];
                        if d.body.len() == 1
                            && d.body[0] == da
                            && d.head.len() == 1
                            && d.head[0] == Lit::P(da)
                        {
                            hyp_found = true;
                        }
                        let head_ok = d.head.iter().all(|l| match l {
                            Lit::P(b) => pfree(b) && (*b == da || in_rest(&Lit::P(up(b)))),
                            _ => false,
                        });
                        if !head_ok {
                            return false;
                        }
                        if d.head.contains(&Lit::P(da))
                            && !d.max_head_predicates().any(|(p, _)| p == da)
                        {
                            return false;
                        }
                        d.body.iter().all(|b| {
                            if !pfree(b) {
                                return false;
                            }
                            let ub = up(b);
                            by_max.get(&ub).is_some_and(|es| {
                                es.iter().any(|&ei| {
                                    let e = &au[ei as usize];
                                    e.body.iter().all(|x| c.body.contains(x))
                                        && e.head.iter().all(|l| *l == Lit::P(ub) || in_rest(l))
                                })
                            })
                        })
                    });
                    if hyp_found {
                        nhyp += 1;
                    }
                    if !covered {
                        let fp = |p: &Pred| match *p {
                            Pred::Concept { iri, t } => {
                                format!("{}({})", self.sig.concept_names[iri as usize], fmt_term(t))
                            }
                            Pred::Role { iri, s, t } => format!(
                                "{}({},{})",
                                self.sig.role_names[iri as usize],
                                fmt_term(s),
                                fmt_term(t)
                            ),
                        };
                        let body: Vec<String> = c.body.iter().map(fp).collect();
                        let head: Vec<String> = c
                            .head
                            .iter()
                            .map(|l| match l {
                                Lit::P(p) => fp(p),
                                _ => "eq".to_string(),
                            })
                            .collect();
                        fails.push(format!(
                            "ctx {u} -> {v}: {} -> {} : atom {}",
                            body.join(" & "),
                            head.join(" | "),
                            fp(&a)
                        ));
                    }
                }
            }
        }
        (n, nhyp, fails)
    }

    // ------------------------------ output ---------------------------------

    /// For each root context (core = {A(x)}), the entailed atomic subsumptions
    /// `A ⊑ B`: clauses `-> B(x)` (empty body, single head concept on x).
    pub fn subsumptions(&self) -> Vec<(String, Vec<String>)> {
        // An inconsistent ontology stops the run early (the ⊤ context holds
        // the empty clause), so its final state need not be closed.
        if std::env::var_os("KM_CHECK_SUCC_COVER").is_some() && self.inconsistent() {
            eprintln!("SUCC_COVER skipped: inconsistent");
        } else if std::env::var_os("KM_CHECK_SUCC_COVER").is_some() {
            let (n, nhyp, fails) = self.check_succ_cover();
            eprintln!(
                "SUCC_COVER obligations={n} by_hypothesis={nhyp} failures={}",
                fails.len()
            );
            for f in fails.iter().take(20) {
                eprintln!("SUCC_COVER_FAIL {f}");
            }
        }
        let mut out = Vec::new();
        for ctx in &self.contexts {
            if !ctx.root {
                continue;
            }
            let a = match ctx.query {
                Some(iri) => self.sig.concept_names[iri as usize].clone(),
                None => continue,
            };
            let arena = &self.cc_arena[ctx.root as usize];
            let mut supers: Vec<String> = Vec::new();
            let unsat = ctx.worked_off().iter().any(|ci| {
                let c = &arena[ci as usize];
                c.body.is_empty() && c.head.is_empty()
            });
            if unsat {
                supers.push("owl:Nothing".to_string());
            }
            for ci in ctx.worked_off().iter() {
                let c = &arena[ci as usize];
                if c.body.is_empty() && c.head.len() == 1 {
                    if let Lit::P(Pred::Concept { iri, t }) = c.head[0] {
                        if is_central(t) {
                            let name = self.sig.concept_names[iri as usize].clone();
                            if name != a {
                                supers.push(name);
                            }
                        }
                    }
                }
            }
            supers.sort();
            supers.dedup();
            out.push((a, supers));
        }
        for (&query, supers) in &self.nominal_shortcuts {
            let a = self.sig.concept_names[query as usize].clone();
            let mut names: Vec<String> = supers
                .iter()
                .filter(|&&iri| iri != query)
                .map(|&iri| self.sig.concept_names[iri as usize].clone())
                .collect();
            names.sort();
            names.dedup();
            out.push((a, names));
        }
        // A direct `C(x) -> bottom` clause marks C as a nothing-concept and
        // removes it from the query set. Report such real named classes even
        // though they have no root context of their own.
        for iri in 0..self.sig.concept_names.len() as Iri {
            if self.sig.bottom == Some(iri) || !self.sig.is_query_concept(iri) {
                continue;
            }
            if self.sig.is_nothing_concept(iri) {
                let a = self.sig.concept_names[iri as usize].clone();
                out.push((a, vec!["owl:Nothing".to_string()]));
            }
        }
        out.sort();
        out
    }

    pub fn inconsistent(&self) -> bool {
        // The ontology is inconsistent iff the ⊤ (empty-core) context derives the
        // empty clause: a generic element is forced into a contradiction, so there
        // is no model. Checking the ⊤ context (seeded in `run_for`) rather than a
        // concept literally named owl:Thing makes this independent of the input
        // vocabulary (the normaliser maps owl:Thing to an internal proxy, so the
        // old name-based check was effectively dead — audit M2).
        // The ground context derives the empty clause when the individuals
        // alone are contradictory (e.g. {o} ⊑ B, {o} ⊑ C, B ⊓ C ⊑ ⊥) — the
        // individuals exist in every model, so that too is global
        // inconsistency.
        // `global_refutation` also records the throwaway ⊤ closure of
        // `ensure_shared_root_closure` (root, empty core, facts only: the
        // closure the ⊤ context is seeded with), which is popped from
        // `contexts` before the scan below can see it. A run stopped by
        // `set_stop_on_global_refutation` may never create the ⊤ context, so
        // the flag itself must answer (seeds 621, 1014, 1022 of the
        // 2026-10-29 ALCHIQ set; docs/PER-CONTEXT-ORDERING.md section 12).
        if self.global_refutation {
            return true;
        }
        let arena = &self.cc_arena[1];
        let top_bot = self.contexts.iter().any(|ctx| {
            ctx.root
                && ctx.core.is_empty()
                && ctx.worked_off().iter().any(|ci| {
                    let c = &arena[ci as usize];
                    c.body.is_empty() && c.head.is_empty()
                })
        });
        if top_bot {
            return true;
        }
        if let Some(gid) = self.ground_ctx {
            let ctx = &self.contexts[gid];
            let arena = &self.cc_arena[ctx.root as usize];
            return ctx.worked_off().iter().any(|ci| {
                let c = &arena[ci as usize];
                c.body.is_empty() && c.head.is_empty()
            });
        }
        false
    }

    pub fn num_contexts(&self) -> usize {
        self.contexts.len()
    }

    /// Whether a configured safety budget discarded inferences. Callers must
    /// decline this run instead of serializing its sound but partial closure.
    pub fn incomplete(&self) -> bool {
        self.message_truncated || self.nom_truncated.get()
    }

    /// Capture the exact terminal state consumed by the CB certificate
    /// producer.  All hash-backed collections are sorted here so repeated
    /// serialization of an unchanged engine is byte-stable.
    pub fn live_terminal_snapshot(&self) -> CbLiveTerminalSnapshot {
        let mut reach_concept_ids: Vec<Iri> = self
            .sig
            .concept_reach
            .iter()
            .enumerate()
            // The wire field retains its historical name, but must enumerate
            // every concept eligible for the runtime predecessor-label offer.
            .filter_map(|(iri, &reach)| {
                ((self.sig.rsucc && !self.sig.rsucc_labels_only) || (reach && !self.sig.rsucc_labels_only))
                    .then_some(iri as Iri)
            })
            .collect();
        reach_concept_ids.sort_unstable();
        let grounded_label_concept_ids: Vec<Iri> = self
            .sig
            .grounded_label
            .iter()
            .enumerate()
            .filter_map(|(iri, &g)| (self.sig.rsucc && g).then_some(iri as Iri))
            .collect();

        let contexts = self
            .contexts
            .iter()
            .enumerate()
            .map(|(context_index, context)| {
                let mut predecessors: Vec<CbLivePredecessorEdge> = context
                    .predecessors
                    .iter()
                    .map(|(&(predecessor_context, label), pushed)| {
                        let mut pushed: Vec<Pred> = pushed.iter().copied().collect();
                        pushed.sort_unstable();
                        let mut pred_pool_seen: Vec<u32> = context
                            .pushed_pred
                            .get(&(predecessor_context, label))
                            .into_iter()
                            .flat_map(|seen| seen.iter().copied())
                            .collect();
                        pred_pool_seen.sort_unstable();
                        CbLivePredecessorEdge {
                            predecessor_context,
                            label,
                            pushed: pushed.into_iter().map(Into::into).collect(),
                            pred_pool_seen,
                            edge_seen: context
                                .edge_seen
                                .get(&(predecessor_context, label))
                                .copied()
                                .unwrap_or(0),
                        }
                    })
                    .collect();
                predecessors.sort_by_key(|edge| (edge.predecessor_context, edge.label));

                let mut successors: Vec<CbLiveSuccessorEdge> = context
                    .successors
                    .iter()
                    .map(|(&label, &target_context)| CbLiveSuccessorEdge {
                        label,
                        target_context,
                        rsucc_reach_hwm: context
                            .rsucc_pair_reach_hwm
                            .get(&(label, target_context))
                            .copied()
                            .unwrap_or(0),
                    })
                    .collect();
                successors.sort_by_key(|edge| (edge.label, edge.target_context));

                let predecessor_edge_seen =
                    predecessors.iter().map(|edge| edge.edge_seen).collect();
                let successor_reach_hwm =
                    successors.iter().map(|edge| edge.rsucc_reach_hwm).collect();

                CbLiveContextSnapshot {
                    context_index,
                    context_id: context.id,
                    root: context.root,
                    nominal_ground: self.ground_ctx == Some(context_index),
                    query_concept: context.query,
                    core: context.core.iter().copied().map(Into::into).collect(),
                    retained_clause_ids: context.worked_off().iter().collect(),
                    todo_clause_ids: context.todo.iter().copied().collect(),
                    dirty: context.dirty,
                    pred_pool_ids: context.pred_pool_iter().collect(),
                    pred_hwm: context.pred_hwm,
                    succ_pool_ids: context.succ_pool_from(0).collect(),
                    succ_hwm: context.succ_hwm,
                    rsucc_pool_ids: context.rsucc_pool.clone(),
                    rsucc_hwm: context.rsucc_hwm,
                    rsucc_reach: context
                        .rsucc_reach
                        .iter()
                        .copied()
                        .map(Into::into)
                        .collect(),
                    rsucc_offered: context.rsucc_offered,
                    rsucc_edges_grew: context.rsucc_edges_grew,
                    predecessors,
                    successors,
                    predecessor_edge_seen,
                    successor_reach_hwm,
                }
            })
            .collect();

        let mut insertion_history = self.certificate_history.clone().unwrap_or_default();
        for event in &mut insertion_history {
            let context = &self.contexts[event.context_index];
            let clause = &self.cc_arena[event.root as usize][event.clause_id as usize];
            if event.rule_hint.is_none() && clause.body.is_empty() {
                if let Some((index, _)) = context
                    .core
                    .iter()
                    .enumerate()
                    .find(|(_, predicate)| clause.head.as_slice() == [Lit::P(**predicate)])
                {
                    event.origin_hint = "core";
                    event.origin_index = Some(index);
                    continue;
                }
                if let Some((index, _)) = self
                    .ont
                    .clauses
                    .iter()
                    .enumerate()
                    .find(|(_, source)| source.body.is_empty() && source.head == clause.head)
                {
                    event.origin_hint = "ontology_fact";
                    event.origin_index = Some(index);
                }
            }
            if event.origin_hint == "derived" && event.rule_hint.is_none() {
                event.rule_hint = Some("filtered-seed");
            }
        }

        let mut function_count = 0usize;
        let mut see_function = |term: Term| {
            let function = if is_comp(term) {
                Some(comp_parts(term).0)
            } else if is_function(term) {
                Some(term)
            } else {
                None
            };
            if let Some(function) = function {
                function_count = function_count.max((function - FTERM_BASE) as usize + 1);
            }
        };
        for clause in &self.ont.clauses {
            for predicate in &clause.body {
                match *predicate {
                    Pred::Concept { t, .. } => see_function(t),
                    Pred::Role { s, t, .. } => {
                        see_function(s);
                        see_function(t);
                    }
                }
            }
            for literal in &clause.head {
                match *literal {
                    Lit::P(Pred::Concept { t, .. }) => see_function(t),
                    Lit::P(Pred::Role { s, t, .. }) => {
                        see_function(s);
                        see_function(t);
                    }
                    Lit::Eq { s, t } | Lit::Ineq { s, t } => {
                        see_function(s);
                        see_function(t);
                    }
                }
            }
        }

        let mut pred_trigger_literals = Vec::new();
        let mut see_predicate = |predicate: Pred| {
            if crate::calc::is_pred_bottom(&predicate, &self.sig) {
                pred_trigger_literals.push(Lit::P(predicate));
            }
        };
        for clause in &self.ont.clauses {
            clause.body.iter().copied().for_each(&mut see_predicate);
            for literal in &clause.head {
                if let Lit::P(predicate) = *literal {
                    see_predicate(predicate);
                }
            }
        }
        for arena in &self.cc_arena {
            for clause in arena {
                clause.body.iter().copied().for_each(&mut see_predicate);
                for literal in &clause.head {
                    if let Lit::P(predicate) = *literal {
                        see_predicate(predicate);
                    }
                }
            }
        }
        pred_trigger_literals.sort_unstable();
        pred_trigger_literals.dedup();

        CbLiveTerminalSnapshot {
            version: 6,
            comp_fn_bits: active_comp_fn_bits(),
            concept_count: self.sig.concept_names.len(),
            concept_names: self.sig.concept_names.clone(),
            role_names: self.sig.role_names.clone(),
            concept_internal: self.sig.concept_internal.clone(),
            forward_role_succ_trigger: self.sig.forward_role_succ_trigger.clone(),
            backward_role_succ_trigger: self.sig.backward_role_succ_trigger.clone(),
            root_concept_order_mode: concept_order_mode(true).wire_name().to_string(),
            non_root_concept_order_mode: concept_order_mode(false).wire_name().to_string(),
            pred_trigger_literals: pred_trigger_literals.into_iter().map(Into::into).collect(),
            role_count: self.sig.role_names.len(),
            function_count,
            source_individual_count: ind_id(self.nom_base) as usize,
            runtime_individual_count: self.nom_next.get() as usize,
            source_ontology: self.ont.clauses.iter().map(Into::into).collect(),
            rsucc_enabled: self.sig.rsucc,
            reach_concept_ids,
            grounded_label_concept_ids,
            individual_labels_every_edge: self.sig.rsucc && self.sig.individual_labels_every_edge,
            rsucc_demand: self.sig.rsucc && self.demand_active(),
            ordinary_clause_arena: self.cc_arena[0].iter().map(Into::into).collect(),
            root_clause_arena: self.cc_arena[1].iter().map(Into::into).collect(),
            pending_messages: self.msgs.len(),
            message_truncated: self.message_truncated,
            nominal_truncated: self.nom_truncated.get(),
            insertion_history,
            contexts,
        }
    }

    /// Direction B (`KM_SPLIT`): run the ordered (tame) closure of query `Q`
    /// under the current `branch_decisions` (assumed disjunct facts per context
    /// core — installed via `set_branch_decisions` before the call), to fixpoint,
    /// and report the resulting `ClosureFacts`. Used by the splitting driver on a
    /// FRESH engine per branch (so the context graph is independent — branch
    /// isolation by construction). Soundness: each assumed disjunct is one
    /// disjunct of an entailed disjunction in its context, so the readout is one
    /// case of an exhaustive case analysis the driver intersects.
    pub fn classify_split_run(&mut self, query: Iri) -> ClosureFacts {
        if !self.ont.ground_facts.is_empty() {
            let gid = self.ground_context();
            self.propagate(gid);
        }
        let core = vec![Pred::Concept { iri: query, t: X }];
        let id = self.get_or_create_context(core, true, Some(query));
        self.saturate(id);
        self.propagate(id);
        // Seed ⊤ so a global inconsistency surfaces as this context's ⊥ too
        // (the shared root closure it was seeded from already carries the TBox).
        let top = self.get_or_create_context(vec![], true, None);
        self.saturate(top);
        self.propagate(top);
        self.run_msg_fixpoint_min();
        let mut facts = self.read_closure(id);
        // A bounded branch is not a model and cannot participate in the
        // exhaustive intersection. Force the splitting driver onto its
        // complete default-engine fallback instead.
        facts.foreign |= self.incomplete();
        facts
    }

    /// The set of "chain-unique" contexts: those reachable from a root context
    /// by a path of single successor edges. A context is chain-unique iff it has
    /// no predecessor edge (a root) or exactly ONE predecessor edge from a
    /// chain-unique context. Splitting a disjunction is sound ONLY in a
    /// chain-unique context: the central strategy MERGES contexts by core, so a
    /// context reached by two distinct successor edges (≥2 predecessor edges, or
    /// a predecessor that is itself non-unique) represents two successors that
    /// could independently pick different disjuncts; forcing them to agree (which
    /// a shared split does) would be unsound. In a chain-unique context the
    /// element is the unique successor along a functional chain from the query
    /// root, so a shared split is exactly a case analysis on that one element.
    fn chain_unique_contexts(&self) -> HashSet<usize> {
        let mut safe: HashSet<usize> = HashSet::default();
        loop {
            let mut changed = false;
            for (id, ctx) in self.contexts.iter().enumerate() {
                if safe.contains(&id) {
                    continue;
                }
                let ok = if ctx.predecessors.is_empty() {
                    true
                } else if ctx.predecessors.len() == 1 {
                    let (pid, _) = ctx.predecessors.keys().next().unwrap();
                    safe.contains(pid)
                } else {
                    false
                };
                if ok {
                    safe.insert(id);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        safe
    }

    /// Minimal inter-context message fixpoint (the `run_for` loop without the
    /// profiling/trace/dump instrumentation). On the `KM_MSG_CAP` backstop it
    /// drops the remaining messages (sound; the branch closure is then a sound
    /// under-approximation — the driver's `foreign` fallback covers correctness).
    fn run_msg_fixpoint_min(&mut self) {
        let msg_cap: usize = std::env::var("KM_MSG_CAP")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(25_000_000);
        let prof = std::env::var_os("KM_PROF").is_some();
        let batch_completion = std::env::var_os("KM_NO_BATCH_COMPLETION").is_none();
        let mut guard = 0usize;
        let mut touched: Vec<usize> = Vec::new();
        let mut touched_epoch: Vec<u32> = vec![0; self.contexts.len()];
        let mut round_epoch = 0u32;
        while !self.msgs.is_empty() {
            if self.cancel_requested() {
                // Abandoned run: its answer is never read.
                self.msgs.clear();
                break;
            }
            let mut batch = std::mem::take(&mut self.msgs);
            touched.clear();
            round_epoch = round_epoch.wrapping_add(1);
            if round_epoch == 0 {
                touched_epoch.fill(0);
                round_epoch = 1;
            }
            while let Some(msg) = batch.pop_front() {
                guard += 1;
                if prof && guard % 50000 == 0 {
                    eprintln!(
                        "KM_PROF split-fixpoint guard={} contexts={} msgs_pending={}",
                        guard,
                        self.contexts.len(),
                        self.msgs.len()
                    );
                }
                if guard > msg_cap {
                    self.message_truncated = true;
                    self.msgs.clear();
                    batch.clear();
                    break;
                }
                let t = match msg {
                    Msg::Succ { from, f, p, target } => {
                        self.apply_succ(from as usize, f, p, target as usize)
                    }
                    Msg::Pred {
                        to,
                        from,
                        edge_label,
                        pool_idx,
                    } => self.apply_pred(to as usize, from as usize, edge_label, pool_idx),
                };
                if !batch_completion {
                    self.saturate(t);
                }
                if t >= touched_epoch.len() {
                    touched_epoch.resize(self.contexts.len().max(t + 1), 0);
                }
                if touched_epoch[t] != round_epoch {
                    touched_epoch[t] = round_epoch;
                    touched.push(t);
                }
            }
            debug_assert!(batch.is_empty());
            // Demand releases deferred offers while messages are applied
            // (`demand_note` from `apply_succ` and from `add_clause`); keep
            // them. Without demand nothing is enqueued during application.
            batch.append(&mut self.msgs);
            std::mem::swap(&mut self.msgs, &mut batch);
            if batch_completion {
                for &id in &touched {
                    self.saturate(id);
                }
            }
            for &id in &touched {
                self.propagate(id);
            }
        }
    }

    /// Read the closure into a `ClosureFacts` (Direction B increment 2). The
    /// query context `id` gives the readout: `⊤ → ⊥` → `unsat`; `⊤ → B(x)` → a
    /// unit subsumer. Split points are body-empty all-concept-on-central-var
    /// fact-disjunctions in ANY context, keyed by that context's core.
    ///
    /// SOUNDNESS + COMPLETENESS GUARDS (set `foreign` → driver falls back to the
    /// complete default engine):
    /// - a body-empty multi-head clause that is NOT all-concept-on-central-var (a
    ///   role/equality disjunction, or a disjunction on a successor/neighbour
    ///   term) — the propositional split cannot assume it as a fact;
    /// - a splittable disjunction in a context that is NOT chain-unique — sharing
    ///   the split across merged occurrences would be unsound (see
    ///   `chain_unique_contexts`).
    /// Body-NONEMPTY multi-head clauses (conditional disjunctions) are allowed:
    /// once their body atoms are derived as units (in some branch) Hyper resolves
    /// them into body-empty fact-disjunctions, which are then split; until then
    /// they are inert. So splitting every reachable fact-disjunction in
    /// chain-unique contexts is complete for the recovered fragment, and anything
    /// outside it falls back. Empirically validated by A/B vs the default engine.
    fn read_closure(&self, id: usize) -> ClosureFacts {
        let mut cf = ClosureFacts {
            unsat: false,
            foreign: false,
            units: Vec::new(),
            split_points: Vec::new(),
        };
        let safe = self.chain_unique_contexts();
        for (cid, ctx) in self.contexts.iter().enumerate() {
            let arena = &self.cc_arena[ctx.root as usize];
            for ci in ctx.worked_off().iter() {
                let c = &arena[ci as usize];
                if c.head.len() <= 1 {
                    continue;
                }
                // a disjunction (multi-head clause)
                let all_concept_central = c
                    .head
                    .iter()
                    .all(|l| matches!(l, Lit::P(Pred::Concept { t, .. }) if is_central(*t)));
                if !all_concept_central {
                    cf.foreign = true; // role/eq/non-central disjunction
                    return cf;
                }
                if c.body.is_empty() {
                    // a fact-disjunction: a split point, but only if this context
                    // is chain-unique (else a shared split would be unsound)
                    if !safe.contains(&cid) {
                        cf.foreign = true;
                        return cf;
                    }
                    let disjuncts: Vec<Iri> = c
                        .head
                        .iter()
                        .map(|l| match l {
                            Lit::P(Pred::Concept { iri, .. }) => *iri,
                            _ => unreachable!(),
                        })
                        .collect();
                    cf.split_points.push((ctx.core.clone(), disjuncts));
                }
                // body-nonempty concept-central multi-head: conditional
                // disjunction, allowed (converts to a fact-disjunction when its
                // body is derived, or stays inert).
            }
        }
        // Query-context readout: units and ⊥.
        let ctx = &self.contexts[id];
        let arena = &self.cc_arena[ctx.root as usize];
        for ci in ctx.worked_off().iter() {
            let c = &arena[ci as usize];
            if !c.body.is_empty() {
                continue;
            }
            if c.head.is_empty() {
                cf.unsat = true;
                continue;
            }
            if c.head.len() == 1 {
                if let Lit::P(Pred::Concept { iri, t }) = c.head[0] {
                    if is_central(t) {
                        cf.units.push(iri);
                    }
                }
            }
        }
        cf
    }

    /// `KM_ROOT_ORDERED` refutation residue readout (Direction A,
    /// docs/ROOT-ORDERED-RESOLUTION.md). Under the ordered regime an entailed
    /// named subsumer `B` of query `A` can be trapped non-maximal behind an
    /// unresolvable ordering-maximal disjunct, so the unit `⊤ → B(x)` never
    /// surfaces (the measured `KM_ORDERED_ALL` incompleteness). The unsat
    /// readout, by contrast, is order-robust, so recover the trapped subsumers
    /// by reduction to unsat: with the complement guard `B ⊓ NotB ⊑ ⊥` in the
    /// ontology (injected by the driver; `NotB` is fresh and occurs in no head,
    /// so the guard is inert outside refutation cores), `O ⊨ A ⊑ B` iff the
    /// context with core `{A(x), NotB(x)}` derives `⊥`.
    ///
    /// Candidate set: the named concepts occurring ORDERING-MAXIMAL in some
    /// worked-off head of `A`'s root context. Coverage argument: a refutation
    /// of `{A(x), NotB(x)}` must fire the complement guard at least once, and
    /// its first firing resolves a `NotB`-free clause with `B(x)` maximal in
    /// the head; every `NotB`-free derivation in the `{A, NotB}` context
    /// mirrors into the `{A}` context (`NotB` occurs in no ontology head, is
    /// never a Succ/Pred trigger, and so never leaves its own core), so such a
    /// clause also exists in `A`'s saturation. Hence every entailed subsumer is
    /// either a direct unit or a candidate here. (Proof obligations O1–O3 in
    /// docs/ROOT-ORDERED-RESOLUTION.md; the feature stays gated until they are
    /// certified.)
    ///
    /// Returns the recovered `(query, subsumer)` pairs. Sound: a returned pair
    /// is backed by a derived empty clause, i.e. `O + guards ⊨ A ⊓ NotB ⊑ ⊥`,
    /// and the guards are jointly conservative (interpret each `NotB` as the
    /// complement of `B`), so `O ⊨ A ⊑ B`.
    pub fn ordered_residue_repair<S: BuildHasher>(
        &mut self,
        not_of: &std::collections::HashMap<Iri, Iri, S>,
    ) -> Vec<(Iri, Iri)> {
        let mut out = Vec::new();
        let mut tasks: Vec<(usize, Iri, Iri, Iri)> = Vec::new();
        let roots: Vec<(usize, Iri)> = self
            .contexts
            .iter()
            .enumerate()
            .filter_map(|(i, c)| {
                if c.root {
                    c.query.map(|q| (i, q))
                } else {
                    None
                }
            })
            .collect();
        for (cid, q) in roots {
            let mut units: HashSet<Iri> = HashSet::default();
            let mut unsat = false;
            let mut cands: BTreeSet<Iri> = BTreeSet::new();
            {
                let ctx = &self.contexts[cid];
                let arena = &self.cc_arena[ctx.root as usize];
                for ci in ctx.worked_off().iter() {
                    let c = &arena[ci as usize];
                    if c.body.is_empty() && c.head.is_empty() {
                        unsat = true;
                        break;
                    }
                    if c.body.is_empty() && c.head.len() == 1 {
                        if let Lit::P(Pred::Concept { iri, t }) = c.head[0] {
                            if is_central(t) {
                                units.insert(iri);
                            }
                        }
                    }
                    for l in c.max_head() {
                        if let Lit::P(Pred::Concept { iri, t }) = l {
                            if is_central(t)
                                && !self.sig.is_internal(iri)
                                && !self.sig.is_nothing_concept(iri)
                            {
                                cands.insert(iri);
                            }
                        }
                    }
                }
            }
            if unsat {
                // ⊥ subsumes the readout (`subsumptions` reports owl:Nothing);
                // no refutation can add anything.
                continue;
            }
            for b in cands {
                if b == q || units.contains(&b) {
                    continue;
                }
                let Some(&nb) = not_of.get(&b) else { continue };
                tasks.push((cid, q, b, nb));
            }
        }

        // `NotB` occurs only in its local complement guard and never in an
        // ontology head.  First try the refutation inside a transient copy of
        // the already-complete query root.  A local empty-clause derivation is
        // an ordinary sound engine derivation.  Failure proves nothing, so the
        // candidate stays in the complete structural fallback below.
        if std::env::var_os("KM_ROOT_ORDERED_LOCAL").is_some() {
            let before = tasks.len();
            tasks.retain(|&(source, q, b, nb)| {
                let id = self.contexts.len();
                let mut ctx = self.contexts[source].clone();
                ctx.id = id;
                ctx.query = None;
                ctx.core.push(Pred::Concept { iri: nb, t: X });
                ctx.core.sort();
                ctx.core.dedup();
                ctx.todo.clear();
                self.contexts.push(ctx);
                let assumption = ContextClause::new(
                    vec![],
                    vec![Lit::P(Pred::Concept { iri: nb, t: X })],
                    true,
                    &self.sig,
                );
                self.add_clause_with_rule(id, assumption, Some("ordered-local-negation"), None);
                self.saturate(id);
                let closed = {
                    let ctx = &self.contexts[id];
                    let arena = &self.cc_arena[1];
                    ctx.worked_off().iter().any(|ci| {
                        let clause = &arena[ci as usize];
                        clause.body.is_empty() && clause.head.is_empty()
                    })
                };
                debug_assert_eq!(id + 1, self.contexts.len());
                self.contexts.pop();
                if closed {
                    out.push((q, b));
                }
                !closed
            });
            if std::env::var_os("KM_PROF").is_some() {
                eprintln!(
                    "KM_PROF root-ordered local: closed={} fallback={}",
                    before - tasks.len(),
                    tasks.len()
                );
            }
        }

        // Refutation contexts are independent roots in one monotone engine.
        // Running a complete global message fixpoint after every single root
        // repeatedly scans the same shared successor graph.  Seed a bounded
        // batch, then close all its messages together.  This changes only the
        // fair schedule: each context has the same core, receives the same
        // messages and is inspected only after the same global fixpoint.
        let batch_size = std::env::var("KM_ROOT_ORDERED_BATCH")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or(1)
            .max(1);
        if std::env::var_os("KM_PROF").is_some() {
            eprintln!(
                "KM_PROF root-ordered candidates={} batch_size={batch_size}",
                tasks.len()
            );
        }
        for batch in tasks.chunks(batch_size) {
            let mut active: Vec<(Iri, Iri, usize)> = Vec::with_capacity(batch.len());
            for &(_, q, b, nb) in batch {
                let mut core = vec![
                    Pred::Concept { iri: q, t: X },
                    Pred::Concept { iri: nb, t: X },
                ];
                core.sort();
                core.dedup();
                let rid = self.get_or_create_context(core, true, None);
                self.saturate(rid);
                self.propagate(rid);
                active.push((q, b, rid));
            }
            self.run_msg_fixpoint_min();
            for (q, b, rid) in active {
                let ctx = &self.contexts[rid];
                let arena = &self.cc_arena[ctx.root as usize];
                let closed = ctx.worked_off().iter().any(|ci| {
                    let c = &arena[ci as usize];
                    c.body.is_empty() && c.head.is_empty()
                });
                if closed {
                    out.push((q, b));
                }
            }
        }
        out
    }
}

#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub(crate) struct CbExportModel {
    pub contexts: Vec<String>,
    pub labels: Vec<Vec<String>>,
    pub edges: Vec<(usize, String, usize)>,
    pub inconsistent: bool,
    pub partial_reason: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum CbContextKey {
    Top,
    Query(String),
    Core(Vec<String>),
}

#[derive(Clone, Debug)]
pub(crate) struct CbContextNode {
    pub key: CbContextKey,
    pub labels: Vec<String>,
    pub self_roles: Vec<String>,
    pub fwd_roles: Vec<(String, Term)>,
    pub bwd_roles: Vec<(String, Term)>,
    pub succ_edges: Vec<(Term, CbContextKey)>,
}

pub(crate) fn close_edges_under_rbox_rows<S: std::hash::BuildHasher + Default>(
    rbox: &[Vec<String>],
    n_elems: usize,
    edges: &mut std::collections::HashSet<(usize, String, usize), S>,
) -> Result<(), String> {
    let has_inv = edges.iter().any(|(_, r, _)| r.starts_with("__inv__"));
    if has_inv {
        let mut normalized: std::collections::HashSet<(usize, String, usize), S> =
            std::collections::HashSet::default();
        for (u, r, v) in edges.drain() {
            if let Some(base) = r.strip_prefix("__inv__") {
                normalized.insert((v, base.to_string(), u));
            } else {
                normalized.insert((u, r, v));
            }
        }
        *edges = normalized;
    }
    const MAX_EXPORT_EDGES: usize = 500_000;
    if edges.len() > MAX_EXPORT_EDGES {
        return Err("RBox edge closure exceeds compact export bound (500,000 edges)".to_string());
    }
    if rbox.is_empty() {
        return Ok(());
    }

    let mut has_refl = false;
    for row in rbox {
        let refl = if row.len() >= 2 && matches!(row[0].as_str(), "reflexivity" | "reflexive") {
            Some(&row[1])
        } else if row.len() >= 3
            && row[0] == "fenced"
            && matches!(row[1].as_str(), "reflexivity" | "reflexive")
        {
            Some(&row[2])
        } else {
            None
        };
        if let Some(r) = refl {
            has_refl = true;
            let base = r.strip_prefix("__inv__").unwrap_or(r.as_str()).to_string();
            for u in 0..n_elems {
                edges.insert((u, base.clone(), u));
                if edges.len() > MAX_EXPORT_EDGES {
                    return Err(
                        "RBox edge closure exceeds compact export bound (500,000 edges)".to_string(),
                    );
                }
            }
        }
    }
    if edges.is_empty() && !has_refl {
        return Ok(());
    }

    let insert_role = |edges: &mut std::collections::HashSet<(usize, String, usize), S>,
                       u: usize,
                       r: &str,
                       v: usize| {
        if let Some(base) = r.strip_prefix("__inv__") {
            edges.insert((v, base.to_string(), u));
        } else {
            edges.insert((u, r.to_string(), v));
        }
    };

    let pairs_for_role =
        |by_role: &HashMap<String, Vec<(usize, usize)>>, r: &str| -> Vec<(usize, usize)> {
            if let Some(base) = r.strip_prefix("__inv__") {
                by_role
                    .get(base)
                    .map(|list| list.iter().map(|&(u, v)| (v, u)).collect())
                    .unwrap_or_default()
            } else {
                by_role.get(r).cloned().unwrap_or_default()
            }
        };

    loop {
        let before = edges.len();
        let mut by_role: HashMap<String, Vec<(usize, usize)>> = HashMap::default();
        for &(u, ref r, v) in edges.iter() {
            by_role.entry(r.clone()).or_default().push((u, v));
        }
        for row in rbox {
            match row.first().map(String::as_str) {
                Some("subrole" | "sub-role") if row.len() >= 3 => {
                    let (sub, sup) = (&row[1], &row[2]);
                    for (u, v) in pairs_for_role(&by_role, sub) {
                        insert_role(edges, u, sup, v);
                    }
                }
                Some("inverse") if row.len() >= 3 => {
                    let (r1, r2) = (&row[1], &row[2]);
                    for (u, v) in pairs_for_role(&by_role, r1) {
                        insert_role(edges, v, r2, u);
                    }
                    for (u, v) in pairs_for_role(&by_role, r2) {
                        insert_role(edges, v, r1, u);
                    }
                }
                Some("symmetric-role") if row.len() >= 2 => {
                    let r = &row[1];
                    for (u, v) in pairs_for_role(&by_role, r) {
                        insert_role(edges, v, r, u);
                    }
                }
                Some("fenced") if row.len() >= 3 && row[1] == "symmetric-role" => {
                    let r = &row[2];
                    for (u, v) in pairs_for_role(&by_role, r) {
                        insert_role(edges, v, r, u);
                    }
                }
                Some("transitive") if row.len() >= 2 => {
                    let r = &row[1];
                    let pairs = pairs_for_role(&by_role, r);
                    if !pairs.is_empty() {
                        let mut adj: HashMap<usize, Vec<usize>> = HashMap::default();
                        for &(u, v) in &pairs {
                            adj.entry(u).or_default().push(v);
                        }
                        for &(u, mid) in &pairs {
                            if let Some(ws) = adj.get(&mid) {
                                for &w in ws {
                                    insert_role(edges, u, r, w);
                                    if edges.len() > MAX_EXPORT_EDGES {
                                        return Err(
                                            "RBox edge closure exceeds compact export bound (500,000 edges)"
                                                .to_string(),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
                Some("chain") if row.len() >= 4 => {
                    let (r1, r2, sup) = (&row[1], &row[2], &row[3]);
                    let p1 = pairs_for_role(&by_role, r1);
                    let p2 = pairs_for_role(&by_role, r2);
                    if !p1.is_empty() && !p2.is_empty() {
                        let mut adj2: HashMap<usize, Vec<usize>> = HashMap::default();
                        for (mid, w) in p2 {
                            adj2.entry(mid).or_default().push(w);
                        }
                        for (u, mid) in p1 {
                            if let Some(ws) = adj2.get(&mid) {
                                for &w in ws {
                                    insert_role(edges, u, sup, w);
                                    if edges.len() > MAX_EXPORT_EDGES {
                                        return Err(
                                            "RBox edge closure exceeds compact export bound (500,000 edges)"
                                                .to_string(),
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
                Some("chain-n") if row.len() >= 4 => {
                    let sup = &row[1];
                    let chain = &row[2..];
                    let mut reach: HashSet<(usize, usize)> =
                        pairs_for_role(&by_role, &chain[0]).into_iter().collect();
                    if !reach.is_empty() {
                        for step in &chain[1..] {
                            let step_pairs = pairs_for_role(&by_role, step);
                            if step_pairs.is_empty() {
                                reach.clear();
                                break;
                            }
                            let mut adj: HashMap<usize, Vec<usize>> = HashMap::default();
                            for (mid, w) in step_pairs {
                                adj.entry(mid).or_default().push(w);
                            }
                            let mut next_reach: HashSet<(usize, usize)> = HashSet::default();
                            for &(u, mid) in &reach {
                                if let Some(ws) = adj.get(&mid) {
                                    for &w in ws {
                                        next_reach.insert((u, w));
                                        if next_reach.len() > MAX_EXPORT_EDGES {
                                            return Err(
                                                "RBox edge closure exceeds compact export bound (500,000 edges)"
                                                    .to_string(),
                                            );
                                        }
                                    }
                                }
                            }
                            reach = next_reach;
                            if reach.is_empty() {
                                break;
                            }
                        }
                        for (u, w) in reach {
                            insert_role(edges, u, sup, w);
                            if edges.len() > MAX_EXPORT_EDGES {
                                return Err(
                                    "RBox edge closure exceeds compact export bound (500,000 edges)"
                                        .to_string(),
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
            if edges.len() > MAX_EXPORT_EDGES {
                return Err(
                    "RBox edge closure exceeds compact export bound (500,000 edges)".to_string(),
                );
            }
        }
        if edges.len() == before {
            break;
        }
    }
    Ok(())
}

fn verify_clauses_on_cb_structure_until(
    clauses: &[crate::json_io::JClause],
    n_elems: usize,
    labels: &[HashSet<String>],
    edges: &HashSet<(usize, String, usize)>,
    deadline: Option<std::time::Instant>,
) -> Result<(), String> {
    use crate::json_io::{JAtom, JTerm};

    let has_concept = |u: usize, c: &str| -> bool {
        if matches!(c, "owl:Thing" | "Thing" | "⊤") {
            true
        } else if matches!(c, "owl:Nothing" | "Nothing" | "⊥") {
            false
        } else {
            labels[u].contains(c)
        }
    };
    let has_role = |u: usize, r: &str, v: usize| -> bool {
        if let Some(base) = r.strip_prefix("__inv__") {
            edges.contains(&(v, base.to_string(), u))
        } else {
            edges.contains(&(u, r.to_string(), v))
        }
    };

    let mut by_concept: HashMap<&str, Vec<usize>> = HashMap::default();
    for (u, lbl) in labels.iter().enumerate() {
        for c in lbl {
            by_concept.entry(c.as_str()).or_default().push(u);
        }
    }
    let mut outgoing: HashMap<(usize, &str), Vec<usize>> = HashMap::default();
    let mut incoming: HashMap<(usize, &str), Vec<usize>> = HashMap::default();
    let mut edges_by_role: HashMap<&str, Vec<(usize, usize)>> = HashMap::default();
    for &(u, ref r, v) in edges {
        outgoing.entry((u, r.as_str())).or_default().push(v);
        incoming.entry((v, r.as_str())).or_default().push(u);
        edges_by_role.entry(r.as_str()).or_default().push((u, v));
    }

    let mut fun_groups: HashMap<(String, String), Vec<&crate::json_io::JClause>> =
        HashMap::default();
    let mut universal_clauses: Vec<&crate::json_io::JClause> = Vec::new();

    fn extract_fun(term: &JTerm) -> Option<(&str, &str)> {
        match term {
            JTerm::Fun { function, arg } => match arg.as_ref() {
                JTerm::Var { name } => Some((function.as_str(), name.as_str())),
                _ => None,
            },
            _ => None,
        }
    }

    for clause in clauses {
        let body_has_non_var = clause.body.iter().any(|atom| match atom {
            JAtom::Concept { term, .. } => !matches!(term, JTerm::Var { .. }),
            JAtom::Role { source, target, .. } => {
                !matches!(source, JTerm::Var { .. }) || !matches!(target, JTerm::Var { .. })
            }
            JAtom::Eq { left, right } => {
                !matches!(left, JTerm::Var { .. }) || !matches!(right, JTerm::Var { .. })
            }
        });
        if body_has_non_var {
            return Err("cb-horn declines non-variable body term".to_string());
        }
        let mut head_fun: Option<(&str, &str)> = None;
        let mut head_non_var = false;
        for atom in &clause.head {
            match atom {
                JAtom::Concept { term, .. } => {
                    if !matches!(term, JTerm::Var { .. }) {
                        head_non_var = true;
                        head_fun = extract_fun(term);
                    }
                }
                JAtom::Role { source, target, .. } => {
                    if !matches!(source, JTerm::Var { .. }) {
                        head_non_var = true;
                        head_fun = extract_fun(source);
                    }
                    if !matches!(target, JTerm::Var { .. }) {
                        head_non_var = true;
                        head_fun = extract_fun(target);
                    }
                }
                JAtom::Eq { left, right } => {
                    if !matches!(left, JTerm::Var { .. }) || !matches!(right, JTerm::Var { .. }) {
                        head_non_var = true;
                    }
                }
            }
        }
        if head_non_var {
            if clause.head.len() == 1 {
                if let Some((f, v)) = head_fun {
                    fun_groups
                        .entry((f.to_string(), v.to_string()))
                        .or_default()
                        .push(clause);
                    continue;
                }
            }
            return Err("cb-horn declines complex Skolem or nominal head".to_string());
        }
        universal_clauses.push(clause);
    }

    let eval_body_with_seed = |body: &[JAtom],
                               seed_var: Option<(&str, usize)>|
     -> Vec<HashMap<String, usize>> {
        let mut envs: Vec<HashMap<String, usize>> = Vec::new();
        if let Some((vname, u)) = seed_var {
            let mut m = HashMap::default();
            m.insert(vname.to_string(), u);
            envs.push(m);
        } else {
            envs.push(HashMap::default());
        }
        for atom in body {
            let mut next_envs: Vec<HashMap<String, usize>> = Vec::new();
            for env in envs {
                match atom {
                    JAtom::Concept {
                        concept,
                        term: JTerm::Var { name },
                    } => {
                        if let Some(&u) = env.get(name.as_str()) {
                            if has_concept(u, concept) {
                                next_envs.push(env);
                            }
                        } else if matches!(concept.as_str(), "owl:Thing" | "Thing" | "⊤") {
                            for u in 0..n_elems {
                                let mut env2 = env.clone();
                                env2.insert(name.clone(), u);
                                next_envs.push(env2);
                            }
                        } else if !matches!(concept.as_str(), "owl:Nothing" | "Nothing" | "⊥") {
                            if let Some(elems) = by_concept.get(concept.as_str()) {
                                for &u in elems {
                                    let mut env2 = env.clone();
                                    env2.insert(name.clone(), u);
                                    next_envs.push(env2);
                                }
                            }
                        }
                    }
                    JAtom::Role {
                        role,
                        source: JTerm::Var { name: s_name },
                        target: JTerm::Var { name: t_name },
                    } => {
                        let base_role = role.strip_prefix("__inv__");
                        match (env.get(s_name.as_str()).copied(), env.get(t_name.as_str()).copied())
                        {
                            (Some(su), Some(tu)) => {
                                if has_role(su, role, tu) {
                                    next_envs.push(env);
                                }
                            }
                            (Some(su), None) => {
                                let list = if let Some(base) = base_role {
                                    incoming.get(&(su, base))
                                } else {
                                    outgoing.get(&(su, role.as_str()))
                                };
                                if let Some(targets) = list {
                                    for &tu in targets {
                                        let mut env2 = env.clone();
                                        env2.insert(t_name.clone(), tu);
                                        next_envs.push(env2);
                                    }
                                }
                            }
                            (None, Some(tu)) => {
                                let list = if let Some(base) = base_role {
                                    outgoing.get(&(tu, base))
                                } else {
                                    incoming.get(&(tu, role.as_str()))
                                };
                                if let Some(sources) = list {
                                    for &su in sources {
                                        let mut env2 = env.clone();
                                        env2.insert(s_name.clone(), su);
                                        next_envs.push(env2);
                                    }
                                }
                            }
                            (None, None) => {
                                let lookup_role = base_role.unwrap_or(role.as_str());
                                if let Some(pairs) = edges_by_role.get(lookup_role) {
                                    for &(u, v) in pairs {
                                        let (su, tu) = if base_role.is_some() {
                                            (v, u)
                                        } else {
                                            (u, v)
                                        };
                                        if s_name == t_name {
                                            if su == tu {
                                                let mut env2 = env.clone();
                                                env2.insert(s_name.clone(), su);
                                                next_envs.push(env2);
                                            }
                                        } else {
                                            let mut env2 = env.clone();
                                            env2.insert(s_name.clone(), su);
                                            env2.insert(t_name.clone(), tu);
                                            next_envs.push(env2);
                                        }
                                    }
                                }
                            }
                        }
                    }
                    JAtom::Eq {
                        left: JTerm::Var { name: l_name },
                        right: JTerm::Var { name: r_name },
                    } => match (env.get(l_name.as_str()).copied(), env.get(r_name.as_str()).copied())
                    {
                        (Some(lu), Some(ru)) => {
                            if lu == ru {
                                next_envs.push(env);
                            }
                        }
                        (Some(lu), None) => {
                            let mut env2 = env.clone();
                            env2.insert(r_name.clone(), lu);
                            next_envs.push(env2);
                        }
                        (None, Some(ru)) => {
                            let mut env2 = env.clone();
                            env2.insert(l_name.clone(), ru);
                            next_envs.push(env2);
                        }
                        (None, None) => {
                            for u in 0..n_elems {
                                let mut env2 = env.clone();
                                env2.insert(l_name.clone(), u);
                                env2.insert(r_name.clone(), u);
                                next_envs.push(env2);
                            }
                        }
                    },
                    _ => {}
                }
                if next_envs.is_empty() {
                    break;
                }
            }
            envs = next_envs;
            if envs.is_empty() {
                break;
            }
        }
        envs
    };

    for (idx, clause) in universal_clauses.iter().enumerate() {
        if idx % 256 == 0 {
            if let Some(dl) = deadline {
                if std::time::Instant::now() >= dl {
                    return Err("cb-horn verification exceeded export budget".to_string());
                }
            }
        }
        let mut head_vars: Vec<String> = Vec::new();
        for atom in &clause.head {
            match atom {
                JAtom::Concept {
                    term: JTerm::Var { name },
                    ..
                } => {
                    if !head_vars.contains(name) {
                        head_vars.push(name.clone());
                    }
                }
                JAtom::Role {
                    source: JTerm::Var { name: s },
                    target: JTerm::Var { name: t },
                    ..
                } => {
                    if !head_vars.contains(s) {
                        head_vars.push(s.clone());
                    }
                    if !head_vars.contains(t) {
                        head_vars.push(t.clone());
                    }
                }
                JAtom::Eq {
                    left: JTerm::Var { name: l },
                    right: JTerm::Var { name: r },
                } => {
                    if !head_vars.contains(l) {
                        head_vars.push(l.clone());
                    }
                    if !head_vars.contains(r) {
                        head_vars.push(r.clone());
                    }
                }
                _ => {}
            }
        }
        let mut envs = eval_body_with_seed(&clause.body, None);
        for hv in &head_vars {
            let mut next_envs = Vec::new();
            for env in envs {
                if env.contains_key(hv.as_str()) {
                    next_envs.push(env);
                } else {
                    for u in 0..n_elems {
                        let mut env2 = env.clone();
                        env2.insert(hv.clone(), u);
                        next_envs.push(env2);
                    }
                }
            }
            envs = next_envs;
        }
        for env in envs {
            let head_ok = clause.head.iter().any(|atom| match atom {
                JAtom::Concept {
                    concept,
                    term: JTerm::Var { name },
                } => env
                    .get(name.as_str())
                    .is_some_and(|&u| has_concept(u, concept)),
                JAtom::Role {
                    role,
                    source: JTerm::Var { name: s },
                    target: JTerm::Var { name: t },
                } => match (env.get(s.as_str()), env.get(t.as_str())) {
                    (Some(&su), Some(&tu)) => has_role(su, role, tu),
                    _ => false,
                },
                JAtom::Eq {
                    left: JTerm::Var { name: l },
                    right: JTerm::Var { name: r },
                } => match (env.get(l.as_str()), env.get(r.as_str())) {
                    (Some(&lu), Some(&ru)) => lu == ru,
                    _ => false,
                },
                _ => false,
            });
            if !head_ok {
                return Err(
                    "cb-horn unit-fact structure does not satisfy non-Horn clause".to_string(),
                );
            }
        }
    }

    for (idx, ((func_name, var_name), group)) in fun_groups.iter().enumerate() {
        if idx % 128 == 0 {
            if let Some(dl) = deadline {
                if std::time::Instant::now() >= dl {
                    return Err("cb-horn verification exceeded export budget".to_string());
                }
            }
        }
        let mut active_by_u: HashMap<usize, Vec<&JAtom>> = HashMap::default();
        for clause in group {
            if clause.body.is_empty() {
                for u in 0..n_elems {
                    active_by_u.entry(u).or_default().push(&clause.head[0]);
                }
            } else {
                let envs = eval_body_with_seed(&clause.body, None);
                let mut matched_u: HashSet<usize> = HashSet::default();
                for env in envs {
                    if let Some(&u) = env.get(var_name.as_str()) {
                        matched_u.insert(u);
                    } else {
                        for u in 0..n_elems {
                            matched_u.insert(u);
                        }
                    }
                }
                for u in matched_u {
                    active_by_u.entry(u).or_default().push(&clause.head[0]);
                }
            }
        }
        for (u, active_heads) in active_by_u {
            let mut candidates: Option<&[usize]> = None;
            for atom in &active_heads {
                match atom {
                    JAtom::Role {
                        role,
                        source: JTerm::Var { .. },
                        target: JTerm::Fun { .. },
                    } => {
                        let list = if let Some(base) = role.strip_prefix("__inv__") {
                            incoming.get(&(u, base)).map(Vec::as_slice).unwrap_or(&[])
                        } else {
                            outgoing.get(&(u, role.as_str())).map(Vec::as_slice).unwrap_or(&[])
                        };
                        candidates = Some(list);
                        break;
                    }
                    JAtom::Role {
                        role,
                        source: JTerm::Fun { .. },
                        target: JTerm::Var { .. },
                    } => {
                        let list = if let Some(base) = role.strip_prefix("__inv__") {
                            outgoing.get(&(u, base)).map(Vec::as_slice).unwrap_or(&[])
                        } else {
                            incoming.get(&(u, role.as_str())).map(Vec::as_slice).unwrap_or(&[])
                        };
                        candidates = Some(list);
                        break;
                    }
                    JAtom::Concept { concept, .. }
                        if !matches!(concept.as_str(), "owl:Thing" | "Thing" | "⊤") =>
                    {
                        let list = by_concept
                            .get(concept.as_str())
                            .map(Vec::as_slice)
                            .unwrap_or(&[]);
                        if candidates.is_none_or(|prev| list.len() < prev.len()) {
                            candidates = Some(list);
                        }
                    }
                    _ => {}
                }
            }
            let check_w = |w: usize| -> bool {
                active_heads.iter().all(|atom| match atom {
                    JAtom::Concept { concept, .. } => has_concept(w, concept),
                    JAtom::Role {
                        role,
                        source,
                        target,
                    } => match (source, target) {
                        (JTerm::Var { .. }, JTerm::Fun { .. }) => has_role(u, role, w),
                        (JTerm::Fun { .. }, JTerm::Var { .. }) => has_role(w, role, u),
                        (JTerm::Fun { .. }, JTerm::Fun { .. }) => has_role(w, role, w),
                        _ => false,
                    },
                    _ => false,
                })
            };
            let witness_ok = match candidates {
                Some(cands) => cands.iter().any(|&w| check_w(w)),
                None => (0..n_elems).any(check_w),
            };
            if !witness_ok {
                return Err(format!(
                    "cb-horn structure lacks existential witness for {func_name} at element {u}"
                ));
            }
        }
    }

    Ok(())
}

fn verify_clauses_on_cb_structure(
    clauses: &[crate::json_io::JClause],
    n_elems: usize,
    labels: &[HashSet<String>],
    edges: &HashSet<(usize, String, usize)>,
) -> Result<(), String> {
    verify_clauses_on_cb_structure_until(clauses, n_elems, labels, edges, None)
}

#[derive(Clone, Debug)]
pub(crate) struct CbExportShard {
    pub inconsistent: bool,
    pub nodes: Vec<CbContextNode>,
}

impl Engine {
    pub(crate) fn extract_cb_export_shard(&self, shard_idx: usize) -> Result<CbExportShard, String> {
        if self.incomplete() {
            return Err("cb-horn saturation truncated by message cap".to_string());
        }
        if self.inconsistent() {
            return Ok(CbExportShard {
                inconsistent: true,
                nodes: Vec::new(),
            });
        }
        if let Some(g) = self.ground_ctx {
            if !self.contexts[g].worked_off().is_empty() {
                return Err("cb-horn declines ground-context nominal calculus".to_string());
            }
        }
        let is_ctx_unsat = |ctx: &Context| -> bool {
            let arena = &self.cc_arena[ctx.root as usize];
            ctx.worked_off().iter().any(|ci| {
                let c = &arena[ci as usize];
                c.body.is_empty() && c.head.is_empty()
            })
        };
        let key_of = |cid: usize| -> CbContextKey {
            let ctx = &self.contexts[cid];
            if ctx.root && ctx.core.is_empty() && ctx.query.is_none() {
                CbContextKey::Top
            } else if let Some(q) = ctx.query {
                CbContextKey::Query(self.sig.concept_names[q as usize].clone())
            } else {
                let mut core_strs: Vec<String> = ctx
                    .core
                    .iter()
                    .map(|p| match *p {
                        Pred::Concept { iri, t } => {
                            format!("C:{}:{t}", self.sig.concept_names[iri as usize])
                        }
                        Pred::Role { iri, s, t } => {
                            format!("R:{}:{s}:{t}", self.sig.role_names[iri as usize])
                        }
                    })
                    .collect();
                core_strs.sort();
                if core_strs.is_empty() {
                    core_strs.push(format!("__cb_s{shard_idx}_c{cid}"));
                }
                CbContextKey::Core(core_strs)
            }
        };

        let mut reachable: HashSet<usize> = HashSet::default();
        let mut queue: VecDeque<usize> = VecDeque::new();
        for ctx in &self.contexts {
            if Some(ctx.id) == self.ground_ctx {
                continue;
            }
            if ctx.root && (ctx.core.is_empty() || ctx.query.is_some()) && !is_ctx_unsat(ctx) {
                if reachable.insert(ctx.id) {
                    queue.push_back(ctx.id);
                }
            }
        }
        while let Some(cid) = queue.pop_front() {
            let ctx = &self.contexts[cid];
            for &succ_id in ctx.successors.values() {
                let sctx = &self.contexts[succ_id];
                if !is_ctx_unsat(sctx) && reachable.insert(succ_id) {
                    queue.push_back(succ_id);
                }
            }
        }

        let mut ordered_cids: Vec<usize> = reachable.into_iter().collect();
        ordered_cids.sort_unstable();
        let mut nodes = Vec::with_capacity(ordered_cids.len());

        for cid in ordered_cids {
            let ctx = &self.contexts[cid];
            let key = key_of(cid);
            let mut labels: HashSet<String> = HashSet::default();
            let mut self_roles: HashSet<String> = HashSet::default();
            let mut fwd_roles: Vec<(String, Term)> = Vec::new();
            let mut bwd_roles: Vec<(String, Term)> = Vec::new();
            let mut unit_lits: HashSet<Lit> = HashSet::default();

            for &p in &ctx.core {
                unit_lits.insert(Lit::P(p));
                match p {
                    Pred::Concept { iri, t } if is_central(t) => {
                        let cname = &self.sig.concept_names[iri as usize];
                        if !matches!(cname.as_str(), "owl:Thing" | "Thing" | "⊤") {
                            labels.insert(cname.clone());
                        }
                    }
                    Pred::Role { iri, s, t } if is_central(s) && is_central(t) => {
                        self_roles.insert(self.sig.role_names[iri as usize].clone());
                    }
                    _ => {}
                }
            }

            let arena = &self.cc_arena[ctx.root as usize];
            for ci in ctx.worked_off().iter() {
                let c = &arena[ci as usize];
                if c.body.is_empty() && c.head.len() == 1 {
                    let lit = c.head[0];
                    unit_lits.insert(lit);
                    match lit {
                        Lit::P(Pred::Concept { iri, t }) if is_central(t) => {
                            let cname = &self.sig.concept_names[iri as usize];
                            if !matches!(cname.as_str(), "owl:Thing" | "Thing" | "⊤") {
                                labels.insert(cname.clone());
                            }
                        }
                        Lit::P(Pred::Role { iri, s, t }) if is_central(s) && is_central(t) => {
                            self_roles.insert(self.sig.role_names[iri as usize].clone());
                        }
                        Lit::P(Pred::Role { iri, s, t }) if is_central(s) && is_function(t) => {
                            fwd_roles.push((self.sig.role_names[iri as usize].clone(), t));
                        }
                        Lit::P(Pred::Role { iri, s, t }) if is_function(s) && is_central(t) => {
                            bwd_roles.push((self.sig.role_names[iri as usize].clone(), s));
                        }
                        _ => {}
                    }
                }
            }

            // Fast non-Horn check: if a reachable context has a body-free non-unit
            // clause in worked_off() with no disjunct satisfied by unit facts (or
            // successor central facts), the unit-fact graph cannot satisfy the ontology.
            for ci in ctx.worked_off().iter() {
                let c = &arena[ci as usize];
                if c.body.is_empty() && c.head.len() > 1 {
                    let satisfied = c.head.iter().any(|lit| match *lit {
                        Lit::Eq { s, t } => s == t || unit_lits.contains(lit),
                        Lit::Ineq { s, t } => s != t,
                        Lit::P(Pred::Concept { iri, t }) if is_function(t) => {
                            unit_lits.contains(lit)
                                || ctx
                                    .successors
                                    .get(&t)
                                    .is_some_and(|&scid| self.ctx_derives_central(scid, iri))
                        }
                        _ => unit_lits.contains(lit),
                    });
                    if !satisfied {
                        return Err(
                            "cb-horn declines non-Horn disjunction in saturated context"
                                .to_string(),
                        );
                    }
                }
            }

            let mut succ_edges: Vec<(Term, CbContextKey)> = ctx
                .successors
                .iter()
                .filter(|(_, &scid)| !is_ctx_unsat(&self.contexts[scid]))
                .map(|(&f, &scid)| (f, key_of(scid)))
                .collect();
            succ_edges.sort_by(|a, b| a.0.cmp(&b.0));

            let mut labels_vec: Vec<String> = labels.into_iter().collect();
            labels_vec.sort();
            let mut self_roles_vec: Vec<String> = self_roles.into_iter().collect();
            self_roles_vec.sort();
            fwd_roles.sort();
            fwd_roles.dedup();
            bwd_roles.sort();
            bwd_roles.dedup();

            nodes.push(CbContextNode {
                key,
                labels: labels_vec,
                self_roles: self_roles_vec,
                fwd_roles,
                bwd_roles,
                succ_edges,
            });
        }

        Ok(CbExportShard {
            inconsistent: false,
            nodes,
        })
    }
}

pub(crate) fn build_cb_export_model_from_shards(
    shards: &[CbExportShard],
    mutual_unit_groups: &[(String, Vec<String>)],
    input: &crate::json_io::JInput,
    deadline: Option<std::time::Instant>,
) -> Result<CbExportModel, String> {
    if !input.rules.is_empty() || !input.cardinalities.is_empty() {
        return Err("cb-horn declines SWRL rules and cardinality restrictions".to_string());
    }
    if shards.iter().any(|s| s.inconsistent) {
        return Ok(CbExportModel {
            contexts: Vec::new(),
            labels: Vec::new(),
            edges: Vec::new(),
            inconsistent: true,
            partial_reason: None,
        });
    }

    let mut nodes_by_key: HashMap<CbContextKey, CbContextNode> = HashMap::default();
    for shard in shards {
        for node in &shard.nodes {
            nodes_by_key
                .entry(node.key.clone())
                .and_modify(|existing| {
                    for l in &node.labels {
                        if !existing.labels.contains(l) {
                            existing.labels.push(l.clone());
                        }
                    }
                    existing.labels.sort();
                    for r in &node.self_roles {
                        if !existing.self_roles.contains(r) {
                            existing.self_roles.push(r.clone());
                        }
                    }
                    existing.self_roles.sort();
                    for fr in &node.fwd_roles {
                        if !existing.fwd_roles.contains(fr) {
                            existing.fwd_roles.push(fr.clone());
                        }
                    }
                    for br in &node.bwd_roles {
                        if !existing.bwd_roles.contains(br) {
                            existing.bwd_roles.push(br.clone());
                        }
                    }
                    for se in &node.succ_edges {
                        if !existing.succ_edges.iter().any(|(f, _)| *f == se.0) {
                            existing.succ_edges.push(se.clone());
                        }
                    }
                })
                .or_insert_with(|| node.clone());
        }
    }

    let mut ordered_keys: Vec<CbContextKey> = nodes_by_key.keys().cloned().collect();
    ordered_keys.sort();

    let mut key_to_elem: HashMap<CbContextKey, usize> = HashMap::default();
    for (idx, k) in ordered_keys.iter().enumerate() {
        key_to_elem.insert(k.clone(), idx);
    }

    let mut model_contexts: Vec<String> = Vec::with_capacity(ordered_keys.len());
    let mut label_sets: Vec<HashSet<String>> = vec![HashSet::default(); ordered_keys.len()];
    let mut edge_set: HashSet<(usize, String, usize)> = HashSet::default();

    for (u, k) in ordered_keys.iter().enumerate() {
        let node = &nodes_by_key[k];
        let ctx_name = match k {
            CbContextKey::Top => "⊤".to_string(),
            CbContextKey::Query(q) => q.clone(),
            CbContextKey::Core(_) => format!("__cb_ctx_{u}"),
        };
        for l in &node.labels {
            if l.starts_with("__nom__") && l != &ctx_name {
                return Err(
                    "cb-horn declines nominal appearing in non-nominal context label".to_string(),
                );
            }
            label_sets[u].insert(l.clone());
        }
        for r in &node.self_roles {
            edge_set.insert((u, r.clone(), u));
        }
        let succ_map: HashMap<Term, usize> = node
            .succ_edges
            .iter()
            .filter_map(|(f, tk)| key_to_elem.get(tk).map(|&v| (*f, v)))
            .collect();
        for (r, f) in &node.fwd_roles {
            if let Some(&v) = succ_map.get(f) {
                edge_set.insert((u, r.clone(), v));
            }
        }
        for (r, f) in &node.bwd_roles {
            if let Some(&v) = succ_map.get(f) {
                edge_set.insert((v, r.clone(), u));
            }
        }
        model_contexts.push(ctx_name);
    }

    // Restore root witness elements for query-equivalence aliases collapsed by
    // Reasoner::collapse_mutual_unit_queries.
    for (rep_name, members) in mutual_unit_groups {
        let Some(&rep_u) = key_to_elem.get(&CbContextKey::Query(rep_name.clone())) else {
            continue;
        };
        let rep_labels = label_sets[rep_u].clone();
        let rep_out_edges: Vec<(String, usize)> = edge_set
            .iter()
            .filter(|(s, _, _)| *s == rep_u)
            .map(|(_, r, t)| (r.clone(), *t))
            .collect();
        for member in members {
            if member == rep_name
                || key_to_elem.contains_key(&CbContextKey::Query(member.clone()))
            {
                continue;
            }
            let new_u = model_contexts.len();
            key_to_elem.insert(CbContextKey::Query(member.clone()), new_u);
            model_contexts.push(member.clone());
            label_sets.push(rep_labels.clone());
            for (r, t) in &rep_out_edges {
                let target = if *t == rep_u { new_u } else { *t };
                edge_set.insert((new_u, r.clone(), target));
            }
        }
    }

    let n_elems = model_contexts.len();
    close_edges_under_rbox_rows(&input.rbox, n_elems, &mut edge_set)?;

    let mut partial_reason = None;
    match verify_clauses_on_cb_structure_until(
        &input.clauses,
        n_elems,
        &label_sets,
        &edge_set,
        deadline,
    ) {
        Ok(()) => {}
        Err(msg) if msg.contains("budget") => {
            partial_reason = Some(msg);
        }
        Err(e) => return Err(e),
    }

    let labels: Vec<Vec<String>> = label_sets
        .into_iter()
        .map(|set| {
            let mut v: Vec<String> = set.into_iter().collect();
            v.sort();
            v
        })
        .collect();
    let mut edges: Vec<(usize, String, usize)> = edge_set.into_iter().collect();
    edges.sort();

    Ok(CbExportModel {
        contexts: model_contexts,
        labels,
        edges,
        inconsistent: false,
        partial_reason,
    })
}

pub(crate) fn cb_model(
    input: &crate::json_io::JInput,
    abox_inconsistent: bool,
) -> Result<CbExportModel, String> {
    use crate::json_io::{JAtom, JClause, JTerm};

    if !input.rules.is_empty() || !input.cardinalities.is_empty() {
        return Err("cb-horn declines SWRL rules and cardinality restrictions".to_string());
    }
    if abox_inconsistent {
        return Ok(CbExportModel {
            contexts: Vec::new(),
            labels: Vec::new(),
            edges: Vec::new(),
            inconsistent: true,
            partial_reason: None,
        });
    }

    let meta = &input.nominal_abox;
    let mut clauses = input.clauses.clone();
    let mut ids: HashMap<&str, usize> = HashMap::default();
    let mut parent: Vec<usize> = Vec::new();
    let mut root_noms: HashSet<String> = HashSet::default();
    let mut extra_noms_for_root: HashMap<String, Vec<String>> = HashMap::default();

    fn find(parent: &mut [usize], mut node: usize) -> usize {
        let mut root = node;
        while parent[root] != root {
            root = parent[root];
        }
        while parent[node] != node {
            let next = parent[node];
            parent[node] = root;
            node = next;
        }
        root
    }

    if !meta.is_empty() {
        if !meta.complete || !meta.unsupported.is_empty() {
            return Err("cb-horn declines incomplete or unsupported ABox".to_string());
        }
        ids = meta
            .individuals
            .iter()
            .enumerate()
            .map(|(i, entry)| (entry.individual.as_str(), i))
            .collect();
        for (left, right) in meta.same.iter().chain(meta.different.iter()) {
            if !ids.contains_key(left.as_str()) || !ids.contains_key(right.as_str()) {
                return Err("cb-horn ABox identity endpoint missing".to_string());
            }
        }
        for edge in meta
            .role_assertions
            .iter()
            .chain(meta.negative_role_assertions.iter())
        {
            if !ids.contains_key(edge.source.as_str()) || !ids.contains_key(edge.target.as_str()) {
                return Err("cb-horn ABox role endpoint missing".to_string());
            }
        }
        parent = (0..ids.len()).collect();
        for (left, right) in &meta.same {
            let l = find(&mut parent, ids[left.as_str()]);
            let r = find(&mut parent, ids[right.as_str()]);
            if l != r {
                parent[r] = l;
            }
        }
        for (left, right) in &meta.different {
            let l = find(&mut parent, ids[left.as_str()]);
            let r = find(&mut parent, ids[right.as_str()]);
            if l == r {
                return Ok(CbExportModel {
                    contexts: Vec::new(),
                    labels: Vec::new(),
                    edges: Vec::new(),
                    inconsistent: true,
                    partial_reason: None,
                });
            }
        }
        let mut nom_alias: HashMap<String, String> = HashMap::default();
        for (index, entry) in meta.individuals.iter().enumerate() {
            if entry.assertions.len() != entry.assertion_markers.len() {
                return Err("cb-horn ABox assertion marker mismatch".to_string());
            }
            let root = find(&mut parent, index);
            let root_nom = format!("__nom__{}", meta.individuals[root].individual);
            let self_nom = format!("__nom__{}", entry.individual);
            root_noms.insert(root_nom.clone());
            extra_noms_for_root
                .entry(root_nom.clone())
                .or_default()
                .push(self_nom.clone());
            if self_nom != root_nom {
                nom_alias.insert(self_nom, root_nom.clone());
            }
            for proxy in &entry.proxies {
                if proxy != &root_nom {
                    nom_alias.insert(proxy.clone(), root_nom.clone());
                }
            }
        }
        if !nom_alias.is_empty() {
            for clause in &mut clauses {
                for atom in clause.body.iter_mut().chain(clause.head.iter_mut()) {
                    if let JAtom::Concept { concept, .. } = atom {
                        if let Some(target) = nom_alias.get(concept.as_str()) {
                            *concept = target.clone();
                        }
                    }
                }
            }
        }
        let var = || JTerm::Var {
            name: "x".to_string(),
        };
        let concept = |name: String, term: JTerm| JAtom::Concept {
            concept: name,
            term,
        };
        for (index, entry) in meta.individuals.iter().enumerate() {
            let root = find(&mut parent, index);
            let root_nom = format!("__nom__{}", meta.individuals[root].individual);
            for marker in &entry.assertion_markers {
                clauses.push(JClause {
                    body: vec![concept(root_nom.clone(), var())],
                    head: vec![concept(marker.clone(), var())],
                });
            }
        }
        for (edge_index, edge) in meta.role_assertions.iter().enumerate() {
            let source = find(&mut parent, ids[edge.source.as_str()]);
            let target = find(&mut parent, ids[edge.target.as_str()]);
            let source_nom = format!("__nom__{}", meta.individuals[source].individual);
            let target_nom = format!("__nom__{}", meta.individuals[target].individual);
            let fun = JTerm::Fun {
                function: format!("__km_abox_edge_{edge_index}"),
                arg: Box::new(var()),
            };
            clauses.push(JClause {
                body: vec![concept(source_nom.clone(), var())],
                head: vec![JAtom::Role {
                    role: edge.role.clone(),
                    source: var(),
                    target: fun.clone(),
                }],
            });
            clauses.push(JClause {
                body: vec![concept(source_nom, var())],
                head: vec![concept(target_nom, fun)],
            });
        }
        for root_nom in &root_noms {
            clauses.push(JClause {
                body: vec![concept(root_nom.clone(), var())],
                head: vec![concept(root_nom.clone(), var())],
            });
        }
    }

    let (mut sig, ont_clauses, max_z) = crate::reasoner::load_clauses_for_cb_model(&clauses)?;
    sig.concept_succ_trigger.fill(true);
    sig.forward_role_succ_trigger.fill(true);
    sig.backward_role_succ_trigger.fill(true);
    let mut engine = Engine::from_prepared(&Engine::prepare_opts(sig, ont_clauses, max_z, false));
    let mut queries = engine.named_queries();
    for rnom in &root_noms {
        if let Some(pos) = engine.sig.concept_names.iter().position(|n| n == rnom) {
            let iri = pos as Iri;
            if !engine.sig.is_nothing_concept(iri) && !queries.contains(&iri) {
                queries.push(iri);
            }
        }
    }
    queries.sort_unstable();
    queries.dedup();
    engine.run_for(&queries);

    if engine.incomplete() {
        return Err("cb-horn saturation truncated by message cap".to_string());
    }

    let is_ctx_unsat = |ctx: &Context| -> bool {
        let arena = &engine.cc_arena[ctx.root as usize];
        ctx.worked_off().iter().any(|ci| {
            let c = &arena[ci as usize];
            c.body.is_empty() && c.head.is_empty()
        })
    };

    let mut inconsistent = engine.inconsistent();
    if !inconsistent {
        for rnom in &root_noms {
            if let Some(pos) = engine.sig.concept_names.iter().position(|n| n == rnom) {
                let iri = pos as Iri;
                if engine.sig.is_nothing_concept(iri) {
                    inconsistent = true;
                    break;
                }
                if let Some(ctx) = engine
                    .contexts
                    .iter()
                    .find(|c| c.root && c.query == Some(iri))
                {
                    if is_ctx_unsat(ctx) {
                        inconsistent = true;
                        break;
                    }
                }
            }
        }
    }
    if inconsistent {
        return Ok(CbExportModel {
            contexts: Vec::new(),
            labels: Vec::new(),
            edges: Vec::new(),
            inconsistent: true,
            partial_reason: None,
        });
    }

    let mut reachable: HashSet<usize> = HashSet::default();
    let mut queue: VecDeque<usize> = VecDeque::new();
    for ctx in &engine.contexts {
        if Some(ctx.id) == engine.ground_ctx {
            continue;
        }
        if ctx.root && (ctx.core.is_empty() || ctx.query.is_some()) && !is_ctx_unsat(ctx) {
            if reachable.insert(ctx.id) {
                queue.push_back(ctx.id);
            }
        }
    }
    while let Some(cid) = queue.pop_front() {
        let ctx = &engine.contexts[cid];
        for &succ_id in ctx.successors.values() {
            let sctx = &engine.contexts[succ_id];
            if !is_ctx_unsat(sctx) && reachable.insert(succ_id) {
                queue.push_back(succ_id);
            }
        }
    }

    let mut ordered_ctx_ids: Vec<usize> = reachable.into_iter().collect();
    ordered_ctx_ids.sort_by_key(|&cid| {
        let ctx = &engine.contexts[cid];
        let is_top = ctx.root && ctx.core.is_empty();
        let query_name = ctx
            .query
            .map(|q| engine.sig.concept_names[q as usize].as_str())
            .unwrap_or("");
        (!is_top, !ctx.root, query_name, cid)
    });

    let mut ctx_to_elem: HashMap<usize, usize> = HashMap::default();
    for (idx, &cid) in ordered_ctx_ids.iter().enumerate() {
        ctx_to_elem.insert(cid, idx);
    }

    let n_elems = ordered_ctx_ids.len();
    let mut model_contexts: Vec<String> = Vec::with_capacity(n_elems);
    let mut label_sets: Vec<HashSet<String>> = vec![HashSet::default(); n_elems];
    let mut edge_set: HashSet<(usize, String, usize)> = HashSet::default();

    for (u, &cid) in ordered_ctx_ids.iter().enumerate() {
        let ctx = &engine.contexts[cid];
        let ctx_name = if ctx.root && ctx.core.is_empty() {
            "⊤".to_string()
        } else if let Some(q) = ctx.query {
            engine.sig.concept_names[q as usize].clone()
        } else {
            format!("__cb_ctx_{cid}")
        };
        for p in &ctx.core {
            match *p {
                Pred::Concept { iri, t } if is_central(t) => {
                    let cname = &engine.sig.concept_names[iri as usize];
                    if !matches!(cname.as_str(), "owl:Thing" | "Thing" | "⊤") {
                        label_sets[u].insert(cname.clone());
                    }
                }
                Pred::Role { iri, s, t } if is_central(s) && is_central(t) => {
                    edge_set.insert((u, engine.sig.role_names[iri as usize].clone(), u));
                }
                _ => {}
            }
        }
        let arena = &engine.cc_arena[ctx.root as usize];
        for ci in ctx.worked_off().iter() {
            let c = &arena[ci as usize];
            if c.body.is_empty() && c.head.len() == 1 {
                match c.head[0] {
                    Lit::P(Pred::Concept { iri, t }) if is_central(t) => {
                        let cname = &engine.sig.concept_names[iri as usize];
                        if !matches!(cname.as_str(), "owl:Thing" | "Thing" | "⊤") {
                            label_sets[u].insert(cname.clone());
                        }
                    }
                    Lit::P(Pred::Role { iri, s, t }) if is_central(s) && is_central(t) => {
                        edge_set.insert((u, engine.sig.role_names[iri as usize].clone(), u));
                    }
                    Lit::P(Pred::Role { iri, s, t }) if is_central(s) && is_function(t) => {
                        if let Some(&succ_cid) = ctx.successors.get(&t) {
                            if let Some(&v) = ctx_to_elem.get(&succ_cid) {
                                edge_set.insert((
                                    u,
                                    engine.sig.role_names[iri as usize].clone(),
                                    v,
                                ));
                            }
                        }
                    }
                    Lit::P(Pred::Role { iri, s, t }) if is_function(s) && is_central(t) => {
                        if let Some(&succ_cid) = ctx.successors.get(&s) {
                            if let Some(&v) = ctx_to_elem.get(&succ_cid) {
                                edge_set.insert((
                                    v,
                                    engine.sig.role_names[iri as usize].clone(),
                                    u,
                                ));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for item in &label_sets[u] {
            if item.starts_with("__nom__") && item != &ctx_name {
                return Err(
                    "cb-horn declines nominal appearing in non-nominal context label".to_string(),
                );
            }
        }
        if let Some(extras) = extra_noms_for_root.get(&ctx_name) {
            for extra in extras {
                label_sets[u].insert(extra.clone());
            }
        }
        model_contexts.push(ctx_name);
    }

    close_edges_under_rbox_rows(&input.rbox, n_elems, &mut edge_set)?;

    let elem_of_ctx_name: HashMap<&str, usize> = model_contexts
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    for (left, right) in &meta.different {
        let l_root = find(&mut parent, ids[left.as_str()]);
        let r_root = find(&mut parent, ids[right.as_str()]);
        let l_nom = format!("__nom__{}", meta.individuals[l_root].individual);
        let r_nom = format!("__nom__{}", meta.individuals[r_root].individual);
        if let (Some(&lu), Some(&ru)) = (
            elem_of_ctx_name.get(l_nom.as_str()),
            elem_of_ctx_name.get(r_nom.as_str()),
        ) {
            if lu == ru || label_sets[lu].contains(&r_nom) || label_sets[ru].contains(&l_nom) {
                return Err("cb-horn DifferentIndividuals violated".to_string());
            }
        }
    }
    for neg in &meta.negative_role_assertions {
        let s_root = find(&mut parent, ids[neg.source.as_str()]);
        let t_root = find(&mut parent, ids[neg.target.as_str()]);
        let s_nom = format!("__nom__{}", meta.individuals[s_root].individual);
        let t_nom = format!("__nom__{}", meta.individuals[t_root].individual);
        if let (Some(&su), Some(&tu)) = (
            elem_of_ctx_name.get(s_nom.as_str()),
            elem_of_ctx_name.get(t_nom.as_str()),
        ) {
            if edge_set.contains(&(su, neg.role.clone(), tu)) {
                return Err("cb-horn NegativeObjectPropertyAssertion violated".to_string());
            }
        }
    }

    verify_clauses_on_cb_structure(&clauses, n_elems, &label_sets, &edge_set)?;

    let labels: Vec<Vec<String>> = label_sets
        .into_iter()
        .map(|set| {
            let mut v: Vec<String> = set.into_iter().collect();
            v.sort();
            v
        })
        .collect();
    let mut edges: Vec<(usize, String, usize)> = edge_set.into_iter().collect();
    edges.sort();

    Ok(CbExportModel {
        contexts: model_contexts,
        labels,
        edges,
        inconsistent: false,
        partial_reason: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn minimal_core_retains_cycle_generator_and_unproved_constraints() {
        let _test_env = crate::test_env::read();
        Engine::check_minimal_core_example();
    }

    #[test]
    fn inter_context_message_uses_compact_context_endpoints() {
        let _test_env = crate::test_env::read();
        assert_eq!(std::mem::size_of::<MsgContext>(), 4);
        assert_eq!(std::mem::size_of::<Msg>(), 28);
        assert_eq!(pack_msg_context(u32::MAX as usize), u32::MAX);
    }

    #[test]
    fn compact_posting_preserves_order_across_inline_and_spill() {
        let _test_env = crate::test_env::read();
        assert_eq!(std::mem::size_of::<Posting>(), 16);
        let mut posting = Posting::default();
        assert!(posting.is_empty());
        for value in [3, 7, 11, 15] {
            posting.push(value);
        }
        assert!(posting.has_spill());
        assert_eq!(posting.as_slice(), &[3, 7, 11, 15]);
        posting.retain(|value| *value == 7 || *value == 15);
        assert_eq!(posting.as_slice(), &[7, 15]);
        assert!(!posting.has_spill());
        assert_eq!(posting.heap_capacity(), 0);
        posting.retain(|value| *value == 15);
        assert_eq!(posting.as_slice(), &[15]);
        posting.retain(|_| false);
        assert!(posting.is_empty());
    }

    fn cx(iri: Iri, t: Term) -> Pred {
        Pred::Concept { iri, t }
    }
    fn rl(iri: Iri, s: Term, t: Term) -> Pred {
        Pred::Role { iri, s, t }
    }

    #[test]
    fn compact_trigger_set_is_sorted_and_unique() {
        let _test_env = crate::test_env::read();
        let mut set = Vec::new();
        let predicates = [cx(3, X), cx(1, X), cx(2, X), cx(1, X)];
        assert!(sorted_pred_insert(&mut set, predicates[0]));
        assert!(sorted_pred_insert(&mut set, predicates[1]));
        assert!(sorted_pred_insert(&mut set, predicates[2]));
        assert!(!sorted_pred_insert(&mut set, predicates[3]));
        assert_eq!(set, vec![cx(1, X), cx(2, X), cx(3, X)]);
    }

    /// The dense `ClauseSig` mirror the engine keeps beside `cc_arena`; tests
    /// that build a standalone arena need the same parallel array.
    fn sigs_of(arena: &[ContextClause]) -> Vec<ClauseSig> {
        arena.iter().map(ClauseSig::of).collect()
    }

    fn supers_of(e: &Engine, name: &str) -> Vec<String> {
        e.subsumptions()
            .into_iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v)
            .unwrap_or_default()
    }

    /// Invariance guard for the inline-`SmallVec` `CentralSubst`: it must behave
    /// exactly like the previous `HashMap<Term, Term>` — same `add` accept/reject
    /// decisions, same `get`, same `apply` on every kind of term. `add`/`get` are
    /// mirrored against a reference `HashMap` oracle with the identical
    /// central/grounded special-casing, so any divergence in the substitution as
    /// a function (which is all Hyper's resolvents depend on) fails the test.
    #[test]
    fn central_subst_matches_hashmap_oracle() {
        let _test_env = crate::test_env::read();
        use std::collections::HashMap;

        // Reference: what the old HashMap-backed `add` would store/decide.
        fn oracle_add(map: &mut HashMap<Term, Term>, allow_ground: bool, i: Term, o: Term) -> bool {
            if is_central(i) {
                if o == X || (allow_ground && is_individual(o)) {
                    return match map.get(&X) {
                        Some(&e) => e == o,
                        None => {
                            map.insert(X, o);
                            true
                        }
                    };
                }
                return false;
            }
            match map.get(&i) {
                Some(&existing) => existing == o,
                None => {
                    map.insert(i, o);
                    true
                }
            }
        }
        fn oracle_apply(map: &HashMap<Term, Term>, v: Term) -> Term {
            if v == X {
                return *map.get(&X).unwrap_or(&X);
            }
            if is_function(v) {
                if let Some(&b) = map.get(&X) {
                    if b != X {
                        return comp_term(v, b);
                    }
                }
                return v;
            }
            *map.get(&v).unwrap_or(&v)
        }

        // Probe terms across every category the substitution sees.
        let probes = [
            X,
            Y,
            zvar(1),
            zvar(2),
            zvar(5),
            ind_term(1),
            ind_term(2),
            fterm(1),
            fterm(2),
        ];

        for &allow_ground in &[false, true] {
            // Enough neighbour bindings to spill past the inline capacity (4),
            // exercising the heap path of the SmallVec too.
            let inserts: Vec<(Term, Term)> = vec![
                (X, if allow_ground { ind_term(1) } else { X }),
                (zvar(1), zvar(3)),
                (zvar(2), fterm(2)),
                (zvar(5), ind_term(2)),
                (zvar(1), zvar(4)), // conflicting re-bind: must be rejected by both
                (zvar(1), zvar(3)), // consistent re-bind: must be accepted by both
                (X, X),             // central re-bind (non-ground): may be rejected in ground mode
                (Y, ind_term(2)),
                (zvar(7), fterm(1)),
            ];

            let mut subst = CentralSubst::new(allow_ground);
            let mut oracle: HashMap<Term, Term> = HashMap::default();

            for (i, o) in inserts {
                let got = subst.add(i, o);
                let want = oracle_add(&mut oracle, allow_ground, i, o);
                assert_eq!(got, want, "add({i},{o}) allow_ground={allow_ground}");
                // After each step the two agree on every probe term.
                for &p in &probes {
                    assert_eq!(
                        subst.get(p),
                        oracle.get(&p).copied(),
                        "get({p}) allow_ground={allow_ground}"
                    );
                    assert_eq!(
                        subst.apply(p),
                        oracle_apply(&oracle, p),
                        "apply({p}) allow_ground={allow_ground}"
                    );
                }
            }

            // Clone is an independent map: mutating the clone leaves the
            // original untouched (Hyper relies on this per-candidate).
            let before: Vec<_> = probes.iter().map(|&p| subst.apply(p)).collect();
            let mut cloned = subst.clone();
            let _ = cloned.add(zvar(9), zvar(1));
            let after: Vec<_> = probes.iter().map(|&p| subst.apply(p)).collect();
            assert_eq!(
                before, after,
                "clone mutation leaked (allow_ground={allow_ground})"
            );
        }
    }

    /// A fresh (empty) substitution is the identity on every term, and an
    /// ungrounded central binding never accepts an individual image.
    #[test]
    fn central_subst_identity_and_ground_gate() {
        let _test_env = crate::test_env::read();
        let mut subst = CentralSubst::new(false);
        for &t in &[X, Y, zvar(1), ind_term(1), fterm(1)] {
            assert_eq!(subst.apply(t), t);
            assert_eq!(subst.get(t), None);
        }
        // Non-ground context: x may only bind to x.
        assert!(!subst.add(X, ind_term(1)));
        assert!(subst.add(X, X));
        assert_eq!(subst.apply(X), X);
        assert_eq!(subst.apply(fterm(1)), fterm(1)); // b == X ⇒ no composite

        // Ground context: x binds to an individual, and f(x) ↦ f(o).
        let mut g = CentralSubst::new(true);
        let o = ind_term(3);
        assert!(g.add(X, o));
        assert_eq!(g.apply(X), o);
        assert_eq!(g.apply(fterm(1)), comp_term(fterm(1), o));
        // Re-binding x to a different individual is rejected.
        assert!(!g.add(X, ind_term(4)));
    }

    #[test]
    fn nominal_blocks_reuse_only_the_exact_firing() {
        let _test_env = crate::test_env::read();
        let mut engine = Engine::new(Sig::default(), Vec::new(), 0);
        engine.nom_budget = 4;
        let key = NomFiringKey {
            context: 0,
            source_body: vec![],
            source_head: vec![Lit::eq(Y, Y)],
            side_body: vec![],
            side_head: vec![],
            selected: vec![],
            substitution: vec![(X, ind_term(1))],
        };
        let first = engine.nom_terms(key.clone(), 2).expect("first Nom block");
        let replay = engine
            .nom_terms(key.clone(), 2)
            .expect("replayed Nom block");
        assert_eq!(first, replay, "the exact same firing must reuse its block");
        assert_eq!(engine.nom_allocated.get(), 2);

        let mut other = key.clone();
        other.side_head.push(Lit::P(cx(0, X)));
        let second = engine.nom_terms(other, 2).expect("distinct Nom block");
        assert!(first.iter().all(|term| !second.contains(term)));
        assert_eq!(engine.nom_allocated.get(), 4);

        let mut over_budget = key;
        over_budget.context = 1;
        assert!(engine.nom_terms(over_budget, 1).is_none());
        assert!(engine.nom_truncated.get());
    }

    #[test]
    fn nominal_covers_share_block_when_body_and_kept_head_are_strengthened() {
        let _test_env = crate::test_env::read();
        let mut engine = Engine::new(Sig::default(), Vec::new(), 0);
        engine.nom_budget = 2;
        let key1 = NomFiringKey {
            context: 0,
            source_body: vec![],
            source_head: vec![Lit::eq(Y, Y)],
            side_body: vec![],
            side_head: vec![],
            selected: vec![(0, rl(0, ind_term(1), Y))],
            substitution: vec![(X, ind_term(1)), (zvar(1), Y), (zvar(2), Y)],
        };
        let body1 = vec![cx(0, Y), rl(0, ind_term(1), Y)];
        let head1: Vec<Lit> = vec![];
        let first = engine
            .nom_terms_covered(key1, 1, &body1, &head1)
            .expect("initial covering block");
        assert_eq!(first.len(), 1);
        assert_eq!(engine.nom_allocated.get(), 1);

        // A firing in the same context whose sorted body contains `body1` and
        // whose sorted kept head contains `head1` reuses `first`
        // (`Nominals.nom_shared_cover_sound`) without consuming budget.
        let key2 = NomFiringKey {
            context: 0,
            source_body: vec![],
            source_head: vec![Lit::eq(comp_term(fterm(1), ind_term(1)), Y)],
            side_body: vec![],
            side_head: vec![Lit::P(cx(1, ind_term(1)))],
            selected: vec![(1, rl(0, ind_term(1), Y))],
            substitution: vec![
                (X, ind_term(1)),
                (zvar(1), Y),
                (zvar(2), comp_term(fterm(1), ind_term(1))),
            ],
        };
        let mut body2 = vec![cx(0, Y), cx(2, Y), rl(0, ind_term(1), Y)];
        body2.sort();
        let head2 = vec![Lit::P(cx(1, ind_term(1)))];
        let reused = engine
            .nom_terms_covered(key2, 1, &body2, &head2)
            .expect("covered firing reuses existing block");
        assert_eq!(reused, first);
        assert_eq!(engine.nom_allocated.get(), 1);

        // A firing whose body does NOT contain `body1` is not covered and
        // allocates a disjoint block.
        let key3 = NomFiringKey {
            context: 0,
            source_body: vec![],
            source_head: vec![Lit::eq(Y, Y)],
            side_body: vec![],
            side_head: vec![],
            selected: vec![(2, rl(0, ind_term(1), Y))],
            substitution: vec![(X, ind_term(1)), (zvar(1), Y), (zvar(2), Y)],
        };
        let body3 = vec![rl(0, ind_term(1), Y)];
        let fresh = engine
            .nom_terms_covered(key3, 1, &body3, &head1)
            .expect("uncovered firing allocates fresh block");
        assert_ne!(fresh, first);
        assert_eq!(engine.nom_allocated.get(), 2);
    }

    /// Trail invariant for the clone-free Hyper join: `mark()` + `rollback()`
    /// must be a faithful undo of any `add`/`unify` appended in between, i.e. a
    /// rolled-back substitution behaves identically to the clone taken at the
    /// mark on every probe term.  `build_hyper_resolvent` depends only on
    /// `sigma` as a function, so this is exactly the property that makes the
    /// in-place join derive the same resolvents the clone-per-candidate join did.
    #[test]
    fn central_subst_mark_rollback_restores_like_clone() {
        let _test_env = crate::test_env::read();
        let probes = [
            X,
            Y,
            zvar(1),
            zvar(2),
            zvar(5),
            zvar(7),
            ind_term(1),
            ind_term(2),
            fterm(1),
            fterm(2),
        ];
        // A pool of (i, o) pairs; some conflict with the seed, some are fresh,
        // some are re-binds — covering the 0-, 1-, and reject-after-partial
        // append cases inside `unify`.
        let steps = [
            (zvar(2), fterm(2)),
            (zvar(5), ind_term(2)),
            (zvar(2), zvar(4)), // conflicts once zvar(2) is bound: rejected, no append
            (Y, ind_term(2)),
            (zvar(7), fterm(1)),
            (zvar(1), zvar(3)), // consistent re-bind of the seed: accepted, no append
        ];
        for &allow_ground in &[false, true] {
            let mut subst = CentralSubst::new(allow_ground);
            // Seed a "side condition" binding, as Hyper does before the join.
            let _ = subst.add(X, if allow_ground { ind_term(1) } else { X });
            let _ = subst.add(zvar(1), zvar(3));
            for &(i, o) in &steps {
                let snapshot = subst.clone();
                let mark = subst.mark();
                // Append-only mutation (single and role-like double add).
                let _ = subst.add(i, o);
                let _ = subst.add(o, i);
                subst.rollback(mark);
                assert_eq!(subst.mark(), snapshot.mark());
                for &p in &probes {
                    assert_eq!(
                        subst.apply(p),
                        snapshot.apply(p),
                        "apply({p}) after rollback (allow_ground={allow_ground})"
                    );
                    assert_eq!(subst.get(p), snapshot.get(p), "get({p}) after rollback");
                }
            }
        }
    }

    /// Differential test of the two Hyper backtracking strategies over
    /// `CentralSubst`: the pre-patch **clone-per-candidate** descent and the new
    /// **mark/rollback trail** descent.  Run over the same body atoms and the
    /// same ordered candidate lists, they must visit leaves in the identical
    /// order with the identical accumulated substitution — which is exactly what
    /// determines every resolvent `build_hyper_resolvent` emits.
    #[test]
    fn hyper_join_trail_matches_clone_join() {
        let _test_env = crate::test_env::read();
        // Leaf record: the substitution as a function over a fixed probe set.
        fn leaf(sigma: &CentralSubst) -> Vec<Term> {
            [X, Y, zvar(1), zvar(2), zvar(3), ind_term(1), fterm(1)]
                .iter()
                .map(|&p| sigma.apply(p))
                .collect()
        }
        fn clone_join(
            bodies: &[Pred],
            cands: &[Vec<Pred>],
            depth: usize,
            sigma: &CentralSubst,
            out: &mut Vec<Vec<Term>>,
        ) {
            if depth == bodies.len() {
                out.push(leaf(sigma));
                return;
            }
            for &p in &cands[depth] {
                let mut s2 = sigma.clone();
                if unify(&mut s2, &bodies[depth], &p) {
                    clone_join(bodies, cands, depth + 1, &s2, out);
                }
            }
        }
        fn trail_join(
            bodies: &[Pred],
            cands: &[Vec<Pred>],
            depth: usize,
            sigma: &mut CentralSubst,
            out: &mut Vec<Vec<Term>>,
        ) {
            if depth == bodies.len() {
                out.push(leaf(sigma));
                return;
            }
            for &p in &cands[depth] {
                let mark = sigma.mark();
                if unify(sigma, &bodies[depth], &p) {
                    trail_join(bodies, cands, depth + 1, sigma, out);
                }
                sigma.rollback(mark);
            }
        }
        let con = |iri: Iri, t: Term| Pred::Concept { iri, t };
        let rol = |iri: Iri, s: Term, t: Term| Pred::Role { iri, s, t };
        // Body atoms sharing neighbour variables (y1=zvar(1), y2=zvar(2)) so that
        // cross-position consistency actually prunes branches, exercising the
        // partial-append/backtrack path of the trail.
        let bodies = vec![
            rol(10, X, zvar(1)),
            con(20, zvar(1)),
            rol(10, X, zvar(2)),
            con(21, zvar(2)),
        ];
        // Candidate heads per position; several unify, several clash on iri or on
        // an already-bound neighbour variable.
        let cands = vec![
            vec![
                rol(10, X, ind_term(1)),
                rol(10, X, ind_term(2)),
                rol(99, X, ind_term(3)),
            ],
            vec![
                con(20, ind_term(1)),
                con(20, ind_term(2)),
                con(20, ind_term(3)),
            ],
            vec![rol(10, X, ind_term(1)), rol(10, X, ind_term(2))],
            vec![con(21, ind_term(1)), con(21, ind_term(2))],
        ];
        for &allow_ground in &[false, true] {
            let mut a = Vec::new();
            clone_join(&bodies, &cands, 0, &CentralSubst::new(allow_ground), &mut a);
            let mut b = Vec::new();
            let mut sigma = CentralSubst::new(allow_ground);
            trail_join(&bodies, &cands, 0, &mut sigma, &mut b);
            assert_eq!(
                a, b,
                "trail/clone join diverged (allow_ground={allow_ground})"
            );
            // And the trail must leave the substitution empty again at the top.
            assert_eq!(sigma.mark(), 0, "trail leaked bindings at depth 0");
        }
    }

    // ---------------- Hyper join narrowing: differential harness -------------
    //
    // The narrowing (semijoin reduction + determined-position index) claims to
    // emit the generic join's resolvents, in the generic join's order.  These
    // tests hold it to that claim against a FROZEN copy of the pre-patch join.

    /// The pre-patch generic Hyper join, verbatim: scan every candidate at
    /// every level, `unify`, prune by symmetric groups, build at the leaves.
    /// Kept here as the differential oracle — it must never be "fixed" to
    /// track `hyper_join`, or the differential is worthless.
    #[allow(clippy::too_many_arguments)]
    fn generic_hyper_join(
        engine: &Engine,
        id: usize,
        side: &ContextClause,
        oc: &OntologyClause,
        candidates: &[Vec<(usize, Pred)>],
        order: &[usize],
        depth: usize,
        sigma: &mut CentralSubst,
        exempt: &[Term],
        chosen: &mut Vec<usize>,
        root: bool,
        out: &mut Vec<ContextClause>,
    ) {
        if depth == order.len() {
            if let Some(c) =
                engine.build_hyper_resolvent(id, side, oc, sigma, candidates, chosen, root)
            {
                out.push(c);
            }
            return;
        }
        let pos = order[depth];
        for (j, &(_ci, p)) in candidates[pos].iter().enumerate() {
            let mark = sigma.mark();
            if unify(sigma, &oc.body[pos], &p)
                && (oc.sym_groups.is_empty() || sym_groups_ok(oc, exempt, sigma))
            {
                chosen[pos] = j;
                generic_hyper_join(
                    engine,
                    id,
                    side,
                    oc,
                    candidates,
                    order,
                    depth + 1,
                    sigma,
                    exempt,
                    chosen,
                    root,
                    out,
                );
            }
            sigma.rollback(mark);
        }
    }

    /// Full content of a resolvent sequence: body, head AND the cached maximal
    /// -literal mask, in emission order.  Comparing this compares both what the
    /// join derived and the order it derived it in.
    fn resolvent_trace(clauses: &[ContextClause]) -> Vec<(Vec<Pred>, Vec<Lit>, u64)> {
        clauses
            .iter()
            .map(|c| (c.body.clone(), c.head.clone(), c.max_head_mask))
            .collect()
    }

    /// Run one join over the same hand-built candidate lists both ways,
    /// reproducing `hyper_inner`'s surroundings exactly (position order keyed
    /// on the raw widths, side-position variables exempt from symmetric-group
    /// pruning).  Returns `(generic, narrowed, narrowed widths)`.
    fn join_both_ways(
        engine: &Engine,
        side: &ContextClause,
        oc: &OntologyClause,
        side_pos: usize,
        raw: &[Vec<(usize, Pred)>],
        sigma0: &CentralSubst,
        root: bool,
    ) -> (Vec<ContextClause>, Vec<ContextClause>, Vec<usize>) {
        let n = oc.body.len();
        let widths: Vec<usize> = raw.iter().map(Vec::len).collect();
        let mut order: Vec<usize> = (0..n).collect();
        order.sort_by_key(|&i| widths[i]);
        let exempt: Vec<Term> = if oc.sym_groups.is_empty() {
            Vec::new()
        } else {
            match oc.body[side_pos] {
                Pred::Concept { t, .. } => vec![t],
                Pred::Role { s, t, .. } => vec![s, t],
            }
        };
        let mut generic = Vec::new();
        let mut sigma = sigma0.clone();
        let mut chosen = vec![0usize; n];
        generic_hyper_join(
            engine,
            0,
            side,
            oc,
            raw,
            &order,
            0,
            &mut sigma,
            &exempt,
            &mut chosen,
            root,
            &mut generic,
        );
        assert_eq!(sigma.mark(), sigma0.mark(), "generic join leaked bindings");

        let mut narrowed: Vec<Vec<(usize, Pred)>> = raw.to_vec();
        let mut narrow_results = Vec::new();
        if reduce_hyper_candidates(oc, &mut narrowed, sigma0) {
            let mut sigma = sigma0.clone();
            let mut chosen = vec![0usize; n];
            let mut determined = DeterminedIndex::new(true);
            engine.hyper_join(
                0,
                None,
                0,
                side,
                oc,
                &narrowed,
                &order,
                0,
                &mut sigma,
                &exempt,
                &mut chosen,
                root,
                &mut determined,
                &mut narrow_results,
            );
            assert_eq!(sigma.mark(), sigma0.mark(), "narrowed join leaked bindings");
        }
        let narrow_out = narrow_results
            .into_iter()
            .map(|(clause, _)| clause)
            .collect();
        let narrowed_widths = narrowed.iter().map(Vec::len).collect();
        (generic, narrow_out, narrowed_widths)
    }

    /// Deterministic LCG — the property test must be reproducible, and the
    /// engine has no `rand` dependency.
    struct JoinRng(u64);
    impl JoinRng {
        fn next(&mut self) -> u64 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            self.0 >> 33
        }
        fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
    }

    /// A random candidate predicate of the same shape and iri as `body` — the
    /// only ones a head index can ever offer Hyper for that body position.
    fn random_match(rng: &mut JoinRng, body: &Pred, terms: &[Term]) -> Pred {
        match *body {
            Pred::Concept { iri, .. } => Pred::Concept {
                iri,
                t: terms[rng.below(terms.len())],
            },
            Pred::Role { iri, .. } => Pred::Role {
                iri,
                s: terms[rng.below(terms.len())],
                t: terms[rng.below(terms.len())],
            },
        }
    }

    /// Seed a non-root context with unit clauses `-> p` (the worked-off facts
    /// Hyper's candidate indexes are built from) and return `(engine, ctx id)`.
    fn engine_with_units(sig: Sig, ont: Vec<OntologyClause>, units: Vec<Pred>) -> (Engine, usize) {
        let mut e = Engine::new(sig, ont, 0);
        let id = e.contexts.len();
        let mut ctx = Context::new(id, vec![], false, None);
        for p in units {
            let clause = ContextClause::new(vec![], vec![Lit::P(p)], false, &e.sig);
            let cid = e.cc_arena[0].len() as u32;
            e.cc_arena[0].push(clause);
            ctx.delta.worked_off.push(cid);
            ctx.delta.index_clause(&e.cc_arena[0], cid);
        }
        e.contexts.push(ctx);
        (e, id)
    }

    /// The ORE 1194 shape, end to end through `hyper`: a qualified at-most
    /// cardinality clause `G(x) ∧ ⋀ r(x,yi) ∧ C(yi) → ⋁ yi ≈ yj` fired against
    /// a context holding genuine `∃r.C` witnesses PLUS the two kinds of decoy
    /// that make the independently built postings wide — fillers with no
    /// r-edge, and r-edges whose target is not a filler.
    ///
    /// The narrowed join must return the generic join's resolvent sequence
    /// verbatim, and the resolvents must be exactly the 3-element subsets of
    /// the genuine witnesses.
    #[test]
    fn hyper_narrowing_matches_generic_join_on_qualified_at_most() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let g = sig.concept("G");
        let c = sig.concept("C");
        let decoy = sig.concept("Decoy");
        let r = sig.role("r");
        let (z1, z2, z3) = (zvar(1), zvar(2), zvar(3));
        let oc = OntologyClause::new(
            vec![
                cx(g, X),
                rl(r, X, z1),
                cx(c, z1),
                rl(r, X, z2),
                cx(c, z2),
                rl(r, X, z3),
                cx(c, z3),
            ],
            vec![Lit::eq(z1, z2), Lit::eq(z1, z3), Lit::eq(z2, z3)],
        );
        const WITNESSES: i32 = 5;
        const DECOYS: i32 = 6;
        let mut units = Vec::new();
        for i in 1..=WITNESSES {
            units.push(rl(r, X, fterm(i)));
            units.push(cx(c, fterm(i)));
        }
        for i in 1..=DECOYS {
            // filler with no edge, edge with no filler, and unrelated noise
            units.push(cx(c, fterm(WITNESSES + i)));
            units.push(rl(r, X, fterm(100 + i)));
            units.push(cx(decoy, fterm(WITNESSES + i)));
        }
        let (e, id) = engine_with_units(sig, vec![oc], units);
        let side = ContextClause::new(vec![], vec![Lit::P(cx(g, X))], false, &e.sig);

        set_hyper_narrow(false);
        let generic = e.hyper(id, &side, cx(g, X), false);
        set_hyper_narrow(true);
        let narrowed = e.hyper(id, &side, cx(g, X), false);
        assert_eq!(
            resolvent_trace(&generic),
            resolvent_trace(&narrowed),
            "narrowed Hyper join diverged from the generic join"
        );

        // Exactly the 3-subsets of the 5 genuine witnesses, each once (the
        // symmetric group keeps only the term-sorted assignment).
        let expected: Vec<Vec<Lit>> = {
            let mut out = Vec::new();
            for a in 1..=WITNESSES {
                for b in (a + 1)..=WITNESSES {
                    for d in (b + 1)..=WITNESSES {
                        let mut head = vec![
                            Lit::eq(fterm(a), fterm(b)),
                            Lit::eq(fterm(a), fterm(d)),
                            Lit::eq(fterm(b), fterm(d)),
                        ];
                        head.sort();
                        out.push(head);
                    }
                }
            }
            out.sort();
            out
        };
        let mut got: Vec<Vec<Lit>> = narrowed.iter().map(|res| res.head.clone()).collect();
        got.sort();
        assert!(
            narrowed.iter().all(|res| res.body.is_empty()),
            "unit premises must give body-free resolvents: {narrowed:?}"
        );
        assert_eq!(got, expected, "wrong witness combinations");
    }

    /// The reduction must actually narrow the cardinality shape: each filler
    /// position keeps only the terms that carry an r-edge, and each edge
    /// position only the edges whose target carries the filler concept.  Guards
    /// against a refactor that silently turns the pass into a no-op (which the
    /// differential tests alone would happily accept).
    #[test]
    fn reduce_hyper_candidates_keeps_exactly_the_witnesses() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let c = sig.concept("C");
        let r = sig.role("r");
        let (z1, z2) = (zvar(1), zvar(2));
        let oc = OntologyClause::new(
            vec![rl(r, X, z1), cx(c, z1), rl(r, X, z2), cx(c, z2)],
            vec![Lit::eq(z1, z2)],
        );
        // 2 witnesses, 3 filler-only terms, 4 edge-only targets.
        let fillers: Vec<Pred> = (1..=5).map(|i| cx(c, fterm(i))).collect();
        let edges: Vec<Pred> = (1..=2).chain(6..=9).map(|i| rl(r, X, fterm(i))).collect();
        let mut candidates: Vec<Vec<(usize, Pred)>> = oc
            .body
            .iter()
            .map(|atom| match atom {
                Pred::Concept { .. } => fillers.iter().map(|&p| (usize::MAX, p)).collect(),
                Pred::Role { .. } => edges.iter().map(|&p| (usize::MAX, p)).collect(),
            })
            .collect();
        let mut sigma = CentralSubst::new(false);
        assert!(sigma.add(X, X));
        assert!(reduce_hyper_candidates(&oc, &mut candidates, &sigma));
        for (position, atom) in oc.body.iter().enumerate() {
            let kept: Vec<Pred> = candidates[position].iter().map(|&(_, p)| p).collect();
            match atom {
                Pred::Concept { .. } => assert_eq!(
                    kept,
                    vec![cx(c, fterm(1)), cx(c, fterm(2))],
                    "filler position kept a non-witness"
                ),
                Pred::Role { .. } => assert_eq!(
                    kept,
                    vec![rl(r, X, fterm(1)), rl(r, X, fterm(2))],
                    "edge position kept a non-witness"
                ),
            }
        }
    }

    /// An empty intersection means the clause has no resolvent for this side
    /// premise at all, which the reduction reports instead of letting the join
    /// walk the product.
    #[test]
    fn reduce_hyper_candidates_detects_the_empty_join() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let c = sig.concept("C");
        let r = sig.role("r");
        let z1 = zvar(1);
        let oc = OntologyClause::new(vec![rl(r, X, z1), cx(c, z1)], vec![Lit::P(cx(c, X))]);
        let mut candidates: Vec<Vec<(usize, Pred)>> = oc
            .body
            .iter()
            .map(|atom| match atom {
                // disjoint term sets: no filler sits at the end of an edge
                Pred::Concept { .. } => (1..=3).map(|i| (usize::MAX, cx(c, fterm(i)))).collect(),
                Pred::Role { .. } => (4..=6).map(|i| (usize::MAX, rl(r, X, fterm(i)))).collect(),
            })
            .collect();
        let mut sigma = CentralSubst::new(false);
        assert!(sigma.add(X, X));
        assert!(!reduce_hyper_candidates(&oc, &mut candidates, &sigma));
    }

    /// Property test: over randomly generated clause bodies, side conditions
    /// and candidate postings — including the grounded-central (nominal)
    /// substitution mode — the narrowed join must emit the frozen generic
    /// join's resolvent sequence exactly.  This is the general exactness claim;
    /// the cardinality test above is the shape that motivated it.
    #[test]
    fn hyper_narrowing_matches_generic_join_property() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        for name in ["C0", "C1", "C2"] {
            sig.concept(name);
        }
        for name in ["r0", "r1"] {
            sig.role(name);
        }
        let e = Engine::new(sig, vec![], 0);
        // Candidate terms: the central variable, successors, and individuals
        // (the grounded-Hyper images).
        let terms = [
            X,
            fterm(1),
            fterm(2),
            fterm(3),
            ind_term(1),
            ind_term(2),
            comp_term(fterm(1), ind_term(1)),
        ];
        let vars = [X, zvar(1), zvar(2), zvar(3)];
        let mut rng = JoinRng(0x5eed_1194);
        let mut compared = 0usize;
        let mut raw_entries = 0usize;
        let mut narrowed_entries = 0usize;
        let mut long_postings = 0usize;
        for case in 0..400 {
            let allow_ground = rng.below(2) == 1;
            let mut body = Vec::new();
            for _ in 0..(2 + rng.below(4)) {
                if rng.below(3) == 0 {
                    body.push(cx(rng.below(3) as Iri, vars[rng.below(vars.len())]));
                } else {
                    body.push(rl(
                        rng.below(2) as Iri,
                        vars[rng.below(vars.len())],
                        vars[rng.below(vars.len())],
                    ));
                }
            }
            let oc = OntologyClause::new(
                body,
                vec![
                    Lit::eq(zvar(1), zvar(2)),
                    Lit::P(cx(2, X)),
                    Lit::P(cx(1, zvar(3))),
                ],
            );
            let n = oc.body.len();
            let side_pos = rng.below(n);
            let max = random_match(&mut rng, &oc.body[side_pos], &terms);
            let mut sigma = CentralSubst::new(allow_ground);
            if !unify(&mut sigma, &oc.body[side_pos], &max) {
                continue;
            }
            // Candidate lists exactly as `hyper_inner` builds them: everything
            // the head index offers that still unifies with the side binding.
            let mut raw: Vec<Vec<(usize, Pred)>> = Vec::with_capacity(n);
            let mut usable = true;
            for i in 0..n {
                if i == side_pos {
                    raw.push(vec![(usize::MAX, max)]);
                    continue;
                }
                let mut list = Vec::new();
                for _ in 0..(2 + rng.below(20)) {
                    let p = random_match(&mut rng, &oc.body[i], &terms);
                    let mark = sigma.mark();
                    if unify(&mut sigma, &oc.body[i], &p) {
                        list.push((usize::MAX, p));
                    }
                    sigma.rollback(mark);
                }
                if list.is_empty() {
                    usable = false;
                    break;
                }
                if list.len() >= HYPER_DETERMINED_INDEX_MIN {
                    long_postings += 1;
                }
                raw.push(list);
            }
            if !usable {
                continue;
            }
            let side = ContextClause::new(
                vec![cx(0, X)],
                vec![Lit::P(max), Lit::P(cx(1, X))],
                false,
                &e.sig,
            );
            let (generic, narrowed, widths) =
                join_both_ways(&e, &side, &oc, side_pos, &raw, &sigma, false);
            assert_eq!(
                resolvent_trace(&generic),
                resolvent_trace(&narrowed),
                "case {case}: narrowed join diverged\n body={:?}\n side_pos={side_pos} \
                 allow_ground={allow_ground}\n candidates={raw:?}",
                oc.body,
            );
            compared += 1;
            raw_entries += raw.iter().map(Vec::len).sum::<usize>();
            narrowed_entries += widths.iter().sum::<usize>();
        }
        assert!(
            compared >= 100,
            "property test degenerated: {compared} cases"
        );
        assert!(
            narrowed_entries < raw_entries,
            "reduction never removed a candidate ({narrowed_entries} of {raw_entries})"
        );
        assert!(
            long_postings > 0,
            "no posting reached the hash-indexed determined-lookup threshold"
        );
    }

    /// Pipeline-level differential: a full saturation over a qualified at-most
    /// cardinality ontology must produce the identical classification with the
    /// narrowing on and off.
    #[test]
    fn hyper_narrowing_preserves_saturation_output() {
        let _test_env = crate::test_env::read();
        let build = || {
            let mut sig = Sig::default();
            let a = sig.concept("A");
            let c = sig.concept("C");
            let d = sig.concept("D");
            let r = sig.role("r");
            let (z1, z2) = (zvar(1), zvar(2));
            let clauses = vec![
                // A ⊑ ∃r.C ⊓ ∃r.(C ⊓ D), over distinct skolems
                OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, fterm(1)))]),
                OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(c, fterm(1)))]),
                OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, fterm(2)))]),
                OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(c, fterm(2)))]),
                OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(d, fterm(2)))]),
                // A ⊑ ≤1 r.C
                OntologyClause::new(
                    vec![cx(a, X), rl(r, X, z1), cx(c, z1), rl(r, X, z2), cx(c, z2)],
                    vec![Lit::eq(z1, z2)],
                ),
                // a consumer of the merged filler
                OntologyClause::new(vec![rl(r, X, Y), cx(d, Y)], vec![Lit::P(cx(c, X))]),
            ];
            (sig, clauses, a)
        };
        let run = |narrow: bool| {
            let (sig, clauses, a) = build();
            set_hyper_narrow(narrow);
            let mut e = Engine::new(sig, clauses, 0);
            e.run_for(&[a]);
            let result = (e.subsumptions(), e.inconsistent());
            set_hyper_narrow(true);
            result
        };
        assert_eq!(
            run(false),
            run(true),
            "Hyper join narrowing changed the saturation output"
        );
    }

    /// Back-subsumption maintains the `worked_off` head index incrementally
    /// (`unindex_clause`) instead of rebuilding it from scratch.  This is a
    /// differential test against the full-rebuild oracle: after a strengthening
    /// clause subsumes two worked-off clauses away, the incrementally maintained
    /// index must equal the index a full `rebuild_head_index` produces over the
    /// survivors — same keys, same posting id-sequences, no empty postings.  A
    /// divergence in `unindex_clause`'s key set would change what Hyper/Pred see
    /// as candidates and so silently alter derivability.
    #[test]
    fn back_subsume_incremental_unindex_matches_rebuild() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let e = sig.concept("E");
        let f = sig.concept("F");
        let g = sig.concept("G");
        let cc = |body: Vec<Pred>, head: Vec<Lit>| ContextClause::new(body, head, true, &sig);
        // 0 and 2 are strengthened away by the A→B clause (id 3); 1 survives.
        let arena = vec![
            cc(vec![cx(a, X)], vec![Lit::P(cx(b, X)), Lit::P(cx(c, X))]), // 0: A → B ⊔ C
            cc(vec![cx(d, X)], vec![Lit::P(cx(e, X))]),                   // 1: D → E (survivor)
            cc(
                vec![cx(a, X), cx(f, X)],
                vec![Lit::P(cx(b, X)), Lit::P(cx(c, X)), Lit::P(cx(g, X))],
            ), // 2: A ⊓ F → B ⊔ C ⊔ G
            cc(vec![cx(a, X)], vec![Lit::P(cx(b, X))]),                   // 3: A → B (subsumer)
        ];
        let mut ctx = Context::new(0, vec![], true, None);
        for cid in [0u32, 1, 2] {
            ctx.delta.clause_keys.insert(cid);
            ctx.delta.index_active_clause(&arena, cid);
            ctx.delta.worked_off.push(cid);
            ctx.delta.index_clause(&arena, cid);
        }
        ctx.back_subsume(&arena, &sigs_of(&arena), &arena[3]);
        assert_eq!(
            ctx.worked_off().iter().collect::<Vec<u32>>(),
            vec![1u32],
            "clauses 0 and 2 must be back-subsumed away, exercising unindex_clause"
        );
        let snapshot = |ctx: &Context| {
            (
                ctx.delta.head_concept_index.clone(),
                ctx.delta.head_role_index.clone(),
                ctx.delta.ground_role_source_index.clone(),
                ctx.delta.ground_role_target_index.clone(),
                ctx.delta.max_head_pred_index.clone(),
                ctx.delta.max_head_term_index.clone(),
                ctx.delta.ground_body_index.clone(),
                ctx.delta.bridge_index.clone(),
                ctx.delta.merge_clauses.clone(),
            )
        };
        let incremental = snapshot(&ctx);
        ctx.delta.rebuild_head_index(&arena);
        let rebuilt = snapshot(&ctx);
        assert!(
            incremental == rebuilt,
            "incremental unindex_clause diverged from full rebuild_head_index"
        );
    }

    /// A role-carrying variant so `unindex_clause` is exercised on the role /
    /// ground-endpoint / body-index postings too, not only concept heads.  A
    /// clause with a maximal role head and a ground body atom is worked off, then
    /// strengthened away; the incremental index must again match the rebuild.
    #[test]
    fn back_subsume_incremental_unindex_matches_rebuild_roles() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let r = sig.role("R");
        let o = ind_term(1);
        let cc = |body: Vec<Pred>, head: Vec<Lit>| ContextClause::new(body, head, true, &sig);
        let arena = vec![
            // 0: A(x) → R(x,o) ⊔ B(x) — maximal role head with a ground endpoint.
            cc(vec![cx(a, X)], vec![Lit::P(rl(r, X, o)), Lit::P(cx(b, X))]),
            // 1: A(x) → R(x,o) — strengthens 0.
            cc(vec![cx(a, X)], vec![Lit::P(rl(r, X, o))]),
            // 2: survivor.
            cc(vec![cx(b, X)], vec![Lit::P(cx(a, X))]),
        ];
        let mut ctx = Context::new(0, vec![], true, None);
        for cid in [0u32, 2] {
            ctx.delta.clause_keys.insert(cid);
            ctx.delta.index_active_clause(&arena, cid);
            ctx.delta.worked_off.push(cid);
            ctx.delta.index_clause(&arena, cid);
        }
        ctx.back_subsume(&arena, &sigs_of(&arena), &arena[1]);
        assert_eq!(
            ctx.worked_off().iter().collect::<Vec<u32>>(),
            vec![2u32],
            "clause 0 must be subsumed away"
        );
        let snapshot = |ctx: &Context| {
            (
                ctx.delta.head_concept_index.clone(),
                ctx.delta.head_role_index.clone(),
                ctx.delta.ground_role_source_index.clone(),
                ctx.delta.ground_role_target_index.clone(),
                ctx.delta.max_head_pred_index.clone(),
                ctx.delta.max_head_term_index.clone(),
                ctx.delta.ground_body_index.clone(),
                ctx.delta.bridge_index.clone(),
                ctx.delta.merge_clauses.clone(),
            )
        };
        let incremental = snapshot(&ctx);
        ctx.delta.rebuild_head_index(&arena);
        let rebuilt = snapshot(&ctx);
        assert!(
            incremental == rebuilt,
            "incremental unindex_clause (roles) diverged from full rebuild_head_index"
        );
    }

    /// End-to-end: a live disjunction strengthened to a unit by resolution
    /// (`A ⊑ B ⊔ C`, `C ⊑ B` ⟹ `A ⊑ B`) drives real back-subsumption of a
    /// worked-off clause through the incremental `unindex_clause` path.  The
    /// derived subsumption must be unchanged.
    #[test]
    fn disjunct_strengthening_backsubsumes_and_derives() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b, X)), Lit::P(cx(c, X))]),
            OntologyClause::new(vec![cx(c, X)], vec![Lit::P(cx(b, X))]),
        ];
        let mut e = Engine::new(sig, clauses, 0);
        e.run_for(&[a]);
        let sups = supers_of(&e, "A");
        assert!(
            sups.contains(&"B".to_string()),
            "expected A ⊑ B, got {sups:?}"
        );
        assert!(!e.inconsistent());
    }

    /// arXiv:1805.01396 Example 3 — the O+I+Q interaction that needs the Nom
    /// rule (additional nominals): A ⊑ ∃R.B1 ⊓ ∃R.B2, every B1/B2 element has
    /// an incoming S-edge from o, S is functional, ∃R.(B1⊓B2) ⊑ C.  Both
    /// anonymous R-successors of an A-element are S-successors of o, hence
    /// merged by functionality into one element (the additional nominal),
    /// which is then B1 ⊓ B2, so A ⊑ C.
    #[test]
    fn nom_rule_oiq_example3() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b1 = sig.concept("B1");
        let b2 = sig.concept("B2");
        let c = sig.concept("C");
        let rr = sig.role("R");
        let ss = sig.role("S");
        let o = ind_term(1);
        let f = fterm(1);
        let g = fterm(2);
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(rr, X, f))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b1, f))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(rr, X, g))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b2, g))]),
            OntologyClause::new(vec![cx(b1, X)], vec![Lit::P(rl(ss, o, X))]),
            OntologyClause::new(vec![cx(b2, X)], vec![Lit::P(rl(ss, o, X))]),
            // functionality of S: S(x,z1) ∧ S(x,z2) → z1 ≈ z2
            OntologyClause::new(
                vec![rl(ss, X, zvar(1)), rl(ss, X, zvar(2))],
                vec![Lit::eq(zvar(1), zvar(2))],
            ),
            // ∃R.(B1 ⊓ B2) ⊑ C
            OntologyClause::new(
                vec![rl(rr, zvar(1), X), cx(b1, X), cx(b2, X)],
                vec![Lit::P(cx(c, zvar(1)))],
            ),
        ];
        let mut e = Engine::new(sig, clauses, 0);
        e.run_for(&[a]);
        let sups = supers_of(&e, "A");
        assert!(
            sups.contains(&"C".to_string()),
            "expected A ⊑ C via the Nom rule, got {:?}",
            sups
        );
        assert!(!e.inconsistent());
    }

    /// Interning the context core by content hash (`core_index` / `central_index`
    /// keyed by `content_hash(core)` -> candidate ids, exact-compared) must
    /// preserve the exact dedup semantics of the old `HashMap<Vec<Pred>, usize>`:
    /// an identical core reuses its context (never creating a duplicate), a
    /// distinct core gets a distinct id, and the core lives only in
    /// `Context.core` (the single interning source of truth). Root and central
    /// successor cores stay in separate index domains, so an equal core in each
    /// must resolve to two different contexts. This is the memory-reduction
    /// invariant: the duplicate `Vec<Pred>` key is gone, dedup is unchanged.
    #[test]
    fn context_core_interning_dedup() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let mut e = Engine::new(sig, vec![], 0);

        let core_a = vec![cx(a, X)];
        let core_b = vec![cx(b, X)];

        // Same core -> same id, and no duplicate context is created.
        let id_a = e.get_or_create_context(core_a.clone(), true, Some(a));
        let n_after_first = e.contexts.len();
        let id_a2 = e.get_or_create_context(core_a.clone(), true, Some(a));
        assert_eq!(id_a, id_a2, "identical core must reuse the same context");
        assert_eq!(
            e.contexts.len(),
            n_after_first,
            "re-requesting an existing core must not create a context"
        );
        // The core is stored once, in Context.core.
        assert_eq!(e.contexts[id_a].core, core_a);

        // Distinct core -> distinct id.
        let id_b = e.get_or_create_context(core_b.clone(), true, Some(b));
        assert_ne!(id_a, id_b, "distinct cores must get distinct contexts");
        assert_eq!(e.contexts[id_b].core, core_b);

        // Root and central successor domains are kept separate: an equal core in
        // each must NOT be deduplicated together (root vs non-root ordering).
        let cid_a = e.central_successor_for_core(core_a.clone(), None);
        assert_ne!(
            id_a, cid_a,
            "a central core equal to a root core must be its own context"
        );
        assert_eq!(e.contexts[cid_a].core, core_a);
        // The central index dedups identical cores just like the root index.
        let cid_a2 = e.central_successor_for_core(core_a.clone(), None);
        assert_eq!(cid_a, cid_a2, "central index must dedup identical cores");
    }

    /// Negative control for Nom: without the functionality clause the two
    /// successors need not merge, so A ⊑ C must NOT be derived.
    #[test]
    fn nom_rule_no_counting_no_merge() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b1 = sig.concept("B1");
        let b2 = sig.concept("B2");
        let c = sig.concept("C");
        let rr = sig.role("R");
        let ss = sig.role("S");
        let o = ind_term(1);
        let f = fterm(1);
        let g = fterm(2);
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(rr, X, f))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b1, f))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(rr, X, g))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b2, g))]),
            OntologyClause::new(vec![cx(b1, X)], vec![Lit::P(rl(ss, o, X))]),
            OntologyClause::new(vec![cx(b2, X)], vec![Lit::P(rl(ss, o, X))]),
            OntologyClause::new(
                vec![rl(rr, zvar(1), X), cx(b1, X), cx(b2, X)],
                vec![Lit::P(cx(c, zvar(1)))],
            ),
        ];
        let mut e = Engine::new(sig, clauses, 0);
        e.run_for(&[a]);
        let sups = supers_of(&e, "A");
        assert!(
            !sups.contains(&"C".to_string()),
            "A ⊑ C must not be derived without functionality, got {:?}",
            sups
        );
        assert!(!e.inconsistent());
    }

    /// Filler-merge through a nominal (the Phase-1 witness, engine-level):
    /// A ⊑ ∃r.({o}⊓B), A ⊑ ∃r.({o}⊓C), B⊓C ⊑ E, ∃r.E ⊑ G entails A ⊑ G.
    /// Clausified with individuals as constants (DL8 for the {o} conjuncts:
    /// the filler definers imply x ≈ o).
    #[test]
    fn nominal_filler_merge() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let ee = sig.concept("E");
        let g = sig.concept("G");
        let d1 = sig.concept("__d1");
        let d2 = sig.concept("__d2");
        let r = sig.role("r");
        let o = ind_term(1);
        let f1 = fterm(1);
        let f2 = fterm(2);
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f1))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(d1, f1))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f2))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(d2, f2))]),
            // definers: __d1 ⊑ {o} ⊓ B, __d2 ⊑ {o} ⊓ C
            OntologyClause::new(vec![cx(d1, X)], vec![Lit::eq(X, o)]),
            OntologyClause::new(vec![cx(d1, X)], vec![Lit::P(cx(b, X))]),
            OntologyClause::new(vec![cx(d2, X)], vec![Lit::eq(X, o)]),
            OntologyClause::new(vec![cx(d2, X)], vec![Lit::P(cx(c, X))]),
            OntologyClause::new(vec![cx(b, X), cx(c, X)], vec![Lit::P(cx(ee, X))]),
            OntologyClause::new(
                vec![rl(r, X, zvar(1)), cx(ee, zvar(1))],
                vec![Lit::P(cx(g, X))],
            ),
        ];
        let mut e = Engine::new(sig, clauses, 0);
        e.run_for(&[a]);
        let sups = supers_of(&e, "A");
        assert!(
            sups.contains(&"G".to_string()),
            "expected A ⊑ G via nominal filler merge, got {:?}",
            sups
        );
        assert!(!e.inconsistent());
    }

    /// Hyper must pair the side clause with itself when ONE maximal head
    /// predicate fills two body positions: `A(x) → r(x,x)` and the asymmetry
    /// clause `r(x,z) ∧ r(z,x) → ⊥` give `A(x) → ⊥` only through the premise
    /// pair (side, side). Distinct roles (`s ⊑ r` keeps a second premise) and
    /// a role without the self loop must stay unaffected.
    #[test]
    fn hyper_pairs_a_self_loop_head_with_itself() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let r = sig.role("r");
        let f = fterm(1);
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, X))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(rl(r, X, f))]),
            OntologyClause::new(vec![rl(r, X, zvar(1)), rl(r, zvar(1), X)], vec![]),
        ];
        let prepared = Engine::prepare(sig, clauses, 0);
        let mut engine = Engine::from_prepared(&prepared);
        engine.run_for(&[a, b]);
        assert!(
            supers_of(&engine, "A").contains(&"owl:Nothing".to_string()),
            "asymmetry must exclude the self loop of A"
        );
        assert!(
            !supers_of(&engine, "B").contains(&"owl:Nothing".to_string()),
            "an ordinary r-successor is no asymmetry violation"
        );
    }

    /// Central successor strategy: a trigger derived only conditionally
    /// (`→ E(x) ∨ Q3(f(x))` via `E ∨ Q1`, `Q1 → Q2`, `Q2(x) ∧ r⁻(x,y) → Q3(y)`)
    /// must not enter the shared successor's core. Otherwise the successor's
    /// refutation, which here uses only the edge roles (`s ⊑ r ⊑ t ≡ s⁻` and
    /// `Asymmetric(s)` empty every role), returns conditioned on Q3 and only
    /// `A ⊑ E` is derived instead of `A ⊑ ⊥` (ORE fuzz case 1027).
    /// Grounded Hyper with an empty body: a ⊤-fact `→ Q(x)` (from
    /// `⊤ ⊑ ∃s.{c}`) holds at every individual. With `InverseFunctional(s)`
    /// every element is the unique s-predecessor of c, so `a ≉ b` is
    /// inconsistent; without grounding `→ Q(a)`, `→ Q(b)` the ground context
    /// never derived `s(a,c)`, `s(b,c)` (fuzz case mm_21_138_4).
    #[test]
    fn ground_context_grounds_top_facts_at_individuals() {
        let _test_env = crate::test_env::read();
        fn run(top_fact: bool) -> bool {
            let mut sig = Sig::default();
            let q = sig.concept("Q0");
            let nc = sig.concept("__nom__c");
            let s = sig.role("s");
            let (a, b, c) = (ind_term(1), ind_term(2), ind_term(3));
            let f1 = fterm(1);
            let cl = |body: Vec<Pred>, head: Vec<Lit>| OntologyClause::new(body, head);
            let mut clauses = vec![
                cl(vec![cx(q, X)], vec![Lit::P(rl(s, X, f1))]),
                cl(vec![cx(q, X)], vec![Lit::P(cx(nc, f1))]),
                cl(vec![cx(nc, X)], vec![Lit::eq(X, c)]),
                cl(vec![], vec![Lit::P(cx(nc, c))]),
                cl(vec![rl(s, zvar(1), X), rl(s, zvar(2), X)], vec![Lit::eq(zvar(1), zvar(2))]),
                cl(vec![], vec![Lit::ineq(a, b)]),
            ];
            if top_fact {
                clauses.push(cl(vec![], vec![Lit::P(cx(q, X))]));
            }
            let mut engine = Engine::new(sig, clauses, 0);
            engine.run_for(&[]);
            engine.inconsistent()
        }
        assert!(run(true), "⊤ ⊑ ∃s.{{c}} with inverse-functional s forces a ≈ b");
        assert!(!run(false), "without the ⊤-fact a and b need no s-edge");
    }

    /// Class-level trigger subsumption: the conditional triggers `r(x,f)`,
    /// `C(f)` and `rinv(f,x)` share the condition (residue `E(x)`); `r` and
    /// `rinv` derive each other by the inverse clauses, so one of them gets no
    /// hypothesis at the successor. The successor's refutation needs `rinv`
    /// and `C`; it returns conditioned on the kept triggers, which Pred
    /// resolves to `→ E(x)`.
    #[test]
    fn class_trigger_subsumption_drops_inverse_hypothesis_exactly() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let c = sig.concept("C");
        let e = sig.concept("E");
        let r = sig.role("r");
        let rinv = sig.role("rinv");
        let (f1, z) = (fterm(1), zvar(1));
        let cl = |b: Vec<Pred>, h: Vec<Lit>| OntologyClause::new(b, h);
        let clauses = vec![
            cl(vec![cx(a, X)], vec![Lit::P(cx(e, X)), Lit::P(rl(r, X, f1))]),
            cl(vec![cx(a, X)], vec![Lit::P(cx(e, X)), Lit::P(cx(c, f1))]),
            cl(vec![cx(a, X)], vec![Lit::P(cx(e, X)), Lit::P(rl(rinv, f1, X))]),
            cl(vec![rl(r, X, z)], vec![Lit::P(rl(rinv, z, X))]),
            cl(vec![rl(rinv, X, z)], vec![Lit::P(rl(r, z, X))]),
            cl(vec![cx(c, X), rl(rinv, X, z)], vec![]),
        ];
        let prepared = Engine::prepare(sig, clauses, 0);
        let mut engine = Engine::from_prepared(&prepared);
        engine.run_for(&[a]);
        assert!(
            supers_of(&engine, "A").contains(&"E".to_string()),
            "the refutation through the dropped hypothesis must still return: {:?}",
            supers_of(&engine, "A")
        );
        // `r` and `rinv` derive each other: one of them is withheld on the
        // single edge, the filler `C` is kept.
        assert_eq!(engine.class_dropped_hypotheses.get(), 1);
    }

    /// Class-hypothesis dropping keeps a trigger that a clause of another
    /// condition pushes: `rinv(f,x)` is pushed under residue `E(x)` (where
    /// `r(x,f)` is its partner) and again under residue `G(x)` (where it has
    /// none), so it is not dropped and every maximal successor atom has a
    /// covering clause at the end (`check_succ_cover`).
    #[test]
    fn class_trigger_subsumption_keeps_triggers_of_mixed_condition() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let c = sig.concept("C");
        let e = sig.concept("E");
        let g = sig.concept("G");
        let r = sig.role("r");
        let rinv = sig.role("rinv");
        let (f1, z) = (fterm(1), zvar(1));
        let cl = |b: Vec<Pred>, h: Vec<Lit>| OntologyClause::new(b, h);
        let clauses = vec![
            cl(vec![cx(a, X)], vec![Lit::P(cx(e, X)), Lit::P(rl(r, X, f1))]),
            cl(vec![cx(a, X)], vec![Lit::P(cx(e, X)), Lit::P(cx(c, f1))]),
            cl(vec![cx(a, X)], vec![Lit::P(cx(e, X)), Lit::P(rl(rinv, f1, X))]),
            cl(vec![cx(a, X)], vec![Lit::P(cx(g, X)), Lit::P(rl(rinv, f1, X))]),
            cl(vec![rl(r, X, z)], vec![Lit::P(rl(rinv, z, X))]),
            cl(vec![rl(rinv, X, z)], vec![Lit::P(rl(r, z, X))]),
            cl(vec![cx(c, X), rl(rinv, X, z)], vec![]),
        ];
        let prepared = Engine::prepare(sig, clauses, 0);
        let mut engine = Engine::from_prepared(&prepared);
        engine.run_for(&[a]);
        assert!(supers_of(&engine, "A").contains(&"E".to_string()));
        let (n, _, fails) = engine.check_succ_cover();
        assert!(n > 0);
        assert!(fails.is_empty(), "uncovered successor atoms: {fails:?}");
    }

    /// r-Pred with no A_i for merge-tied contexts (fuzz s1737): `{c} ⊑ A5`,
    /// `A1 ⊑ {b}`, `{c} ⊑ A1`. The ground context derives `c ≈ b` and `A5(b)`;
    /// the A1 context holds `→ x ≈ b`, which blocks r-Succ (side condition
    /// (*)), so `A5(b)` reaches it only through its subscription to `b`, and
    /// Eq turns it into `A1 ⊑ A5`.
    #[test]
    fn merge_tied_context_receives_ground_facts_of_its_individual() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a1 = sig.concept("A1");
        let a5 = sig.concept("A5");
        let nb = sig.concept("__nom__b");
        let nc = sig.concept("__nom__c");
        let (b, c) = (ind_term(1), ind_term(2));
        let cl = |body: Vec<Pred>, head: Vec<Lit>| OntologyClause::new(body, head);
        let clauses = vec![
            cl(vec![cx(nc, X)], vec![Lit::P(cx(a5, X))]),
            cl(vec![cx(a1, X)], vec![Lit::P(cx(nb, X))]),
            cl(vec![cx(nc, X)], vec![Lit::P(cx(a1, X))]),
            cl(vec![], vec![Lit::P(cx(nb, b))]),
            cl(vec![cx(nb, X)], vec![Lit::eq(X, b)]),
            cl(vec![], vec![Lit::P(cx(nc, c))]),
            cl(vec![cx(nc, X)], vec![Lit::eq(X, c)]),
        ];
        let mut engine = Engine::new(sig, clauses, 0);
        engine.run_for(&[a1, a5]);
        assert!(
            supers_of(&engine, "A1").contains(&"A5".to_string()),
            "A1 ⊑ {{b}} = {{c}} ⊑ A5: {:?}", supers_of(&engine, "A1")
        );
    }

    #[test]
    fn central_core_excludes_conditional_triggers() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let e = sig.concept("E");
        let g = sig.concept("G");
        let q0 = sig.concept("Q0");
        let q1 = sig.concept("Q1");
        let q2 = sig.concept("Q2");
        let q3 = sig.concept("Q3");
        let r = sig.role("r");
        let ir = sig.role("__inv__r");
        let s = sig.role("s");
        let is = sig.role("__inv__s");
        let t = sig.role("t");
        let (f1, f2, z) = (fterm(1), fterm(2), zvar(1));
        let cl = |b: Vec<Pred>, h: Vec<Pred>| OntologyClause::new(b, h.into_iter().map(Lit::P).collect());
        let clauses = vec![
            cl(vec![rl(r, X, z)], vec![rl(ir, z, X)]),
            cl(vec![rl(ir, X, z)], vec![rl(r, z, X)]),
            cl(vec![cx(q0, X)], vec![rl(ir, X, f1)]),
            cl(vec![cx(q0, X)], vec![cx(g, f1)]),
            cl(vec![cx(g, z), rl(ir, X, z)], vec![cx(q0, X)]),
            cl(vec![cx(a, X)], vec![cx(q0, X)]),
            cl(vec![cx(e, X), cx(q1, X)], vec![]),
            cl(vec![], vec![cx(e, X), cx(q1, X)]),
            cl(vec![rl(s, X, z)], vec![rl(is, z, X)]),
            cl(vec![rl(is, X, z)], vec![rl(s, z, X)]),
            cl(vec![cx(q3, X)], vec![rl(is, X, f2)]),
            cl(vec![cx(q3, X)], vec![cx(g, f2)]),
            cl(vec![cx(g, z), rl(is, X, z)], vec![cx(q3, X)]),
            cl(vec![cx(q2, X), rl(ir, X, z)], vec![cx(q3, z)]),
            cl(vec![cx(q1, X)], vec![cx(q2, X)]),
            cl(vec![rl(s, X, z), rl(s, z, X)], vec![]),
            cl(vec![rl(s, X, z)], vec![rl(r, X, z)]),
            cl(vec![rl(r, X, z)], vec![rl(t, X, z)]),
            cl(vec![rl(t, X, z)], vec![rl(s, z, X)]),
        ];
        let prepared = Engine::prepare(sig, clauses, 0);
        let mut engine = Engine::from_prepared(&prepared);
        engine.run_for(&[a]);
        assert!(
            supers_of(&engine, "A").contains(&"owl:Nothing".to_string()),
            "A needs an r-predecessor but r is empty: {:?}", supers_of(&engine, "A")
        );
    }

    #[test]
    fn guarded_role_hyper_index_preserves_absorbed_existential() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let r = sig.role("r");
        let f = fterm(1);
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(c, f))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f))]),
            OntologyClause::new(
                vec![cx(c, zvar(1)), rl(r, X, zvar(1))],
                vec![Lit::P(cx(d, X))],
            ),
        ];
        let prepared = Engine::prepare(sig, clauses, 0);
        assert!(prepared.ont.clauses_cand(&rl(r, X, f)).is_empty());
        assert_eq!(
            prepared.ont.role_target_concept_body.get(&r),
            Some(&vec![(c, 2)])
        );

        let mut engine = Engine::from_prepared(&prepared);
        engine.run_for(&[a]);
        let supers = supers_of(&engine, "A");
        assert!(
            supers.contains(&"D".to_string()),
            "guarded role lookup lost A ⊑ D: {supers:?}"
        );
    }

    /// ABox + nominal unsat: C(o) asserted, B ⊑ {o}, B ⊓ owl-disjoint with C
    /// via B(x) ∧ C(x) → ⊥, and A ⊑ ∃r.B forces the successor to BE o, which
    /// is both B and C — A is unsatisfiable.
    #[test]
    fn nominal_ground_clash() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let r = sig.role("r");
        let o = ind_term(1);
        let f = fterm(1);
        let clauses = vec![
            OntologyClause::new(vec![], vec![Lit::P(cx(c, o))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b, f))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::eq(X, o)]),
            OntologyClause::new(vec![cx(b, X), cx(c, X)], vec![]),
        ];
        let mut e = Engine::new(sig, clauses, 0);
        e.run_for(&[a]);
        let sups = supers_of(&e, "A");
        assert!(
            sups.contains(&"owl:Nothing".to_string()),
            "expected A unsatisfiable (successor is o, which is C and B), got {:?}",
            sups
        );
    }

    #[test]
    fn asserted_ground_equality_merge_transfers_labels_and_links() {
        let _test_env = crate::test_env::read();
        let a = ind_term(1);
        let alias = ind_term(2);
        let other = ind_term(3);
        let concept = cx(7, alias);
        let canonical_concept = cx(7, a);
        let role = rl(11, alias, other);
        let canonical_role = rl(11, a, other);
        let clauses = vec![
            OntologyClause::new(vec![], vec![Lit::eq(alias, a)]),
            OntologyClause::new(vec![], vec![Lit::P(concept)]),
            OntologyClause::new(vec![], vec![Lit::P(canonical_concept)]),
            OntologyClause::new(vec![], vec![Lit::P(role)]),
            OntologyClause::new(vec![cx(8, X)], vec![Lit::eq(X, alias)]),
        ];

        let (merged, max_ind, stats) = merge_asserted_ground_equalities(clauses);
        assert_eq!(max_ind, 3, "fresh nominal allocation retains input ids");
        assert_eq!(stats.asserted_pairs, 1);
        assert_eq!(stats.merged_aliases, 1);
        assert!(merged.iter().any(|clause| {
            clause.body.is_empty() && clause.head == vec![Lit::P(canonical_concept)]
        }));
        assert_eq!(
            merged
                .iter()
                .filter(|clause| clause.body.is_empty()
                    && clause.head == vec![Lit::P(canonical_concept)])
                .count(),
            1,
            "representative labels form a set"
        );
        assert!(merged.iter().any(|clause| {
            clause.body.is_empty() && clause.head == vec![Lit::P(canonical_role)]
        }));
        assert!(merged
            .iter()
            .any(|clause| { clause.body == vec![cx(8, X)] && clause.head == vec![Lit::eq(X, a)] }));
        assert!(!merged.iter().any(|clause| {
            clause.head == vec![Lit::eq(alias, a)]
                || clause.head == vec![Lit::P(concept)]
                || clause.head == vec![Lit::P(role)]
        }));
    }

    #[test]
    fn asserted_same_and_different_individuals_collapse_to_clash() {
        let _test_env = crate::test_env::read();
        let a = ind_term(1);
        let alias = ind_term(2);
        let clauses = vec![
            OntologyClause::new(vec![], vec![Lit::eq(alias, a)]),
            OntologyClause::new(vec![], vec![Lit::ineq(alias, a)]),
        ];
        let (merged, _, stats) = merge_asserted_ground_equalities(clauses);
        assert_eq!(stats.merged_aliases, 1);
        assert_eq!(merged.len(), 1);
        assert!(merged[0].body.is_empty() && merged[0].head.is_empty());
    }

    #[test]
    fn disjunctive_ground_equality_is_not_an_asserted_merge() {
        let _test_env = crate::test_env::read();
        let a = ind_term(1);
        let b = ind_term(2);
        let clauses = vec![OntologyClause::new(
            vec![],
            vec![Lit::eq(b, a), Lit::P(cx(7, X))],
        )];
        let (merged, _, stats) = merge_asserted_ground_equalities(clauses);
        assert_eq!(stats.asserted_pairs, 0);
        assert_eq!(stats.merged_aliases, 0);
        assert_eq!(merged[0].head, vec![Lit::P(cx(7, X)), Lit::eq(b, a)]);
    }

    #[test]
    fn ground_hyper_uses_bound_role_endpoints_without_order_dependence() {
        let _test_env = crate::test_env::read();
        fn run(facts_reversed: bool) {
            let mut sig = Sig::default();
            let c = sig.concept("C");
            let d = sig.concept("D");
            let e = sig.concept("E");
            let r = sig.role("R");
            let left = ind_term(1);
            let right = ind_term(2);
            let mut facts = vec![
                OntologyClause::new(vec![], vec![Lit::P(cx(c, right))]),
                OntologyClause::new(vec![], vec![Lit::P(rl(r, left, right))]),
                OntologyClause::new(vec![], vec![Lit::P(rl(r, right, left))]),
                // Mixed fixed/variable roles are the nominal-calculus shape
                // used by functionality and r-Succ (`S(o,y)`). They must be
                // present in the corresponding one-endpoint posting too.
                OntologyClause::new(vec![], vec![Lit::P(rl(r, left, Y))]),
                OntologyClause::new(vec![], vec![Lit::P(rl(r, Y, right))]),
            ];
            if facts_reversed {
                facts.reverse();
            }
            let mut clauses = vec![
                // Binding C(y) first selects only R(_, right) by target.
                OntologyClause::new(
                    vec![cx(c, zvar(1)), rl(r, X, zvar(1))],
                    vec![Lit::P(cx(d, X))],
                ),
                // The inverse orientation selects only R(right, _) by source.
                OntologyClause::new(
                    vec![cx(c, zvar(1)), rl(r, zvar(1), X)],
                    vec![Lit::P(cx(e, X))],
                ),
            ];
            clauses.extend(facts);
            let mut engine = Engine::new(sig, clauses, 0);
            engine.run_for(&[]);
            let ground_id = engine.ground_ctx.expect("ground context");
            let context = &engine.contexts[ground_id];
            let arena = &engine.cc_arena[context.root as usize];
            let has = |predicate: Pred| {
                context.worked_off().iter().any(|cid| {
                    let clause = &arena[cid as usize];
                    clause.body.is_empty() && clause.head == vec![Lit::P(predicate)]
                })
            };
            assert!(has(cx(d, left)));
            assert!(has(cx(e, left)));
            assert!(!context.ground_role_target((r, right)).is_empty());
            assert!(!context.ground_role_source((r, right)).is_empty());
            assert!(context.ground_role_source((r, left)).len() >= 2);
            assert!(context.ground_role_target((r, right)).len() >= 2);
        }

        run(false);
        run(true);
    }

    #[test]
    fn resource_backstops_mark_the_engine_incomplete() {
        let _test_env = crate::test_env::read();
        let mut e = Engine::new(Sig::default(), Vec::new(), 0);
        assert!(!e.incomplete());
        e.message_truncated = true;
        assert!(e.incomplete());
        e.message_truncated = false;
        e.nom_truncated.set(true);
        assert!(e.incomplete());
    }

    #[test]
    fn exact_max_head_pred_index_separates_terms() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let p1 = cx(7, fterm(1));
        let p2 = cx(7, fterm(2));
        let arena = vec![
            ContextClause::new(vec![], vec![Lit::P(p1)], false, &sig),
            ContextClause::new(vec![], vec![Lit::P(p2)], false, &sig),
        ];
        let mut ctx = Context::new(0, vec![], false, None);
        for cid in 0..arena.len() as u32 {
            ctx.delta.worked_off.push(cid);
            ctx.delta.index_clause(&arena, cid);
        }

        assert_eq!(
            ctx.delta.head_concept_index.get(&7).unwrap().as_slice(),
            &[0, 1]
        );
        assert_eq!(
            ctx.delta.max_head_pred_index.get(&p1).unwrap().as_slice(),
            &[0]
        );
        assert_eq!(
            ctx.delta.max_head_pred_index.get(&p2).unwrap().as_slice(),
            &[1]
        );
    }

    #[test]
    fn max_head_term_index_matches_sequoia_eq_lookup() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let f1 = fterm(1);
        let f2 = fterm(2);
        let f3 = fterm(3);
        let o = ind_term(1);
        let arena = vec![
            ContextClause::new(vec![], vec![Lit::P(cx(1, f1))], false, &sig),
            ContextClause::new(
                vec![],
                vec![Lit::P(Pred::Role {
                    iri: 1,
                    s: X,
                    t: f2,
                })],
                false,
                &sig,
            ),
            ContextClause::new(vec![], vec![Lit::eq(f3, o)], false, &sig),
        ];
        let mut ctx = Context::new(0, vec![], false, None);
        for cid in 0..arena.len() as u32 {
            ctx.delta.worked_off.push(cid);
            ctx.delta.index_clause(&arena, cid);
        }

        assert_eq!(ctx.delta.max_head_term_index[&f1].as_slice(), &[0]);
        assert_eq!(ctx.delta.max_head_term_index[&f2].as_slice(), &[1]);
        assert_eq!(ctx.delta.max_head_term_index[&X].as_slice(), &[1]);
        assert_eq!(ctx.delta.max_head_term_index[&f3].as_slice(), &[2]);
        assert!(!ctx.delta.max_head_term_index.contains_key(&o));
    }

    #[test]
    fn sequoia_active_redundancy_index_matches_linear_subsumption() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let o = ind_term(1);
        let p1 = cx(1, o);
        let p2 = cx(2, o);
        let h1 = Lit::P(cx(3, o));
        let h2 = Lit::P(cx(4, o));
        let mut arena = vec![
            ContextClause::new(vec![], vec![h1], false, &sig),
            ContextClause::new(vec![p1], vec![h2], false, &sig),
            ContextClause::new(vec![p2], vec![], false, &sig),
        ];
        // Inflate a shared head to exercise a case that made the former
        // posting-list scan expensive.
        for i in 0..32 {
            arena.push(ContextClause::new(
                vec![cx(100 + i, o)],
                vec![h1],
                false,
                &sig,
            ));
        }
        let mut ctx = Context::new(0, vec![], false, None);
        for cid in 0..arena.len() as u32 {
            ctx.delta.clause_keys.insert(cid);
            ctx.delta.index_active_clause(&arena, cid);
            if cid % 2 == 0 {
                ctx.delta.worked_off.push(cid);
                ctx.delta.index_clause(&arena, cid);
            } else {
                ctx.todo.push_back(cid);
            }
        }

        let bodies = vec![vec![], vec![p1], vec![p2], vec![p1, p2], vec![cx(131, o)]];
        let heads = vec![vec![], vec![h1], vec![h2], vec![h1, h2]];
        for body in bodies {
            for head in &heads {
                let incoming = ContextClause::new(body.clone(), head.clone(), false, &sig);
                let expected = ctx
                    .clause_keys_iter()
                    .any(|cid| arena[cid as usize].test_strengthening(&incoming) == -1);
                let actual = ctx.fwd_subsumed(&arena, &sigs_of(&arena), &incoming, None);
                assert_eq!(
                    actual, expected,
                    "indexed and linear forward subsumption differ for {:?}",
                    incoming
                );
            }
        }
    }

    /// Deterministic pseudo-random clause population used by the `ClauseSig`
    /// screen tests below.  A small predicate/literal alphabet with a lot of
    /// reuse is what makes subsumption pairs actually occur; a wide alphabet
    /// would make almost every pair trivially incomparable and the test
    /// vacuous.
    fn screen_population(sig: &Sig, root: bool, n: usize) -> Vec<ContextClause> {
        let o = ind_term(1);
        let preds = [
            cx(1, X),
            cx(2, X),
            cx(3, X),
            cx(1, o),
            rl(7, X, o),
            rl(7, X, Y),
            rl(8, X, Y),
            cx(4, Y),
        ];
        let lits = [
            Lit::P(cx(11, X)),
            Lit::P(cx(12, X)),
            Lit::P(cx(13, X)),
            Lit::P(rl(7, X, o)),
            Lit::P(rl(9, X, Y)),
            Lit::eq(X, o),
            Lit::ineq(X, o),
            Lit::eq(Y, o),
        ];
        let mut state = 0x2545_f491_4f6c_dd1du64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            // Subset-heavy sampling: pick each alphabet element independently
            // with probability ~1/3, so bodies/heads of very different sizes
            // and genuine subset pairs both occur often.
            let (bm, hm) = (next(), next());
            let body: Vec<Pred> = preds
                .iter()
                .enumerate()
                .filter(|(i, _)| (bm >> (i * 3)) % 3 == 0)
                .map(|(_, &p)| p)
                .collect();
            let head: Vec<Lit> = lits
                .iter()
                .enumerate()
                .filter(|(i, _)| (hm >> (i * 3)) % 3 == 0)
                .map(|(_, &l)| l)
                .collect();
            out.push(ContextClause::new(body, head, root, sig));
        }
        out
    }

    /// Safety contract of the dense subsumption screen: it may only ever reject
    /// a candidate that genuinely does not subsume.  A single false negative
    /// would silently drop a redundancy elimination — forward subsumption would
    /// admit a clause it should have skipped, back subsumption would keep a
    /// clause it should have removed — so this is the property that makes the
    /// screen fixpoint-preserving rather than merely fast.
    #[test]
    fn clause_sig_screen_never_rejects_a_genuine_subsumer() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        for &root in &[false, true] {
            let pop = screen_population(&sig, root, 400);
            let sigs = sigs_of(&pop);
            let mut witnessed = 0usize;
            for (i, a) in pop.iter().enumerate() {
                for (j, b) in pop.iter().enumerate() {
                    if a.strengthens(b) {
                        witnessed += 1;
                        assert!(
                            sigs[i].may_strengthen(&sigs[j]),
                            "screen rejected a real subsumer: {a:?} strengthens {b:?}"
                        );
                    }
                }
            }
            // Guard against a vacuous pass: the population must actually contain
            // subsumption pairs beyond the reflexive ones.
            assert!(
                witnessed > pop.len(),
                "population produced no non-reflexive subsumption pairs ({witnessed})"
            );
        }
    }

    /// The screen must also be selective enough to be worth its keep: on a
    /// population where most pairs are incomparable it has to reject the large
    /// majority of candidates without consulting the clause.
    #[test]
    fn clause_sig_screen_rejects_most_non_subsumers() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let pop = screen_population(&sig, false, 200);
        let sigs = sigs_of(&pop);
        let (mut pairs, mut passed, mut real) = (0usize, 0usize, 0usize);
        for (i, a) in pop.iter().enumerate() {
            for (j, b) in pop.iter().enumerate() {
                pairs += 1;
                if sigs[i].may_strengthen(&sigs[j]) {
                    passed += 1;
                }
                if a.strengthens(b) {
                    real += 1;
                }
            }
        }
        assert!(
            passed * 2 < pairs,
            "screen let through {passed}/{pairs} pairs ({real} real) — no filtering value"
        );
    }

    /// Forward subsumption with the screen must return exactly what an
    /// unscreened linear scan over the active clause set returns, for every
    /// incoming clause drawn from the same alphabet.  This is the end-to-end
    /// equivalence the screen has to preserve at the call site, indexes
    /// included.
    #[test]
    fn screened_fwd_subsumed_matches_unscreened_linear_scan() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let arena = screen_population(&sig, false, 240);
        let sigs = sigs_of(&arena);
        let mut ctx = Context::new(0, vec![], false, None);
        for cid in 0..arena.len() as u32 {
            if ctx.delta.clause_keys.insert(cid) {
                ctx.delta.index_active_clause(&arena, cid);
                if cid % 3 == 0 {
                    ctx.delta.worked_off.push(cid);
                    ctx.delta.index_clause(&arena, cid);
                } else {
                    ctx.todo.push_back(cid);
                }
            }
        }
        let probes = screen_population(&sig, false, 240);
        let mut hits = 0usize;
        for (k, incoming) in probes.iter().enumerate() {
            // Exercise the `exclude` path too (the work-off re-check passes the
            // clause's own arena id).
            let exclude = if k % 4 == 0 {
                arena
                    .iter()
                    .position(|c| c.body == incoming.body && c.head == incoming.head)
                    .map(|i| i as u32)
            } else {
                None
            };
            let expected = ctx
                .clause_keys_iter()
                .any(|cid| Some(cid) != exclude && arena[cid as usize].strengthens(incoming));
            let actual = ctx.fwd_subsumed(&arena, &sigs, incoming, exclude);
            assert_eq!(
                actual, expected,
                "screened and unscreened forward subsumption differ for {incoming:?}"
            );
            hits += expected as usize;
        }
        assert!(hits > 0, "no probe was subsumed — the test proves nothing");
        assert!(hits < probes.len(), "every probe was subsumed — degenerate");
    }

    /// Back subsumption with the screen must remove exactly the clause set an
    /// unscreened scan removes.  Removing too few leaves redundant clauses
    /// alive (slower but sound); removing too many would drop a clause that is
    /// NOT entailed by the survivor, which is a completeness bug — so the
    /// removal sets are compared for equality, not inclusion.
    #[test]
    fn screened_back_subsume_removes_the_same_clauses() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let arena = screen_population(&sig, false, 200);
        let sigs = sigs_of(&arena);
        let strengtheners = screen_population(&sig, false, 60);
        let mut checked = 0usize;
        for clause in &strengtheners {
            let mut ctx = Context::new(0, vec![], false, None);
            for cid in 0..arena.len() as u32 {
                if ctx.delta.clause_keys.insert(cid) {
                    ctx.delta.index_active_clause(&arena, cid);
                    ctx.delta.worked_off.push(cid);
                    ctx.delta.index_clause(&arena, cid);
                }
            }
            let before: HashSet<u32> = ctx.clause_keys_iter().collect();
            let expected: HashSet<u32> = before
                .iter()
                .copied()
                .filter(|&cid| {
                    let candidate = &arena[cid as usize];
                    clause.strengthens(candidate)
                        && !(candidate.body == clause.body && candidate.head == clause.head)
                })
                .collect();
            ctx.back_subsume(&arena, &sigs, clause);
            let after: HashSet<u32> = ctx.clause_keys_iter().collect();
            let removed: HashSet<u32> = before.difference(&after).copied().collect();
            assert_eq!(
                removed, expected,
                "screened back subsumption removed a different set for {clause:?}"
            );
            checked += removed.len();
        }
        assert!(checked > 0, "no clause was ever back-subsumed — vacuous");
    }

    /// The dense signature array must stay in lockstep with the clause arena:
    /// every arena id indexes a `ClauseSig` describing exactly that clause.
    /// The subsumption scans index `cc_sig` by arena id with no bounds fallback,
    /// so a drift here would mis-screen (or panic) rather than fail loudly.
    #[test]
    fn clause_sig_array_mirrors_the_clause_arena() {
        let _test_env = crate::test_env::read();
        let clauses = vec![
            OntologyClause::new(vec![cx(1, X)], vec![Lit::P(cx(2, X))]),
            OntologyClause::new(vec![cx(2, X)], vec![Lit::P(cx(3, X)), Lit::P(cx(4, X))]),
            OntologyClause::new(vec![cx(3, X), cx(4, X)], vec![]),
            OntologyClause::new(vec![cx(1, X)], vec![Lit::P(rl(5, X, fterm(1)))]),
            OntologyClause::new(vec![cx(1, X)], vec![Lit::P(cx(2, fterm(1)))]),
        ];
        let mut sig = Sig::default();
        for name in ["A", "B", "C", "D", "E", "F"] {
            sig.concept(name);
        }
        let mut e = Engine::new(sig, clauses, 0);
        e.run();
        for d in 0..2usize {
            assert_eq!(
                e.cc_sig[d].len(),
                e.cc_arena[d].len(),
                "cc_sig/cc_arena length drift in domain {d}"
            );
            for (i, c) in e.cc_arena[d].iter().enumerate() {
                assert_eq!(
                    e.cc_sig[d][i],
                    ClauseSig::of(c),
                    "cc_sig[{d}][{i}] does not describe its arena clause"
                );
            }
        }
        assert!(
            e.cc_arena[0].len() + e.cc_arena[1].len() > 5,
            "run derived too little to exercise the arena"
        );
    }

    #[test]
    fn sequoia_redundancy_trie_removes_exact_supersets() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let a = cx(1, X);
        let b = cx(2, X);
        let c = Lit::P(cx(3, X));
        let d = Lit::P(cx(4, X));
        let strong = ContextClause::new(vec![a], vec![c], false, &sig);
        let equal = ContextClause::new(vec![a], vec![c], false, &sig);
        let weak_body = ContextClause::new(vec![a, b], vec![c], false, &sig);
        let weak_head = ContextClause::new(vec![a], vec![c, d], false, &sig);
        let incomparable = ContextClause::new(vec![b], vec![d], false, &sig);
        let clauses = [equal, weak_body, weak_head, incomparable];
        let mut trie = RedundancyTrie::default();
        for (cid, clause) in clauses.iter().enumerate() {
            trie.insert(clause, cid as u32);
        }

        assert!(trie.contains_subset(&strong, None));
        assert!(!trie.contains_subset(&strong, Some(0)));
        let mut removed = trie.remove_supersets(&strong);
        removed.sort_unstable();
        assert_eq!(removed, vec![0, 1, 2]);
        assert!(!trie.contains_subset(&strong, None));
        assert!(trie.contains_subset(&clauses[3], None));
    }

    #[test]
    fn local_pred_pins_triggering_clause_like_sequoia() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let max = cx(a, fterm(1));
        let other = cx(b, X);
        let guard = cx(c, X);
        let mut e = Engine::new(sig, vec![], 0);
        e.contexts.push(Context::new(0, vec![], false, None));
        e.cc_arena[0] = vec![
            ContextClause::new(vec![], vec![Lit::P(max)], false, &e.sig),
            ContextClause::new(vec![], vec![Lit::P(other)], false, &e.sig),
        ];
        for cid in 0..e.cc_arena[0].len() as u32 {
            e.contexts[0].delta.worked_off.push(cid);
            e.contexts[0].delta.index_clause(&e.cc_arena[0], cid);
        }
        e.pred_interned.push(PredClause {
            body: vec![max, other],
            head: vec![],
            resolve: Vec::new(),
        });
        e.certificate_history = Some(Vec::new());
        e.pred_origins.push(Some(PredOrigin {
            sender_context_index: 0,
            sender_clause_id: 0,
            edge_label: X,
        }));
        e.contexts[0]
            .neighbor_pred_body_index
            .entry(max)
            .or_default()
            .push(0);

        let side = ContextClause::new(vec![guard], vec![Lit::P(max)], false, &e.sig);
        e.cc_arena[0].push(side.clone());
        let local = e.pred_local_inner(0, &side, max, false);
        assert_eq!(local.len(), 1);
        assert_eq!(local[0].body, vec![guard]);
        let evidence = e
            .pred_local_rule_evidence(0, 2, max, &local[0], false)
            .expect("production Pred path must retain exact provenance");
        let CbLiveRuleEvidence::Pred {
            sender_context_index,
            sender_clause_id,
            provider_clause_ids,
            matched_predicates,
            ..
        } = evidence
        else {
            panic!("expected Pred evidence")
        };
        assert_eq!(sender_context_index, 0);
        assert_eq!(sender_clause_id, 0);
        assert_eq!(provider_clause_ids, vec![2, 1]);
        assert_eq!(
            matched_predicates,
            vec![CbLivePred::from(max), CbLivePred::from(other)]
        );

        // The complementary event remains complete: if the Pred clause arrives
        // after both providers, it joins against the full worked-off index.
        let late = e.pred_from_neighbor(0, &e.pred_interned[0], false);
        assert_eq!(late.len(), 1);
        assert!(late[0].body.is_empty());
    }

    #[test]
    fn incremental_pred_join_matches_sequoia_cartesian_antichain() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let p1 = cx(sig.concept("P1"), X);
        let p2 = cx(sig.concept("P2"), X);
        let p3 = cx(sig.concept("P3"), X);
        let a = cx(sig.concept("A"), X);
        let b = cx(sig.concept("B"), X);
        let h = Lit::P(cx(sig.concept("H"), X));
        let mut e = Engine::new(sig, vec![], 0);
        e.contexts.push(Context::new(0, vec![], false, None));
        // Two premises have two providers; the third has an additional mixed
        // provider. Both width orders retain the same two unit bodies {A}
        // and {B} from all twelve selections; mixed bodies are redundant.
        e.cc_arena[0] = vec![
            ContextClause::new(vec![a], vec![Lit::P(p1)], false, &e.sig),
            ContextClause::new(vec![b], vec![Lit::P(p1)], false, &e.sig),
            ContextClause::new(vec![a], vec![Lit::P(p2)], false, &e.sig),
            ContextClause::new(vec![b], vec![Lit::P(p2)], false, &e.sig),
            ContextClause::new(vec![a], vec![Lit::P(p3)], false, &e.sig),
            ContextClause::new(vec![b], vec![Lit::P(p3)], false, &e.sig),
            ContextClause::new(vec![a, b], vec![Lit::P(p3)], false, &e.sig),
        ];
        for cid in 0..e.cc_arena[0].len() as u32 {
            e.contexts[0].delta.worked_off.push(cid);
            e.contexts[0].delta.index_clause(&e.cc_arena[0], cid);
        }
        let pred = PredClause {
            body: vec![p1, p2, p3],
            head: vec![h],
            resolve: Vec::new(),
        };

        let incremental = e.pred_from_neighbor_ordered(0, &pred, false, false);
        let wide = e.pred_from_neighbor_ordered(0, &pred, false, true);
        let mut cartesian = PredResultBuffer::default();
        for first in [0usize, 1] {
            for second in [2usize, 3] {
                for third in [4usize, 5, 6] {
                    let mut body = Vec::new();
                    body.extend_from_slice(&e.cc_arena[0][first].body);
                    body.extend_from_slice(&e.cc_arena[0][second].body);
                    body.extend_from_slice(&e.cc_arena[0][third].body);
                    push_nonredundant_pred_result(
                        &mut cartesian,
                        ContextClause::new(body, vec![h], false, &e.sig),
                    );
                }
            }
        }
        let canonical = |clauses: Vec<ContextClause>| {
            clauses
                .into_iter()
                .map(|clause| (clause.body, clause.head))
                .collect::<BTreeSet<_>>()
        };
        let expected = canonical(cartesian.into_vec());
        assert_eq!(canonical(incremental), expected);
        assert_eq!(canonical(wide), expected);
    }

    /// The left-deep antichain join in `pred_local_inner` must retain exactly
    /// the antichain the full Cartesian product enumeration retained.  Anything
    /// missing is a completeness bug (a Pred conclusion never reaches the
    /// context); anything extra is redundant work the antichain was supposed to
    /// remove.  The scenarios below are randomised over premise counts,
    /// provider bodies and disjunctive heads, and include the shape that stalls
    /// on ORE 1194: several premises each with many incomparable providers.
    #[test]
    fn local_pred_left_deep_join_matches_full_product_antichain() {
        let _test_env = crate::test_env::read();
        let canonical = |clauses: Vec<ContextClause>| {
            clauses
                .into_iter()
                .map(|clause| (clause.body, clause.head))
                .collect::<BTreeSet<_>>()
        };
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut compared = 0usize;
        let mut nonempty = 0usize;
        for scenario in 0..40usize {
            let mut sig = Sig::default();
            let premises: Vec<Pred> = (0..3 + scenario % 3)
                .map(|i| cx(sig.concept(&format!("P{i}")), X))
                .collect();
            let guards: Vec<Pred> = (0..4)
                .map(|i| cx(sig.concept(&format!("G{i}")), X))
                .collect();
            let extra: Vec<Lit> = (0..3)
                .map(|i| Lit::P(cx(sig.concept(&format!("H{i}")), X)))
                .collect();
            let trigger = cx(sig.concept("T"), fterm(1));
            let mut e = Engine::new(sig, vec![], 0);
            e.contexts.push(Context::new(0, vec![], false, None));

            // Providers: for each premise, a handful of clauses with that
            // premise maximal in the head, with pseudo-random bodies and
            // sometimes an extra head disjunct.
            let mut arena: Vec<ContextClause> = Vec::new();
            for premise in &premises {
                let providers = 2 + (next() % 4) as usize;
                for _ in 0..providers {
                    let mask = next();
                    let body: Vec<Pred> = guards
                        .iter()
                        .enumerate()
                        .filter(|(i, _)| (mask >> (i * 5)) % 3 == 0)
                        .map(|(_, &p)| p)
                        .collect();
                    let mut head = vec![Lit::P(*premise)];
                    if mask % 7 == 0 {
                        head.push(extra[(mask % 3) as usize]);
                    }
                    arena.push(ContextClause::new(body, head, false, &e.sig));
                }
            }
            e.cc_arena[0] = arena;
            e.cc_sig[0] = e.cc_arena[0].iter().map(ClauseSig::of).collect();
            for cid in 0..e.cc_arena[0].len() as u32 {
                e.contexts[0].delta.worked_off.push(cid);
                e.contexts[0].delta.index_clause(&e.cc_arena[0], cid);
            }

            // A neighbour Pred clause whose body is the pinned trigger plus
            // every premise, i.e. a multi-dimension local Pred join.
            let mut body = vec![trigger];
            body.extend(premises.iter().copied());
            body.sort();
            body.dedup();
            let head = if scenario % 2 == 0 {
                vec![extra[0]]
            } else {
                vec![extra[0], extra[1]]
            };
            e.pred_interned.push(PredClause { body, head, resolve: Vec::new() });
            e.contexts[0]
                .neighbor_pred_body_index
                .entry(trigger)
                .or_default()
                .push(0);

            let side = ContextClause::new(
                vec![guards[scenario % guards.len()]],
                vec![Lit::P(trigger)],
                false,
                &e.sig,
            );
            let joined = e.pred_local_inner(0, &side, trigger, false);
            let reference = e.pred_local_full_product_reference(0, &side, trigger, false);
            assert_eq!(
                canonical(joined),
                canonical(reference),
                "left-deep join and full product disagree in scenario {scenario}"
            );
            compared += 1;
            nonempty += usize::from(!e.pred_local_inner(0, &side, trigger, false).is_empty());
        }
        assert_eq!(compared, 40);
        assert!(
            nonempty > 30,
            "only {nonempty}/40 scenarios produced conclusions — test is near-vacuous"
        );
    }

    /// The same equivalence on the exact shape that stalls: one premise with
    /// many incomparable providers, so the full product is large while its
    /// antichain is small.  This is the case where the two implementations do
    /// wildly different amounts of work and must still agree.
    #[test]
    fn local_pred_join_matches_product_on_a_wide_premise_set() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let premises: Vec<Pred> = (0..3)
            .map(|i| cx(sig.concept(&format!("P{i}")), X))
            .collect();
        let guards: Vec<Pred> = (0..12)
            .map(|i| cx(sig.concept(&format!("G{i}")), X))
            .collect();
        let h = Lit::P(cx(sig.concept("H"), X));
        let trigger = cx(sig.concept("T"), fterm(1));
        let mut e = Engine::new(sig, vec![], 0);
        e.contexts.push(Context::new(0, vec![], false, None));
        // 12 pairwise-incomparable providers per premise: the full product has
        // 12^3 = 1728 elements but its antichain is the 12 singleton bodies
        // (picking the same guard in all three premises); every mixed body is
        // strengthened by one of those.  That gap is exactly what the left-deep
        // join skips and the product enumeration pays for.
        let mut arena = Vec::new();
        for premise in &premises {
            for guard in &guards {
                arena.push(ContextClause::new(
                    vec![*guard],
                    vec![Lit::P(*premise)],
                    false,
                    &e.sig,
                ));
            }
        }
        e.cc_arena[0] = arena;
        e.cc_sig[0] = e.cc_arena[0].iter().map(ClauseSig::of).collect();
        for cid in 0..e.cc_arena[0].len() as u32 {
            e.contexts[0].delta.worked_off.push(cid);
            e.contexts[0].delta.index_clause(&e.cc_arena[0], cid);
        }
        let mut body = vec![trigger];
        body.extend(premises.iter().copied());
        body.sort();
        e.pred_interned.push(PredClause {
            body,
            head: vec![h],
            resolve: Vec::new(),
        });
        e.contexts[0]
            .neighbor_pred_body_index
            .entry(trigger)
            .or_default()
            .push(0);
        let side = ContextClause::new(vec![], vec![Lit::P(trigger)], false, &e.sig);

        let canonical = |clauses: Vec<ContextClause>| {
            clauses
                .into_iter()
                .map(|clause| (clause.body, clause.head))
                .collect::<BTreeSet<_>>()
        };
        let joined = canonical(e.pred_local_inner(0, &side, trigger, false));
        let reference = canonical(e.pred_local_full_product_reference(0, &side, trigger, false));
        assert_eq!(joined, reference);
        assert_eq!(
            joined.len(),
            guards.len(),
            "the 1728-element product must collapse to one union per guard"
        );
        for (body, _) in &joined {
            assert_eq!(body.len(), 1, "a mixed-guard body survived the antichain");
        }
    }

    #[test]
    fn pred_payload_normalizes_substitution_collisions() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let o = ind_term(1);
        let edge = comp_term(fterm(1), o);
        let mut e = Engine::new(sig, vec![], 0);
        e.contexts
            .push(Context::new(0, vec![cx(a, X)], false, None));
        e.cc_arena[0].push(ContextClause::new(
            vec![cx(a, X)],
            vec![Lit::P(cx(b, Y)), Lit::P(cx(b, o))],
            false,
            &e.sig,
        ));
        e.contexts[0].delta.pred_pool.push(0);

        let payload = e.pred_payload(0, edge, 0);
        assert_eq!(payload.body, vec![cx(a, edge)]);
        assert_eq!(payload.head, vec![Lit::P(cx(b, o))]);
    }

    /// Eq into a role atom at its non-maximal end when the atom arrives after
    /// the equation (s42 dump d59; Lean `GroundEqKM.KClosed.supR`, `OnS`):
    /// worked-off `→ o3 ≈ o1` and a new `→ r(o3, f(o3))` give
    /// `→ r(o1, f(o3))`.
    #[test]
    fn eq_from_pred_rewrites_the_non_maximal_end_of_a_role_atom() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let r = sig.role("r");
        let o1 = ind_term(1);
        let o3 = ind_term(3);
        let edge = comp_term(fterm(2), o3);
        let mut e = Engine::new(sig, vec![], 0);
        e.contexts.push(Context::new(0, vec![], false, None));
        e.cc_arena[0].push(ContextClause::new(vec![], vec![Lit::eq(o3, o1)], false, &e.sig));
        e.contexts[0].delta.worked_off.push(0);
        e.contexts[0].delta.index_clause(&e.cc_arena[0], 0);
        let atom = Lit::P(rl(r, o3, edge));
        let side = ContextClause::new(vec![], vec![atom], false, &e.sig);
        let out = e.eq_from_pred(0, 1, &side, atom, false);
        assert!(
            out.iter().any(|(c, _)| c.body.is_empty() && c.head == vec![Lit::P(rl(r, o1, edge))]),
            "missing r(o1, f(o3))"
        );
        // A concept atom over the Skolem term is not rewritten by `o3 ≈ o1`.
        let concept = Lit::P(Pred::Concept { iri: 0, t: edge });
        let side2 = ContextClause::new(vec![], vec![concept], false, &e.sig);
        assert!(e.eq_from_pred(0, 2, &side2, concept, false).is_empty());
    }

    /// docs/PER-CONTEXT-ORDERING.md section 15.2: on a composite edge `f(o)`
    /// the image `A(f(o))` of a sender atom `A(x)` is a premise of Pred that
    /// must resolve against a receiver clause with it maximal, while a sender
    /// atom that is already ground (`L(o')`) is a label `C_i` and is copied.
    #[test]
    fn composite_edge_pred_resolves_premises_and_copies_labels() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let l = sig.concept("L");
        let o = ind_term(1);
        let o2 = ind_term(2);
        let edge = comp_term(fterm(1), o);
        let mut e = Engine::new(sig, vec![], 0);
        // context 0: the receiver (no clause yet); context 1: the sender.
        e.contexts.push(Context::new(0, vec![], false, None));
        e.contexts.push(Context::new(1, vec![], false, None));
        e.cc_arena[0].push(ContextClause::new(
            vec![cx(a, X), cx(l, o2)],
            vec![Lit::P(cx(b, Y))],
            false,
            &e.sig,
        ));
        e.contexts[1].delta.pred_pool.push(0);
        let payload = e.pred_payload(1, edge, 0);
        assert_eq!(payload.body, vec![cx(a, edge), cx(l, o2)]);
        assert_eq!(payload.resolve, vec![cx(a, edge)]);
        assert!(!payload.copies_verbatim(cx(a, edge)));
        assert!(payload.copies_verbatim(cx(l, o2)));
        // No provider for `A(f(o))`: no conclusion (the pre-v1.5.5 rule made
        // `A(f(o))` a label of `A(f(o)) ∧ L(o') → B(o)`).
        assert!(e.pred_from_neighbor(0, &payload, false).is_empty());
        // A provider `→ A(f(o)) ∨ B(o2)` with `A(f(o))` maximal resolves it;
        // the label `L(o')` is copied.
        e.cc_arena[0].push(ContextClause::new(
            vec![],
            vec![Lit::P(cx(a, edge))],
            false,
            &e.sig,
        ));
        e.contexts[0].delta.worked_off.push(1);
        e.contexts[0].delta.index_clause(&e.cc_arena[0], 1);
        let out = e.pred_from_neighbor(0, &payload, false);
        assert_eq!(out.len(), 1);
        assert_eq!(out[0].body, vec![cx(l, o2)]);
        assert_eq!(out[0].head, vec![Lit::P(cx(b, o))]);
        // An ordinary edge marks nothing.
        let plain = e.pred_payload(1, fterm(1), 0);
        assert!(plain.resolve.is_empty());
    }

    /// docs/PER-CONTEXT-ORDERING.md section 15.3: forward subsumption through
    /// the unit, least-pair and least-triple postings answers exactly as a
    /// scan over every active clause, under insertions and removals.
    #[test]
    fn forward_subsumption_postings_match_a_full_scan() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let mut state: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = |n: u64| {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (state >> 33) % n
        };
        let lit = |k: u64| Lit::P(cx((k % 7) as Iri, ind_term(1 + (k / 7) as i32)));
        let body_atom = |k: u64| cx(20 + k as Iri, ind_term(1));
        let mut arena: Vec<ContextClause> = Vec::new();
        let mut ctx = Context::new(0, vec![], false, None);
        let mut live: Vec<u32> = Vec::new();
        for round in 0..3000u32 {
            let nh = next(13) as usize; // 0..12, past FWD_PAIR_HEAD_MAX
            let nb = next(3) as usize;
            let mut head: Vec<Lit> = (0..nh).map(|_| lit(next(21))).collect();
            head.sort();
            head.dedup();
            let mut body: Vec<Pred> = (0..nb).map(|_| body_atom(next(3))).collect();
            body.sort();
            body.dedup();
            let c = ContextClause::new(body, head, false, &sig);
            let sigs: Vec<ClauseSig> = arena.iter().map(ClauseSig::of).collect();
            let expected = live.iter().any(|&ci| arena[ci as usize].strengthens(&c));
            assert_eq!(ctx.fwd_subsumed(&arena, &sigs, &c, None), expected, "round {round}");
            if !expected && next(2) == 0 {
                let cid = arena.len() as u32;
                arena.push(c);
                ctx.delta.clause_keys.insert(cid);
                ctx.delta.index_active_clause(&arena, cid);
                live.push(cid);
            } else if !live.is_empty() && next(4) == 0 {
                let k = next(live.len() as u64) as usize;
                let cid = live.swap_remove(k);
                ctx.delta.unindex_active_clause(&arena, cid);
                ctx.delta.clause_keys.remove(&cid);
            }
        }
    }

    #[test]
    fn pred_result_buffer_keeps_a_strengthening_antichain() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let a = Lit::P(cx(1, X));
        let b = cx(2, X);
        let c = Lit::P(cx(3, X));
        let weak = ContextClause::new(vec![b], vec![a, c], false, &sig);
        let strong = ContextClause::new(vec![], vec![a], false, &sig);
        let incomparable = ContextClause::new(vec![], vec![c], false, &sig);
        let mut out = PredResultBuffer::default();

        push_nonredundant_pred_result(&mut out, weak.clone());
        push_nonredundant_pred_result(&mut out, strong.clone());
        let live: Vec<&ContextClause> = out.clauses.iter().flatten().collect();
        assert_eq!(
            live.len(),
            1,
            "the stronger result must remove the weak one"
        );
        assert_eq!(live[0].body, strong.body);
        assert_eq!(live[0].head, strong.head);

        push_nonredundant_pred_result(&mut out, weak);
        assert_eq!(
            out.clauses.iter().flatten().count(),
            1,
            "a buffered strengthening must reject the weak result"
        );
        push_nonredundant_pred_result(&mut out, incomparable);
        assert_eq!(
            out.clauses.iter().flatten().count(),
            2,
            "incomparable conclusions must both survive"
        );
    }

    #[test]
    fn pred_result_buffer_reuses_slots_and_preserves_survivor_order() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let a = Lit::P(cx(1, X));
        let c = Lit::P(cx(3, X));
        let mut out = PredResultBuffer::default();
        out.push_nonredundant(ContextClause::new(vec![cx(2, X)], vec![a], false, &sig));
        out.push_nonredundant(ContextClause::new(vec![], vec![c], false, &sig));
        out.push_nonredundant(ContextClause::new(vec![], vec![a], false, &sig));
        assert_eq!(out.clauses.len(), 2, "the removed slot must be reused");
        let clauses = out.into_vec();
        assert_eq!(clauses.iter().map(|clause| clause.head.clone()).collect::<Vec<_>>(),
            vec![vec![c], vec![a]], "survivors retain accepted arrival order");

        let mut out = PredResultBuffer::default();
        for length in (0..=64).rev() {
            let body = (2..length + 2).map(|iri| cx(iri, X)).collect();
            out.push_nonredundant(ContextClause::new(body, vec![a], false, &sig));
            assert_eq!(out.clauses.len(), 1, "strengthening history must not accumulate");
        }
        let clauses = out.into_vec();
        assert_eq!(clauses.len(), 1);
        assert!(clauses[0].body.is_empty());
    }

    #[test]
    fn nominal_enumeration_reuses_complete_ground_labels() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let q = sig.concept("Q_0");
        let n1 = sig.concept("__nom__o1");
        let n2 = sig.concept("__nom__o2");
        let o1 = ind_term(1);
        let o2 = ind_term(2);
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(q, X))]),
            OntologyClause::new(vec![cx(q, X)], vec![Lit::P(cx(a, X))]),
            OntologyClause::new(vec![cx(q, X)], vec![Lit::P(cx(n1, X)), Lit::P(cx(n2, X))]),
            OntologyClause::new(vec![cx(n1, X)], vec![Lit::P(cx(q, X))]),
            OntologyClause::new(vec![cx(n2, X)], vec![Lit::P(cx(q, X))]),
            OntologyClause::new(vec![cx(n1, X)], vec![Lit::eq(X, o1)]),
            OntologyClause::new(vec![cx(n2, X)], vec![Lit::eq(X, o2)]),
            OntologyClause::new(vec![], vec![Lit::P(cx(n1, o1))]),
            OntologyClause::new(vec![], vec![Lit::P(cx(n2, o2))]),
            OntologyClause::new(vec![], vec![Lit::P(cx(b, o1))]),
            OntologyClause::new(vec![], vec![Lit::P(cx(b, o2))]),
            OntologyClause::new(vec![], vec![Lit::P(cx(c, o1))]),
        ];

        let detected = detect_nominal_enumerations(&sig, &clauses);
        assert_eq!(detected.get(&a), Some(&vec![o1, o2]));

        let mut engine = Engine::new(sig, clauses, 0);
        engine.run_for(&[a]);
        assert!(engine.nominal_shortcuts.contains_key(&a));
        assert!(
            !engine.contexts.iter().any(|ctx| ctx.query == Some(a)),
            "the certified enumeration must not create the expensive query root"
        );
        let row = engine
            .subsumptions()
            .into_iter()
            .find(|(name, _)| name == "A")
            .expect("A classification");
        assert_eq!(row.1, vec!["B".to_string()]);
    }

    #[test]
    fn nominal_enumeration_requires_the_reverse_union_proof() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let q = sig.concept("Q_0");
        let n1 = sig.concept("__nom__o1");
        let n2 = sig.concept("__nom__o2");
        let o1 = ind_term(1);
        let o2 = ind_term(2);
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(q, X))]),
            OntologyClause::new(vec![cx(q, X)], vec![Lit::P(cx(a, X))]),
            OntologyClause::new(vec![cx(q, X)], vec![Lit::P(cx(n1, X)), Lit::P(cx(n2, X))]),
            OntologyClause::new(vec![cx(n1, X)], vec![Lit::P(cx(q, X))]),
            // Deliberately omit n2(x) -> q(x).
            OntologyClause::new(vec![cx(n1, X)], vec![Lit::eq(X, o1)]),
            OntologyClause::new(vec![cx(n2, X)], vec![Lit::eq(X, o2)]),
            OntologyClause::new(vec![], vec![Lit::P(cx(n1, o1))]),
            OntologyClause::new(vec![], vec![Lit::P(cx(n2, o2))]),
        ];
        assert!(!detect_nominal_enumerations(&sig, &clauses).contains_key(&a));
    }

    #[test]
    fn back_subsumption_deactivates_pending_pred_push() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let a = Lit::P(cx(1, X));
        let b = cx(2, X);
        let c = Lit::P(cx(3, X));
        let weak = ContextClause::new(vec![b], vec![a, c], false, &sig);
        let strong = ContextClause::new(vec![], vec![a], false, &sig);
        let arena = vec![weak.clone(), weak, strong.clone()];
        let mut ctx = Context::new(0, vec![], false, None);
        ctx.todo.push_back(0);
        ctx.delta.worked_off.push(1);
        ctx.delta.clause_keys.insert(0);
        ctx.delta.clause_keys.insert(1);
        ctx.delta.pred_pool.push(1);
        ctx.delta.index_clause(&arena, 1);
        ctx.delta.index_active_clause(&arena, 0);
        ctx.delta.index_active_clause(&arena, 1);

        ctx.back_subsume(&arena, &sigs_of(&arena), &strong);
        assert!(!ctx.has_clause(0));
        assert!(!ctx.has_clause(1));
        assert!(ctx.todo.is_empty());
        assert!(ctx.worked_off().is_empty());
        assert!(
            ctx.pred_pool_iter().all(|cid| !ctx.has_clause(cid)),
            "a back-subsumed intermediate must not cross the Pred boundary"
        );
    }
}

#[cfg(test)]
mod rsucc_rolechain_tests {
    //! Invariance tests for the semi-naive (delta) r-Succ reach forwarding.
    //!
    //! The optimization replaced a per-`propagate` FULL rescan of `rsucc_pool`
    //! (rebuilding the ordered-unique reach-predicate list every round) with an
    //! incremental fold into a persistent accumulator gated by an `rsucc_hwm`
    //! high-water mark.  Everything downstream (the successor × reach
    //! cross-product, the `pushed_rsucc` dedup, the `Msg::Succ` construction) is
    //! byte-for-byte unchanged, so if the accumulated reach list equals what the
    //! full rescan produced, the emitted message set/order — hence the whole
    //! saturation fixpoint — is identical.  `rsucc_reach_delta_equals_full_rescan`
    //! certifies exactly that equality (the crux); the witness tests confirm the
    //! four role-chain families still classify correctly and identically with
    //! r-Succ on vs off (answer invariance).
    use super::*;

    fn cx(iri: Iri, t: Term) -> Pred {
        Pred::Concept { iri, t }
    }
    fn rl(iri: Iri, s: Term, t: Term) -> Pred {
        Pred::Role { iri, s, t }
    }

    // ---- Test 1 (crux): delta reach extraction == full rescan, every split. ----
    #[test]
    fn rsucc_reach_delta_equals_full_rescan() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let t1 = sig.concept("__trans__R__A"); // reach
        let t2 = sig.concept("__trans__R__B"); // reach
        let ch = sig.concept("__chain__S__A"); // reach
        let plain = sig.concept("PlainC"); // NOT reach
        assert!(sig.is_reach(t1) && sig.is_reach(ch) && !sig.is_reach(plain));
        let f = fterm(1);
        // Single-literal heads are always maximal, so `max_head_predicates`
        // returns exactly the head predicate — isolating the reach filter.
        let mk = |p: Pred| ContextClause::new(vec![], vec![Lit::P(p)], false, &sig);
        let arena: Vec<ContextClause> = vec![
            mk(cx(t1, X)),    // 0: reach t1
            mk(cx(plain, X)), // 1: ordinary central concept must also cross the edge
            mk(cx(t2, X)),    // 2: reach t2
            mk(cx(t1, X)),    // 3: duplicate t1
            mk(cx(ch, X)),    // 4: reach ch
            mk(cx(t2, X)),    // 5: duplicate t2
            mk(cx(t1, f)),    // 6: filtered (reach concept but non-central term)
        ];
        let pool: Vec<u32> = (0..arena.len() as u32).collect();

        // Full rescan reference — what the pre-optimization code recomputed
        // every propagate.
        let full = {
            let mut acc = Vec::new();
            let mut set = HashSet::default();
            fold_reach_unique(&mut acc, &mut set, rsucc_reach_tail(&arena, &pool, &sig));
            acc
        };
        assert_eq!(
            full,
            vec![cx(t1, X), cx(plain, X), cx(t2, X), cx(ch, X)],
            "full rescan must be the ordered-unique central concept predicates"
        );

        // For EVERY 2-way split point the incremental fold reproduces `full`
        // (append-only pool ⇒ scanning [..k] then [k..] equals scanning all).
        for k in 0..=pool.len() {
            let mut acc = Vec::new();
            let mut set = HashSet::default();
            fold_reach_unique(
                &mut acc,
                &mut set,
                rsucc_reach_tail(&arena, &pool[..k], &sig),
            );
            fold_reach_unique(
                &mut acc,
                &mut set,
                rsucc_reach_tail(&arena, &pool[k..], &sig),
            );
            assert_eq!(acc, full, "delta split at {k} diverged from full rescan");
        }

        // Per-entry arrival (the real propagate cadence: pool grows one worked-off
        // clause at a time across rounds).
        let mut acc = Vec::new();
        let mut set = HashSet::default();
        for i in 0..pool.len() {
            fold_reach_unique(
                &mut acc,
                &mut set,
                rsucc_reach_tail(&arena, &pool[i..i + 1], &sig),
            );
        }
        assert_eq!(
            acc, full,
            "per-entry incremental arrival diverged from full rescan"
        );
    }

    /// Run `clauses` (querying `query`) with r-Succ forced on or off, returning
    /// `query`'s named supers.  `sig.rsucc` is set AFTER `Engine::new` so the
    /// result is independent of the ambient `KM_RSUCC` env var (no test races).
    fn supers_rsucc(
        clauses: Vec<OntologyClause>,
        sig: Sig,
        query_id: Iri,
        rsucc: bool,
    ) -> Vec<String> {
        let name = sig.concept_names[query_id as usize].clone();
        let mut e = Engine::new(sig, clauses, 0);
        Arc::make_mut(&mut e.sig).rsucc = rsucc;
        e.run_for(&[query_id]);
        let mut s = e
            .subsumptions()
            .into_iter()
            .find(|(n, _)| *n == name)
            .map(|(_, v)| v)
            .unwrap_or_default();
        s.sort();
        s
    }

    // ---- Test 2: transitive witness. ∃R.C ⊑ D over transitive R, two R-hops. --
    #[test]
    fn transitive_witness_answer_invariant() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let p = sig.concept("__trans__R__C"); // reach concept
        let r = sig.role("R");
        let (f1, f2) = (fterm(1), fterm(2));
        let clauses = vec![
            // A ⊑ ∃R.B ; B ⊑ ∃R.C
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f1))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b, f1))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(rl(r, X, f2))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(cx(c, f2))]),
            // transitivity recognition of the consumer ∃R.C ⊑ D:
            OntologyClause::new(vec![rl(r, X, Y), cx(c, Y)], vec![Lit::P(cx(p, X))]),
            OntologyClause::new(vec![rl(r, X, Y), cx(p, Y)], vec![Lit::P(cx(p, X))]),
            OntologyClause::new(vec![cx(p, X)], vec![Lit::P(cx(d, X))]),
        ];
        let off = supers_rsucc(clauses.clone(), sig_clone(&sig), a, false);
        let on = supers_rsucc(clauses, sig, a, true);
        assert!(
            off.contains(&"D".to_string()),
            "transitive A ⊑ D (off): {off:?}"
        );
        assert_eq!(on, off, "r-Succ changed the transitive answer");
    }

    // ---- Test 3: chain witness. R∘S ⊑ T, consumer ∃T.C ⊑ D. ----
    #[test]
    fn chain_witness_answer_invariant() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let q = sig.concept("__chain__S__C"); // reach concept
        let r = sig.role("R");
        let s = sig.role("S");
        let (f1, f2) = (fterm(1), fterm(2));
        let clauses = vec![
            // A ⊑ ∃R.B ; B ⊑ ∃S.C
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f1))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b, f1))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(rl(s, X, f2))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(cx(c, f2))]),
            // chain recognition of R∘S⊑T with consumer ∃T.C ⊑ D:
            //   S(x,y) ∧ C(y) → __chain__S__C(x) ; R(x,y) ∧ __chain__S__C(y) → D(x)
            OntologyClause::new(vec![rl(s, X, Y), cx(c, Y)], vec![Lit::P(cx(q, X))]),
            OntologyClause::new(vec![rl(r, X, Y), cx(q, Y)], vec![Lit::P(cx(d, X))]),
        ];
        let off = supers_rsucc(clauses.clone(), sig_clone(&sig), a, false);
        let on = supers_rsucc(clauses, sig, a, true);
        assert!(off.contains(&"D".to_string()), "chain A ⊑ D (off): {off:?}");
        assert_eq!(on, off, "r-Succ changed the chain answer");
    }

    // ---- Test 4: inverse witness. Transitive R with an inverse pair (R, Ri);
    //      the delta scan runs over an ontology carrying inverse back-edges. ----
    #[test]
    fn inverse_witness_answer_invariant() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let p = sig.concept("__trans__R__C"); // reach concept
        let r = sig.role("R");
        let ri = sig.role("Ri");
        let (f1, f2) = (fterm(1), fterm(2));
        let clauses = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f1))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b, f1))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(rl(r, X, f2))]),
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(cx(c, f2))]),
            // inverse bridges R⁻ = Ri
            OntologyClause::new(vec![rl(r, X, Y)], vec![Lit::P(rl(ri, Y, X))]),
            OntologyClause::new(vec![rl(ri, X, Y)], vec![Lit::P(rl(r, Y, X))]),
            // transitivity recognition of ∃R.C ⊑ D
            OntologyClause::new(vec![rl(r, X, Y), cx(c, Y)], vec![Lit::P(cx(p, X))]),
            OntologyClause::new(vec![rl(r, X, Y), cx(p, Y)], vec![Lit::P(cx(p, X))]),
            OntologyClause::new(vec![cx(p, X)], vec![Lit::P(cx(d, X))]),
        ];
        let off = supers_rsucc(clauses.clone(), sig_clone(&sig), a, false);
        let on = supers_rsucc(clauses, sig, a, true);
        assert!(
            off.contains(&"D".to_string()),
            "inverse+transitive A ⊑ D (off): {off:?}"
        );
        assert_eq!(on, off, "r-Succ changed the inverse+transitive answer");
    }

    // ---- Test 5: domain/range witness. domain(R)=D ⇒ A ⊑ D; range(S)=⊥ under an
    //      existential ⇒ the subject is unsatisfiable. ----
    #[test]
    fn domain_range_witness_answer_invariant() {
        let _test_env = crate::test_env::read();
        // domain: A ⊑ ∃R.B, domain(R)=D  ⟹  A ⊑ D
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let d = sig.concept("D");
        let r = sig.role("R");
        let f1 = fterm(1);
        let dom = vec![
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f1))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b, f1))]),
            OntologyClause::new(vec![rl(r, X, Y)], vec![Lit::P(cx(d, X))]), // domain(R)=D
        ];
        let off = supers_rsucc(dom.clone(), sig_clone(&sig), a, false);
        let on = supers_rsucc(dom, sig, a, true);
        assert!(
            off.contains(&"D".to_string()),
            "domain A ⊑ D (off): {off:?}"
        );
        assert_eq!(on, off, "r-Succ changed the domain answer");

        // range: A2 ⊑ ∃S.⊤, range(S)=E, E ⊑ ⊥  ⟹  A2 unsatisfiable (⊑ owl:Nothing)
        let mut sig2 = Sig::default();
        let a2 = sig2.concept("A2");
        let e = sig2.concept("E");
        let s = sig2.role("S");
        let g = fterm(1);
        let rng = vec![
            OntologyClause::new(vec![cx(a2, X)], vec![Lit::P(rl(s, X, g))]),
            OntologyClause::new(vec![rl(s, X, Y)], vec![Lit::P(cx(e, Y))]), // range(S)=E
            OntologyClause::new(vec![cx(e, X)], vec![]),                    // E ⊑ ⊥
        ];
        let name = sig2.concept_names[a2 as usize].clone();
        // A2 is unsatisfiable (its S-successor is E ⊑ ⊥); `subsumptions` surfaces
        // the ⊥ subject. We only need the answer to be identical with r-Succ on/off.
        let mut e_off = Engine::new(sig2.clone(), rng.clone(), 0);
        Arc::make_mut(&mut e_off.sig).rsucc = false;
        e_off.run_for(&[a2]);
        let mut e_on = Engine::new(sig2, rng, 0);
        Arc::make_mut(&mut e_on.sig).rsucc = true;
        e_on.run_for(&[a2]);
        let supers_off = e_off
            .subsumptions()
            .into_iter()
            .find(|(n, _)| *n == name)
            .map(|(_, v)| v)
            .unwrap_or_default();
        let supers_on = e_on
            .subsumptions()
            .into_iter()
            .find(|(n, _)| *n == name)
            .map(|(_, v)| v)
            .unwrap_or_default();
        assert_eq!(
            supers_on, supers_off,
            "r-Succ changed the range/unsat answer"
        );
    }

    fn sig_clone(sig: &Sig) -> Sig {
        sig.clone()
    }

    // ---- Test 6 (crux of the follow-up optimization): the semi-naive
    //      successor × reach cross-product (`rsucc_cross_step`, per-edge hwm)
    //      reproduces the former full per-round `successors × reach` rescan
    //      exactly — same fired triples, same order, same final `pushed` set —
    //      across a schedule that grows the reach list AND grows / re-targets /
    //      drops-and-restores successor edges (the cases a naive global reach
    //      high-water mark would get wrong).  Everything downstream of the fired
    //      list (the `Msg::Succ` build) is unchanged, so equal fired sequences
    //      ⇒ identical emitted messages ⇒ identical fixpoint. ----
    #[test]
    fn rsucc_cross_delta_equals_full_rescan() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let r0 = cx(sig.concept("__trans__R__A"), X);
        let r1 = cx(sig.concept("__trans__R__B"), X);
        let r2 = cx(sig.concept("__chain__S__A"), X);
        // Successor edges (function term, target ctx id).
        let (fa, fb, fc) = (fterm(1), fterm(2), fterm(3));
        let (ta, tb, tb2, tc) = (10usize, 20, 21, 30);

        // A schedule of propagate rounds: (current successor edges, reach list).
        // reach is append-only; successor edges grow, re-target (fb: tb -> tb2),
        // drop (fa absent in round 3) and restore (fa back in round 5).
        let rounds: Vec<(Vec<(Term, usize)>, Vec<Pred>)> = vec![
            (vec![(fa, ta)], vec![r0]),                    // 1: one edge, one reach
            (vec![(fa, ta), (fb, tb)], vec![r0, r1]),      // 2: +edge, +reach
            (vec![(fb, tb)], vec![r0, r1, r2]),            // 3: fa absent, +reach
            (vec![(fb, tb2), (fc, tc)], vec![r0, r1, r2]), // 4: fb re-targeted, +edge
            (vec![(fa, ta), (fb, tb2)], vec![r0, r1, r2]), // 5: fa restored (must get r1,r2)
            (vec![(fa, ta), (fb, tb2)], vec![r0, r1, r2]), // 6: steady state (no new work)
        ];

        // Reference: the pre-optimization inline loop — every round rescans the
        // FULL current `successors × reach`, gated by a persistent `pushed`.
        fn full_round(
            successors: &[(Term, usize)],
            reach: &[Pred],
            pushed: &mut HashSet<(Term, usize, Pred)>,
        ) -> Vec<(Term, usize, Pred)> {
            let mut fired = Vec::new();
            for &(f, target) in successors {
                for &p in reach {
                    if pushed.insert((f, target, p)) {
                        fired.push((f, target, p));
                    }
                }
            }
            fired
        }

        let mut full_pushed: HashSet<(Term, usize, Pred)> = HashSet::default();
        let mut full_fired: Vec<(Term, usize, Pred)> = Vec::new();
        let mut delta_pushed: HashSet<(Term, usize, Pred)> = HashSet::default();
        let mut delta_hwm: HashMap<(Term, usize), usize> = HashMap::default();
        let mut delta_fired: Vec<(Term, usize, Pred)> = Vec::new();
        for (succ, reach) in &rounds {
            full_fired.extend(full_round(succ, reach, &mut full_pushed));
            delta_fired.extend(rsucc_cross_step(
                &Sig::default(),
                succ,
                reach,
                &mut delta_hwm,
                &mut delta_pushed,
                &[],
            ));
        }

        // Per-round and cumulative equality of the fired sequence (order + set).
        assert_eq!(
            delta_fired, full_fired,
            "semi-naive cross-product fired a different (triple, order) sequence than the full rescan"
        );
        // The dedup set the two paths accumulate must also coincide.
        assert_eq!(
            delta_pushed, full_pushed,
            "semi-naive cross-product built a different pushed_rsucc set than the full rescan"
        );
        // Restored edge fa must have received the reach preds (r1, r2) that were
        // appended while it was absent — the exact case a global reach hwm drops.
        assert!(
            full_fired.contains(&(fa, ta, r1)) && full_fired.contains(&(fa, ta, r2)),
            "restored edge should receive reach preds appended while it was absent"
        );
    }

    // A per-round schedule for the driver-gate tests: `inserts` are the
    // successor edges `propagate` records this round (mirroring the engine's
    // per-round `successors.insert` calls, including re-targets), and
    // `new_reach` are the reach preds appended to the accumulator this round.
    // A round with both empty is a pure churn round (the context was re-dirtied
    // by unrelated predecessor / Pred work) — exactly what the gate must skip.
    type GateRound = (Vec<(Term, usize)>, Vec<Pred>);

    /// Replay `schedule` with the DRIVER GATE (run the cross-step only when reach
    /// grew or an edge changed) and, independently, UNCONDITIONALLY (run every
    /// round). Returns `(gated_fired, gated_pushed, uncond_fired, uncond_pushed,
    /// gated_runs, total_rounds)`. `successors` is modelled insert-only + retarget
    /// (never pruned), exactly as the engine maintains it, so this certifies the
    /// gate on the real state evolution.
    fn replay_driver_gate(
        schedule: &[GateRound],
    ) -> (
        Vec<(Term, usize, Pred)>,
        HashSet<(Term, usize, Pred)>,
        Vec<(Term, usize, Pred)>,
        HashSet<(Term, usize, Pred)>,
        usize,
        usize,
    ) {
        // Shared successor-map evolution (both paths see identical edges).
        let mut succ_map: HashMap<Term, usize> = HashMap::default();
        // Gated path state.
        let mut g_reach: Vec<Pred> = Vec::new();
        let mut g_seen: HashSet<Pred> = HashSet::default();
        let mut g_hwm: HashMap<(Term, usize), usize> = HashMap::default();
        let mut g_pushed: HashSet<(Term, usize, Pred)> = HashSet::default();
        let mut g_fired: Vec<(Term, usize, Pred)> = Vec::new();
        let mut edges_grew = false;
        let mut offered: usize = 0;
        let mut gated_runs = 0usize;
        // Unconditional (reference) path state.
        let mut u_reach: Vec<Pred> = Vec::new();
        let mut u_seen: HashSet<Pred> = HashSet::default();
        let mut u_hwm: HashMap<(Term, usize), usize> = HashMap::default();
        let mut u_pushed: HashSet<(Term, usize, Pred)> = HashSet::default();
        let mut u_fired: Vec<(Term, usize, Pred)> = Vec::new();

        for (inserts, new_reach) in schedule {
            // Apply this round's successor inserts (identically to both paths);
            // an insert whose mapping changes flags the gate (engine: the
            // `insert(f,target) != Some(target)` check at the two Succ sites).
            for &(f, t) in inserts {
                if succ_map.insert(f, t) != Some(t) {
                    edges_grew = true;
                }
            }
            // Grow the append-only reach accumulator (fold-unique, first wins) —
            // identical growth for both paths.
            fold_reach_unique(&mut g_reach, &mut g_seen, new_reach.clone());
            fold_reach_unique(&mut u_reach, &mut u_seen, new_reach.clone());
            let successors: Vec<(Term, usize)> = succ_map.iter().map(|(&f, &t)| (f, t)).collect();

            // Reference: cross-step every round.
            u_fired.extend(rsucc_cross_step(
                &Sig::default(),
                &successors,
                &u_reach,
                &mut u_hwm,
                &mut u_pushed,
                &[],
            ));

            // Gated: cross-step only on a genuine delta.
            let reach_len = g_reach.len();
            if edges_grew || reach_len > offered {
                g_fired.extend(rsucc_cross_step(
                    &Sig::default(),
                    &successors,
                    &g_reach,
                    &mut g_hwm,
                    &mut g_pushed,
                    &[],
                ));
                offered = reach_len;
                edges_grew = false;
                gated_runs += 1;
            }
        }
        (
            g_fired,
            g_pushed,
            u_fired,
            u_pushed,
            gated_runs,
            schedule.len(),
        )
    }

    // ---- Test 7 (crux of THIS optimization): the driver GATE (run the
    //      `successors × reach` cross-step only on a genuine reach/edge delta)
    //      produces the identical cumulative fired sequence and `pushed_rsucc`
    //      set as running the cross-step unconditionally every round — while
    //      actually skipping the pure-churn rounds.  Since `successors` is
    //      insert-only, the gate can only over-approximate growth, so on a
    //      skipped round the unconditional path also fires nothing; equal fired
    //      sequences ⇒ identical `Msg::Succ` emission ⇒ identical fixpoint. ----
    #[test]
    fn rsucc_driver_gate_equals_unconditional() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let r0 = cx(sig.concept("__trans__R__A"), X);
        let r1 = cx(sig.concept("__trans__R__B"), X);
        let r2 = cx(sig.concept("__chain__S__A"), X);
        let (fa, fb, fc) = (fterm(1), fterm(2), fterm(3));
        let (ta, tb, tb2, tc) = (10usize, 20, 21, 30);

        // Interleaves every delta shape with pure-churn rounds the gate must skip:
        let schedule: Vec<GateRound> = vec![
            (vec![(fa, ta)], vec![r0]), // edge + reach  -> run
            (vec![], vec![]),           // churn         -> SKIP
            (vec![], vec![r1]),         // reach only    -> run
            (vec![], vec![]),           // churn         -> SKIP
            (vec![(fb, tb)], vec![]),   // edge only     -> run
            (vec![], vec![]),           // churn         -> SKIP
            (vec![(fb, tb2)], vec![]),  // re-target fb  -> run (new (fb,tb2) pair)
            (vec![(fc, tc)], vec![r2]), // edge + reach  -> run
            (vec![(fa, ta)], vec![]),   // re-insert unchanged edge -> no delta -> SKIP
            (vec![], vec![]),           // churn         -> SKIP
        ];

        let (g_fired, g_pushed, u_fired, u_pushed, gated_runs, rounds) =
            replay_driver_gate(&schedule);

        assert_eq!(
            g_fired, u_fired,
            "driver gate fired a different (triple, order) sequence than the unconditional driver"
        );
        assert_eq!(
            g_pushed, u_pushed,
            "driver gate built a different pushed_rsucc set than the unconditional driver"
        );
        // The gate must genuinely skip: 5 delta rounds run, 5 churn/no-op skip.
        assert_eq!(
            gated_runs, 5,
            "gate should run only the 5 genuine-delta rounds"
        );
        assert_eq!(rounds, 10);
        // A re-inserted unchanged edge (round 9) is NOT a delta and must be skipped.
        // (Covered by gated_runs == 5, but noted here for intent.)
    }

    // ---- Test 8 (microbenchmark, #[ignore]): quantify the sweep the gate
    //      avoids.  With many successor edges and mostly-churn propagate rounds
    //      (the steady state on transitive / role-chain contexts), the
    //      unconditional driver rebuilds the `successors` Vec and sweeps every
    //      edge's hwm each round; the gate collapses that to O(1) per churn
    //      round.  Prints the invocation counts and wall times.  Run with:
    //        cargo test --release -- --ignored --nocapture rsucc_driver_gate_micro
    #[test]
    #[ignore]
    fn rsucc_driver_gate_microbench() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let reach_preds: Vec<Pred> = (0..8)
            .map(|i| cx(sig.concept(&format!("__trans__R__C{i}")), X))
            .collect();
        let n_edges = 4_000usize; // successor edges on the context
        let churn_per_reach = 200usize; // churn rounds between reach-growth events
                                        // Build a schedule: seed all edges in round 0, then alternate a single
                                        // reach-growth round with a long run of pure-churn rounds.
        let mut schedule: Vec<GateRound> = Vec::new();
        let all_edges: Vec<(Term, usize)> =
            (0..n_edges).map(|i| (fterm(i as i32 + 1), i)).collect();
        schedule.push((all_edges, vec![reach_preds[0]]));
        for rp in reach_preds.iter().skip(1) {
            for _ in 0..churn_per_reach {
                schedule.push((vec![], vec![])); // pure churn: gate skips
            }
            schedule.push((vec![], vec![*rp])); // reach grows: gate runs
        }

        let t0 = std::time::Instant::now();
        let (g_fired, g_pushed, u_fired, u_pushed, gated_runs, rounds) =
            replay_driver_gate(&schedule);
        let dt = t0.elapsed();

        assert_eq!(
            g_fired, u_fired,
            "microbench: gate diverged from unconditional"
        );
        assert_eq!(g_pushed, u_pushed, "microbench: gate pushed set diverged");
        // Both paths ran inside `replay_driver_gate`; report the sweep counts.
        // Unconditional cross-step runs = every round; gated runs = delta rounds.
        let uncond_sweeps = rounds;
        let saved = uncond_sweeps - gated_runs;
        eprintln!(
            "rsucc_driver_gate_microbench: edges={n_edges} rounds={rounds} \
             uncond_cross_step_runs={uncond_sweeps} gated_cross_step_runs={gated_runs} \
             skipped={saved} ({:.1}% of rounds) \
             uncond_edge_sweeps={} gated_edge_sweeps={} \
             replay(both paths)={:?}",
            100.0 * saved as f64 / uncond_sweeps as f64,
            uncond_sweeps * n_edges,
            gated_runs * n_edges,
            dt,
        );
        assert!(saved > 0, "gate should skip the churn rounds");
    }
}

#[cfg(test)]
mod base_delta_tests {
    //! Exactness certification for the base-plus-delta context clause store.
    //!
    //! Thousands of successor / query-root contexts are seeded with the *same*
    //! context-independent closure.  The store therefore reads a shared,
    //! immutable base [`ClauseLayer`] followed by a per-context delta layer,
    //! with context-local back-subsumption recorded as a removal mask over the
    //! base instead of an edit to it.
    //!
    //! The optimization is a pure representation change, so the property that
    //! has to hold is *observational equality with the flat representation*:
    //! for every operation sequence, the two must agree on
    //!
    //!   * the worked-off id sequence (order included — it is the work-off
    //!     order the saturation loop and every diagnostic depend on),
    //!   * the active key set and its size,
    //!   * every posting of every index, *as a sequence* — Hyper, Pred, Eq,
    //!     Join and the redundancy scans all enumerate postings in order, and
    //!     the resolvent order they produce is the order clauses reach `todo`,
    //!   * the append-only Pred/Succ pools and hence every pool index that
    //!     crosses a context boundary in a `Msg::Pred`,
    //!   * `fwd_subsumed` and the removal set of `back_subsume`.
    //!
    //! `base_layer_matches_flat_representation` drives both representations
    //! through the same insertion / context-local removal / pending-deactivation
    //! script and compares all of the above after every step;
    //! `shared_base_classification_matches_flat` closes the loop end to end by
    //! classifying the same ontology with the base layer on and off.
    use super::*;

    fn cx(iri: Iri, t: Term) -> Pred {
        Pred::Concept { iri, t }
    }

    fn rl(iri: Iri, s: Term, t: Term) -> Pred {
        Pred::Role { iri, s, t }
    }

    fn sigs_of(arena: &[ContextClause]) -> Vec<ClauseSig> {
        arena.iter().map(ClauseSig::of).collect()
    }

    /// Deterministic clause population that touches every index the layer
    /// maintains: concept and role heads, roles with a ground endpoint (the
    /// `ground_role_*` postings), function terms (`max_head_term`), ground body
    /// atoms (`ground_body_index`), `x ≈ o` bridge heads (`bridge_index`) and
    /// merge literals (`merge_clauses`), plus empty heads and empty bodies so
    /// `active_empty_head` and the Pred/Succ pool predicates both fire.
    fn population(sig: &Sig, n: usize, seed: u64) -> Vec<ContextClause> {
        let o1 = ind_term(1);
        let o2 = ind_term(2);
        let f1 = fterm(1);
        let concepts = [
            cx(1, X),
            cx(2, X),
            cx(3, X),
            cx(1, o1),
            cx(2, o2),
            cx(4, f1),
        ];
        let roles = [rl(5, X, o1), rl(5, o1, X), rl(6, X, Y), rl(6, o2, o1)];
        let eqs = [Lit::eq(o1, X), Lit::eq(o2, X), Lit::eq(o1, o2)];
        let mut state = seed | 1;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let (bm, hm, em) = (next(), next(), next());
            let mut body: Vec<Pred> = concepts
                .iter()
                .enumerate()
                .filter(|(i, _)| (bm >> (i * 3)) % 4 == 0)
                .map(|(_, &p)| p)
                .collect();
            body.extend(
                roles
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| (bm >> (24 + i * 3)) % 5 == 0)
                    .map(|(_, &p)| p),
            );
            let mut head: Vec<Lit> = concepts
                .iter()
                .enumerate()
                .filter(|(i, _)| (hm >> (i * 3)) % 3 == 0)
                .map(|(_, &p)| Lit::P(p))
                .collect();
            head.extend(
                roles
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| (hm >> (24 + i * 3)) % 4 == 0)
                    .map(|(_, &p)| Lit::P(p)),
            );
            head.extend(
                eqs.iter()
                    .enumerate()
                    .filter(|(i, _)| (em >> (i * 5)) % 4 == 0)
                    .map(|(_, &l)| l),
            );
            out.push(ContextClause::new(body, head, false, sig));
        }
        out
    }

    /// Collect one index as `key -> live posting sequence`, over the union of
    /// the base and delta key sets.  Empty postings are dropped so that "key
    /// present in the base but fully masked" compares equal to "key absent",
    /// which is the state the flat representation reaches (`posting_remove`
    /// prunes a key whose posting empties).
    macro_rules! index_snapshot {
        ($ctx:expr, $field:ident, $acc:ident) => {{
            let mut keys: HashSet<_> = $ctx.delta.$field.keys().copied().collect();
            if let Some(b) = $ctx.base.as_deref() {
                keys.extend(b.$field.keys().copied());
            }
            let mut out: HashMap<_, Vec<u32>> = HashMap::default();
            for k in keys {
                let posting: Vec<u32> = $ctx.$acc(k).iter().collect();
                if !posting.is_empty() {
                    out.insert(k, posting);
                }
            }
            out
        }};
    }

    /// Everything a context exposes about its clause store, as owned values, so
    /// the two representations can be compared with `==`.
    ///
    /// `join_indexes_empty` is deliberately absent: it is a fast-path guard
    /// documented to over-approximate non-emptiness (a base whose Join postings
    /// are all masked still reports non-empty), which can only run the Join
    /// loops on a candidate set that is in fact empty.  The one direction that
    /// matters — "reports empty ⇒ really empty" — is asserted separately.
    #[derive(PartialEq)]
    struct StoreSnapshot {
        worked_off: Vec<u32>,
        worked_off_len: usize,
        clause_keys: BTreeSet<u32>,
        clause_keys_len: usize,
        todo: Vec<u32>,
        head_concept: HashMap<Iri, Vec<u32>>,
        head_role: HashMap<Iri, Vec<u32>>,
        ground_role_source: HashMap<(Iri, Term), Vec<u32>>,
        ground_role_target: HashMap<(Iri, Term), Vec<u32>>,
        max_head_pred: HashMap<Pred, Vec<u32>>,
        max_head_term: HashMap<Term, Vec<u32>>,
        active_head_lit: HashMap<Lit, Vec<u32>>,
        active_min_head_lit: HashMap<Lit, Vec<u32>>,
        ground_body: HashMap<Pred, Vec<u32>>,
        bridge: HashMap<Term, Vec<u32>>,
        active_empty_head: Vec<u32>,
        merge_clauses: Vec<u32>,
        pred_pool: Vec<u32>,
        succ_pool: Vec<u32>,
        ground_body_keys: HashSet<Pred>,
        bridge_keys: HashSet<Term>,
    }

    fn snapshot(ctx: &Context) -> StoreSnapshot {
        StoreSnapshot {
            worked_off: ctx.worked_off().iter().collect(),
            worked_off_len: ctx.worked_off_len(),
            clause_keys: ctx.clause_keys_iter().collect(),
            clause_keys_len: ctx.clause_keys_len(),
            todo: ctx.todo.iter().copied().collect(),
            head_concept: index_snapshot!(ctx, head_concept_index, head_concept),
            head_role: index_snapshot!(ctx, head_role_index, head_role),
            ground_role_source: index_snapshot!(ctx, ground_role_source_index, ground_role_source),
            ground_role_target: index_snapshot!(ctx, ground_role_target_index, ground_role_target),
            max_head_pred: index_snapshot!(ctx, max_head_pred_index, max_head_pred),
            max_head_term: index_snapshot!(ctx, max_head_term_index, max_head_term),
            active_head_lit: {
                let mut keys: HashSet<_> = ctx
                    .delta
                    .active_head_lit_index
                    .keys()
                    .chain(ctx.delta.active_min_head_lit_index.keys())
                    .copied()
                    .collect();
                if let Some(b) = ctx.base.as_deref() {
                    keys.extend(b.active_head_lit_index.keys().copied());
                    keys.extend(b.active_min_head_lit_index.keys().copied());
                }
                keys.into_iter()
                    .filter_map(|key| {
                        let posting: Vec<u32> = ctx.active_head_lit(key).iter().collect();
                        (!posting.is_empty()).then_some((key, posting))
                    })
                    .collect()
            },
            active_min_head_lit: index_snapshot!(
                ctx,
                active_min_head_lit_index,
                active_min_head_lit
            ),
            ground_body: index_snapshot!(ctx, ground_body_index, ground_body),
            bridge: index_snapshot!(ctx, bridge_index, bridge),
            active_empty_head: ctx.active_empty_head().iter().collect(),
            merge_clauses: ctx.merge_clauses().iter().collect(),
            pred_pool: ctx.pred_pool_iter().collect(),
            succ_pool: ctx.succ_pool_from(0).collect(),
            ground_body_keys: ctx.ground_body_keys().into_iter().collect(),
            bridge_keys: ctx.bridge_keys().into_iter().collect(),
        }
    }

    #[test]
    fn shared_seed_preserves_nominal_pred_equalities() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let nominal = ind_term(1);
        let arena = vec![ContextClause::new(
            Vec::new(),
            vec![Lit::eq(nominal, X)],
            true,
            &sig,
        )];
        assert!(pred_pool_eligible(&arena[0]));

        let mut seeded = ClauseLayer::default();
        assert!(seeded.seed(&arena, 0));
        assert_eq!(
            seeded.pred_pool,
            vec![0],
            "shared-base seeding dropped a nominal Pred equality"
        );
    }

    /// `Engine::seed_worked_off` at the layer level: the combined view gates the
    /// duplicate check, the delta layer receives the clause.
    fn work_off(ctx: &mut Context, arena: &[ContextClause], cid: u32) {
        if ctx.has_clause(cid) {
            return;
        }
        ctx.delta.seed(arena, cid);
    }

    /// `Engine::add_clause_inner`'s enqueue tail: index the clause as active and
    /// stage it in `todo` without working it off.
    fn enqueue(ctx: &mut Context, arena: &[ContextClause], cid: u32) {
        if ctx.has_clause(cid) {
            return;
        }
        ctx.delta.clause_keys.insert(cid);
        ctx.delta.index_active_clause(arena, cid);
        ctx.todo.push_back(cid);
    }

    /// `join_indexes_empty` may only ever err towards "not empty".
    fn join_guard_is_safe(ctx: &Context) -> bool {
        !ctx.join_indexes_empty()
            || (ctx.ground_body_keys().is_empty() && ctx.bridge_keys().is_empty())
    }

    /// The crux: a base-plus-delta context and a fully materialised one, driven
    /// through the same script of insertions, context-local removals and
    /// pending deactivations, must agree on every observable after every step.
    #[test]
    fn base_layer_matches_flat_representation() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let arena = population(&sig, 220, 0x2545_f491_4f6c_dd1d);
        let sigs = sigs_of(&arena);
        let split = 70u32; // the first `split` clauses stand in for the closure

        // The shared base, built exactly the way `Engine::ensure_shared_base`
        // builds it: replay `ClauseLayer::seed` over the closure ids in closure
        // order.
        let mut base = ClauseLayer::default();
        for cid in 0..split {
            base.seed(&arena, cid);
        }
        let base = Arc::new(base);

        // Flat: the same closure materialised into the context's own layer —
        // the pre-base-layer representation, id for id.
        let mut flat = Context::new(0, vec![], false, None);
        for cid in 0..split {
            flat.delta.seed(&arena, cid);
        }

        let mut layered = Context::new(0, vec![], false, None);
        layered.base = Some(Arc::clone(&base));

        assert!(
            snapshot(&flat) == snapshot(&layered),
            "attaching the shared base diverged from materialising the closure"
        );

        // The last three arena ids are reserved for the deterministic tail below.
        let scripted = arena.len() as u32 - 3;
        for cid in split..scripted {
            let clause = &arena[cid as usize];

            // 1. forward subsumption reads `active_empty_head` and the
            //    per-literal active postings across both layers.
            let f_flat = flat.fwd_subsumed(&arena, &sigs, clause, None);
            let f_layered = layered.fwd_subsumed(&arena, &sigs, clause, None);
            assert_eq!(f_flat, f_layered, "fwd_subsumed diverged at clause {cid}");
            if f_flat {
                continue;
            }

            // 2. context-local removal: base hits become mask entries, delta
            //    hits are unindexed in place.
            flat.back_subsume(&arena, &sigs, clause);
            layered.back_subsume(&arena, &sigs, clause);
            assert!(
                snapshot(&flat) == snapshot(&layered),
                "back_subsume diverged at clause {cid}"
            );

            // 3. insertion: two thirds are worked off, one third stays pending
            //    so `todo`, the active-only postings and `deactivate_pending`
            //    are exercised too.
            if cid % 3 == 0 {
                enqueue(&mut flat, &arena, cid);
                enqueue(&mut layered, &arena, cid);
            } else {
                work_off(&mut flat, &arena, cid);
                work_off(&mut layered, &arena, cid);
            }
            assert!(
                snapshot(&flat) == snapshot(&layered),
                "insertion diverged at clause {cid}"
            );

            // 4. work-off-time re-check of the oldest pending clause, which is
            //    where a staged clause is dropped from the active index alone.
            if cid % 7 == 0 {
                if let (Some(pf), Some(pl)) = (flat.todo.pop_front(), layered.todo.pop_front()) {
                    assert_eq!(pf, pl, "todo order diverged at clause {cid}");
                    let pending = &arena[pf as usize];
                    let s_flat = flat.fwd_subsumed(&arena, &sigs, pending, Some(pf));
                    let s_layered = layered.fwd_subsumed(&arena, &sigs, pending, Some(pf));
                    assert_eq!(s_flat, s_layered, "work-off re-check diverged at {pf}");
                    if s_flat {
                        flat.deactivate_pending(&arena, pf);
                        layered.deactivate_pending(&arena, pf);
                    } else {
                        work_off(&mut flat, &arena, pf);
                        work_off(&mut layered, &arena, pf);
                    }
                    assert!(
                        snapshot(&flat) == snapshot(&layered),
                        "pending disposal diverged at clause {pf}"
                    );
                }
            }
            assert!(
                join_guard_is_safe(&layered),
                "join guard claimed empty at {cid}"
            );
        }

        // ---- deterministic tail -------------------------------------------
        //
        // The random script above is a good stress test but cannot *guarantee*
        // that every path was taken, and an always-equal comparison over paths
        // that never ran proves nothing.  Each remaining path is therefore
        // forced exactly once, on arena ids the loop never touched.

        // (a) a worked-off insertion and a pending insertion, on ids neither
        //     store has seen (`has_clause` is keyed by arena id, so both are
        //     guaranteed new).
        work_off(&mut flat, &arena, scripted);
        work_off(&mut layered, &arena, scripted);
        assert!(
            snapshot(&flat) == snapshot(&layered),
            "forced work-off diverged"
        );
        enqueue(&mut flat, &arena, scripted + 1);
        enqueue(&mut layered, &arena, scripted + 1);
        assert!(
            snapshot(&flat) == snapshot(&layered),
            "forced enqueue diverged"
        );

        // (b) that pending clause dropped from the active index alone.
        let pf = flat.todo.pop_back().expect("just enqueued");
        let pl = layered.todo.pop_back().expect("just enqueued");
        assert_eq!(pf, pl, "todo order diverged");
        flat.deactivate_pending(&arena, pf);
        layered.deactivate_pending(&arena, pf);
        assert!(
            snapshot(&flat) == snapshot(&layered),
            "deactivate_pending diverged"
        );

        // (c) forward subsumption must fire: a live base clause with one extra
        //     body atom and one extra head literal is strictly weaker, so the
        //     base clause strengthens it.
        let live_base = layered
            .base
            .as_deref()
            .expect("layered has a base")
            .worked_off
            .iter()
            .copied()
            .find(|&cid| layered.base_live(cid))
            .expect("the base must still contribute a clause");
        let weaker = {
            let c = &arena[live_base as usize];
            let mut body = c.body.clone();
            body.push(cx(3, X));
            let mut head = c.head.clone();
            head.push(Lit::P(cx(2, ind_term(2))));
            ContextClause::new(body, head, false, &sig)
        };
        assert!(
            flat.fwd_subsumed(&arena, &sigs, &weaker, None),
            "the flat store must forward-subsume a weakening of a live clause"
        );
        assert!(
            layered.fwd_subsumed(&arena, &sigs, &weaker, None),
            "the layered store must forward-subsume it identically"
        );

        // (d) a base-layer clause back-subsumed away.  The empty-bodied unit
        //     clause over one of its head literals strengthens it and is not
        //     equal to it (its head is strictly longer), so the removal is
        //     forced regardless of what the random script did.
        let victim = layered
            .base
            .as_deref()
            .expect("layered has a base")
            .worked_off
            .iter()
            .copied()
            .find(|&cid| layered.base_live(cid) && arena[cid as usize].head.len() >= 2)
            .expect("the base must contribute a multi-literal-head clause");
        let strengthener =
            ContextClause::new(vec![], vec![arena[victim as usize].head[0]], false, &sig);
        flat.back_subsume(&arena, &sigs, &strengthener);
        layered.back_subsume(&arena, &sigs, &strengthener);
        assert!(
            layered.base_removed.contains(&victim),
            "the forced strengthener must mask the base clause out"
        );
        assert!(
            snapshot(&flat) == snapshot(&layered),
            "forced base-layer removal diverged"
        );
        assert!(
            layered.base_removed.len() < base.worked_off.len(),
            "the whole base was masked away — the shared read path is untested"
        );

        // (e) and it must re-enter at the end of every posting if re-derived.
        work_off(&mut flat, &arena, victim);
        work_off(&mut layered, &arena, victim);
        assert!(
            snapshot(&flat) == snapshot(&layered),
            "re-derivation of a masked base clause diverged"
        );
        assert!(join_guard_is_safe(&layered), "join guard claimed empty");
    }

    /// A base clause that is back-subsumed away and then derived again must
    /// re-enter at the *end* of every posting, exactly where the flat
    /// representation re-appends it — not back at its original base position.
    /// Saturation never actually re-derives a clause it just subsumed away, but
    /// the mask's "never un-mask" rule is what guarantees it could not go wrong,
    /// so the representation is checked directly.
    #[test]
    fn a_masked_base_clause_reenters_at_the_end_like_the_flat_representation() {
        let _test_env = crate::test_env::read();
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let e = sig.concept("E");
        let cc = |body: Vec<Pred>, head: Vec<Lit>| ContextClause::new(body, head, false, &sig);
        let arena = vec![
            cc(vec![cx(a, X)], vec![Lit::P(cx(b, X)), Lit::P(cx(c, X))]), // 0: subsumed away
            cc(vec![cx(d, X)], vec![Lit::P(cx(e, X))]),                   // 1: survivor
            cc(vec![cx(a, X)], vec![Lit::P(cx(b, X))]),                   // 2: the subsumer
        ];
        let sigs = sigs_of(&arena);

        let mut base = ClauseLayer::default();
        base.seed(&arena, 0);
        base.seed(&arena, 1);
        let base = Arc::new(base);

        let mut flat = Context::new(0, vec![], false, None);
        flat.delta.seed(&arena, 0);
        flat.delta.seed(&arena, 1);
        let mut layered = Context::new(0, vec![], false, None);
        layered.base = Some(Arc::clone(&base));

        flat.back_subsume(&arena, &sigs, &arena[2]);
        layered.back_subsume(&arena, &sigs, &arena[2]);
        assert!(layered.base_removed.contains(&0), "clause 0 must be masked");
        assert!(snapshot(&flat) == snapshot(&layered), "removal diverged");

        // Force the re-derivation the mask rule has to survive.
        work_off(&mut flat, &arena, 0);
        work_off(&mut layered, &arena, 0);
        assert_eq!(
            flat.worked_off().iter().collect::<Vec<u32>>(),
            vec![1, 0],
            "the flat representation re-appends at the end"
        );
        assert!(
            snapshot(&flat) == snapshot(&layered),
            "re-derivation of a masked base clause diverged"
        );
    }

    /// KM_SEED_FROM_SUBSET must remain a flat replay of the source's live
    /// worked-off sequence. A base plus removal mask is not equivalent because
    /// the base's Pred/Succ pools deliberately retain back-subsumed entries.
    #[test]
    fn subset_seed_materialization_reproduces_the_flat_seed_sequence() {
        let _test_env = crate::test_env::read();
        let sig = Sig::default();
        let arena = population(&sig, 90, 0x9e37_79b9_7f4a_7c15);
        let sigs = sigs_of(&arena);
        let split = 40u32;

        let mut base = ClauseLayer::default();
        for cid in 0..split {
            base.seed(&arena, cid);
        }
        let base = Arc::new(base);

        // A source context: base + some delta + at least one masked base clause.
        let mut src = Context::new(0, vec![], false, None);
        src.base = Some(Arc::clone(&base));
        for cid in split..arena.len() as u32 {
            if src.fwd_subsumed(&arena, &sigs, &arena[cid as usize], None) {
                continue;
            }
            src.back_subsume(&arena, &sigs, &arena[cid as usize]);
            work_off(&mut src, &arena, cid);
        }
        assert!(
            !src.base_removed.is_empty() && !src.delta.worked_off.is_empty(),
            "the source must have both a mask and a delta for this to prove anything"
        );

        // Flat seed: replay the source's live worked-off list into a fresh
        // context, which is what `central_successor_for_core` used to do.
        let mut flat = Context::new(1, vec![], false, None);
        for cid in src.worked_off().iter() {
            work_off(&mut flat, &arena, cid);
        }

        // The production subset path intentionally performs the same flat
        // replay, even when the source itself reads a shared base.
        let mut subset = Context::new(1, vec![], false, None);
        for cid in src.worked_off().iter() {
            work_off(&mut subset, &arena, cid);
        }

        assert_eq!(
            flat.worked_off().iter().collect::<Vec<u32>>(),
            src.worked_off().iter().collect::<Vec<u32>>(),
            "the flat seed must reproduce the source's worked-off order"
        );
        assert!(
            subset.base.is_none() && snapshot(&flat) == snapshot(&subset),
            "subset materialization diverged from the historical flat seed"
        );
    }

    /// A small ontology exercising successor contexts (function terms), a
    /// disjunction, a clash and several query roots — enough that both the
    /// non-root and the root shared closure are built and seeded.
    fn sample_ontology() -> (Sig, Vec<OntologyClause>) {
        let mut sig = Sig::default();
        let a = sig.concept("A");
        let b = sig.concept("B");
        let c = sig.concept("C");
        let d = sig.concept("D");
        let e = sig.concept("E");
        let g = sig.concept("G");
        let h = sig.concept("H");
        let k = sig.concept("K");
        let r = sig.role("r");
        let f = fterm(1);
        let clauses = vec![
            // A ⊑ ∃r.B
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(rl(r, X, f))]),
            OntologyClause::new(vec![cx(a, X)], vec![Lit::P(cx(b, f))]),
            // B ⊑ C ⊑ D
            OntologyClause::new(vec![cx(b, X)], vec![Lit::P(cx(c, X))]),
            OntologyClause::new(vec![cx(c, X)], vec![Lit::P(cx(d, X))]),
            // E ⊑ A, K ⊑ A
            OntologyClause::new(vec![cx(e, X)], vec![Lit::P(cx(a, X))]),
            OntologyClause::new(vec![cx(k, X)], vec![Lit::P(cx(a, X))]),
            // D ⊑ G ⊔ H  (a disjunction, so contexts split)
            OntologyClause::new(vec![cx(d, X)], vec![Lit::P(cx(g, X)), Lit::P(cx(h, X))]),
            // G ⊑ ⊥
            OntologyClause::new(vec![cx(g, X)], vec![]),
            // ⊤ ⊑ D (a fact-free TBox consequence that belongs to the shared closure)
            OntologyClause::new(vec![], vec![Lit::P(cx(d, X))]),
            // ∃r.C ⊑ H
            OntologyClause::new(vec![rl(r, X, Y), cx(c, Y)], vec![Lit::P(cx(h, X))]),
        ];
        (sig, clauses)
    }

    /// End to end: the base layer must not change a single classification
    /// result, nor the number of contexts the run creates (the shared closure is
    /// attached, not re-derived, so context creation is unchanged too).
    #[test]
    fn shared_base_classification_matches_flat() {
        let _test_env = crate::test_env::read();
        let (sig, clauses) = sample_ontology();
        let run = |base_layer: bool, seed_from_subset: bool| {
            let mut e = Engine::new(sig.clone(), clauses.clone(), 0);
            e.base_layer = base_layer;
            e.seed_from_subset = seed_from_subset;
            e.run();
            (
                e.subsumptions(),
                e.inconsistent(),
                e.num_contexts(),
                e.retained_clause_count(),
            )
        };
        let flat = run(false, false);
        let layered = run(true, false);
        assert_eq!(
            flat, layered,
            "the shared base layer changed the classification output"
        );
        assert!(
            !flat.0.is_empty(),
            "the sample ontology produced no subsumptions — the test is vacuous"
        );

        // Same again through the base-inheriting seed path.
        assert_eq!(
            run(false, true),
            run(true, true),
            "the inherited base + mask changed the classification output"
        );
    }
}
