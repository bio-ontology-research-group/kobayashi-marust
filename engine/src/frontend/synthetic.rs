//! Unified tracking of KM-synthesized internal entities across all CLI modes,
//! library entry points, worker threads, and worker subprocess boundaries.
//!
//! Every source rewrite or extended-query probe that introduces a fresh class,
//! individual, role, or probe datatype registers its exact full IRI(s) here via
//! a [`SyntheticScope`]. Every consumer (frontend profiling, `cb_to_ht`,
//! `konclude_ht::bridge`, `named_role_bound`, `realize`, `datatypes`,
//! `model_export`, `abox_rows`) reads from this exact registry — never by
//! matching IRI name prefixes such as `http://km.invalid/` or `urn:km:`.
//!
//! Across worker subprocess boundaries (`km ofn`, `km tableau`, `km engine`,
//! `km elc`), [`attach_to_command`] serializes the active [`SyntheticEntities`]
//! to a scope-owned temporary JSON file and passes its path only on the child
//! [`std::process::Command`] via [`SYNTHETIC_FILE_ENV`], avoiding process-global
//! env mutation. User-facing entry points strip [`SYNTHETIC_FILE_ENV`] via
//! `routing::WORKER_ONLY_KEYS`.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::PathBuf;
use std::process::Command;

use crate::orchestrate::tmpfile::TempPath;

/// Worker-only environment variable naming the JSON file containing the
/// serialized [`SyntheticEntities`] for a child worker process.
pub const SYNTHETIC_FILE_ENV: &str = "KM_SYNTHETIC_ENTITIES_FILE";

/// Exact full IRIs (without `<...>`) and short-name projections of synthetic
/// entities introduced by KM during the active reasoning run.
#[derive(Clone, Debug, Default, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct SyntheticEntities {
    /// Every synthetic class IRI introduced by source rewrites or probes
    /// (superset of `probe_classes`, `ground_private_classes`, `rule_part_classes`).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub classes: BTreeSet<String>,

    /// Every synthetic individual IRI introduced by source rewrites or probes
    /// (superset of `skolem_individuals`, plus `universal_role` hub,
    /// `ground_rule_source` anchor, `properties::range_extension` pairs,
    /// `positive_abox_quotient` merged individual).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub individuals: BTreeSet<String>,

    /// Every synthetic object/data property IRI introduced by source rewrites
    /// or probes (`universal_role` hub roles, `ground_rule_source` links/cover/
    /// chain loops, `realize` positive-EL guard role).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub roles: BTreeSet<String>,

    /// Extended-query probe class IRIs (`--top`, `--realize`, `--properties`,
    /// `--data-properties`, `--values`, `--different`). Queried by the reasoner,
    /// recognized as conservative probe definitions by `named_role_bound`, and
    /// excluded from exported models / ABox model rows.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub probe_classes: BTreeSet<String>,

    /// Property-probe filler class IRIs (`properties::extension`).
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub probe_fillers: BTreeSet<String>,

    /// Ground-rule compilation private class IRIs (`ground_rule_source`).
    /// Excluded from `ht_bridge` subject probes and exported models.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub ground_private_classes: BTreeSet<String>,

    /// `IriRegistry` short names for `ground_private_classes` in the active
    /// compiled run, consumed by `konclude_ht::bridge` in-process and in
    /// subprocess `km tableau`.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub ground_private_shorts: BTreeSet<String>,

    /// Active `rule_components` part class IRIs, recognized by `named_role_bound`.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub rule_part_classes: BTreeSet<String>,

    /// Exact opaque probe datatype IRIs added by `data_properties::extension`
    /// (`{ns}free`), recognized by `datatypes::is_data_property_probe_value`.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub data_probe_datatypes: BTreeSet<String>,

    /// Lenient-mode Skolemized anonymous-individual full IRIs (subset of
    /// `individuals`). Excluded from DL-safe rule named-individual domains,
    /// realization individual discovery, `iri_map`, and exported models.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub skolem_individuals: BTreeSet<String>,

    /// Collision-proof IRI escape marker(s) actually introduced by lenient mode
    /// in this run (guaranteed absent from the original source document).
    /// Always empty when no invalid IRI was escaped, so user IRIs containing
    /// literal `__km_lenient_uXXXX__` are never altered.
    #[serde(default, skip_serializing_if = "BTreeSet::is_empty")]
    pub escaped_markers: BTreeSet<String>,
}

fn normalize_iri(raw: &str) -> &str {
    let trimmed = raw.trim();
    trimmed
        .strip_prefix('<')
        .and_then(|s| s.strip_suffix('>'))
        .unwrap_or(trimmed)
}

impl SyntheticEntities {
    pub fn is_empty(&self) -> bool {
        self.classes.is_empty()
            && self.individuals.is_empty()
            && self.roles.is_empty()
            && self.probe_classes.is_empty()
            && self.probe_fillers.is_empty()
            && self.ground_private_classes.is_empty()
            && self.ground_private_shorts.is_empty()
            && self.rule_part_classes.is_empty()
            && self.data_probe_datatypes.is_empty()
            && self.skolem_individuals.is_empty()
            && self.escaped_markers.is_empty()
    }

    pub fn merge(&mut self, other: &SyntheticEntities) {
        self.classes.extend(other.classes.iter().cloned());
        self.individuals.extend(other.individuals.iter().cloned());
        self.roles.extend(other.roles.iter().cloned());
        self.probe_classes.extend(other.probe_classes.iter().cloned());
        self.probe_fillers.extend(other.probe_fillers.iter().cloned());
        self.ground_private_classes
            .extend(other.ground_private_classes.iter().cloned());
        self.ground_private_shorts
            .extend(other.ground_private_shorts.iter().cloned());
        self.rule_part_classes
            .extend(other.rule_part_classes.iter().cloned());
        self.data_probe_datatypes
            .extend(other.data_probe_datatypes.iter().cloned());
        self.skolem_individuals
            .extend(other.skolem_individuals.iter().cloned());
        self.escaped_markers
            .extend(other.escaped_markers.iter().cloned());
    }

    pub fn add_classes<I, S>(&mut self, iris: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for iri in iris {
            let norm = normalize_iri(iri.as_ref());
            if !norm.is_empty() {
                self.classes.insert(norm.to_string());
            }
        }
    }

    pub fn add_individuals<I, S>(&mut self, iris: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for iri in iris {
            let norm = normalize_iri(iri.as_ref());
            if !norm.is_empty() {
                self.individuals.insert(norm.to_string());
            }
        }
    }

    pub fn add_roles<I, S>(&mut self, iris: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for iri in iris {
            let norm = normalize_iri(iri.as_ref());
            if !norm.is_empty() {
                self.roles.insert(norm.to_string());
            }
        }
    }

    pub fn add_skolems<I, S>(&mut self, iris: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for iri in iris {
            let norm = normalize_iri(iri.as_ref());
            if !norm.is_empty() {
                self.skolem_individuals.insert(norm.to_string());
                self.individuals.insert(norm.to_string());
            }
        }
    }

    pub fn add_probe_classes<I, S>(&mut self, iris: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for iri in iris {
            let norm = normalize_iri(iri.as_ref());
            if !norm.is_empty() {
                self.probe_classes.insert(norm.to_string());
                self.classes.insert(norm.to_string());
            }
        }
    }

    pub fn add_probe_filler(&mut self, iri: &str) {
        let norm = normalize_iri(iri);
        if !norm.is_empty() {
            self.probe_fillers.insert(norm.to_string());
            self.probe_classes.insert(norm.to_string());
            self.classes.insert(norm.to_string());
        }
    }

    pub fn add_rule_part_classes<I, S>(&mut self, iris: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for iri in iris {
            let norm = normalize_iri(iri.as_ref());
            if !norm.is_empty() {
                self.rule_part_classes.insert(norm.to_string());
                self.classes.insert(norm.to_string());
            }
        }
    }

    pub fn add_ground_private_classes<I, S>(&mut self, iris: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for iri in iris {
            let norm = normalize_iri(iri.as_ref());
            if !norm.is_empty() {
                self.ground_private_classes.insert(norm.to_string());
                self.classes.insert(norm.to_string());
            }
        }
    }

    pub fn add_ground_private_shorts<I, S>(&mut self, shorts: I)
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for s in shorts {
            let trimmed = s.as_ref().trim();
            if !trimmed.is_empty() {
                self.ground_private_shorts.insert(trimmed.to_string());
            }
        }
    }

    pub fn add_data_probe_datatype(&mut self, iri: &str) {
        let norm = normalize_iri(iri);
        if !norm.is_empty() {
            self.data_probe_datatypes.insert(norm.to_string());
        }
    }
}

#[derive(Default)]
struct ScopeState {
    active: SyntheticEntities,
    depth: usize,
    generation: u64,
    cached_file: Option<(u64, PathBuf)>,
    owned_files: Vec<TempPath>,
    env_cache: Option<(std::ffi::OsString, SyntheticEntities)>,
}

thread_local! {
    static STATE: RefCell<ScopeState> = RefCell::new(ScopeState::default());
}

fn with_env_entities<R>(f: impl FnOnce(Option<&SyntheticEntities>) -> R) -> R {
    let Some(path) = std::env::var_os(SYNTHETIC_FILE_ENV) else {
        return f(None);
    };
    STATE.with(|s| {
        let mut st = s.borrow_mut();
        let hit = st
            .env_cache
            .as_ref()
            .is_some_and(|(cached_path, _)| *cached_path == path);
        if !hit {
            let loaded = std::fs::read(&path)
                .ok()
                .and_then(|bytes| serde_json::from_slice::<SyntheticEntities>(&bytes).ok());
            st.env_cache = loaded.map(|entities| (path, entities));
        }
        f(st.env_cache.as_ref().map(|(_, e)| e))
    })
}

/// Snapshot of the active [`SyntheticEntities`] for the current thread (and,
/// inside a worker subprocess, the inherited [`SYNTHETIC_FILE_ENV`] payload).
pub fn current() -> SyntheticEntities {
    let mut out = STATE.with(|s| s.borrow().active.clone());
    with_env_entities(|env_set| {
        if let Some(env_set) = env_set {
            out.merge(env_set);
        }
    });
    out
}

/// Record lenient Skolemized anonymous-individual full IRIs into the active
/// thread-local scope.
pub fn record_skolems<I, S>(iris: I)
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    STATE.with(|s| {
        let mut st = s.borrow_mut();
        let before = st.active.skolem_individuals.len();
        st.active.add_skolems(iris);
        if st.active.skolem_individuals.len() != before {
            st.generation = st.generation.wrapping_add(1);
            st.cached_file = None;
        }
    });
}

/// Record a collision-proof lenient IRI-escape marker introduced in this run
/// into the active thread-local scope.
pub fn record_escaped_marker(marker: String) {
    if marker.is_empty() {
        return;
    }
    STATE.with(|s| {
        let mut st = s.borrow_mut();
        if st.active.escaped_markers.insert(marker) {
            st.generation = st.generation.wrapping_add(1);
            st.cached_file = None;
        }
    });
}

/// Whether lenient mode actively escaped any invalid IRI in the current scope.
pub fn has_escaped_markers() -> bool {
    if STATE.with(|s| !s.borrow().active.escaped_markers.is_empty()) {
        return true;
    }
    with_env_entities(|env_set| env_set.is_some_and(|e| !e.escaped_markers.is_empty()))
}

/// Snapshot of active lenient IRI-escape markers (empty in O(1) when none).
pub fn active_escaped_markers() -> Vec<String> {
    let mut markers = STATE.with(|s| {
        s.borrow()
            .active
            .escaped_markers
            .iter()
            .cloned()
            .collect::<Vec<_>>()
    });
    with_env_entities(|env_set| {
        if let Some(env_set) = env_set {
            for m in &env_set.escaped_markers {
                if !markers.contains(m) {
                    markers.push(m.clone());
                }
            }
        }
    });
    markers
}

/// RAII scope guard that restores the prior [`SyntheticEntities`] and releases
/// any temporary subprocess transfer files created while this scope was active.
pub struct SyntheticScope {
    prev_active: Option<SyntheticEntities>,
    prev_files_len: usize,
    dec_depth: bool,
}

impl Drop for SyntheticScope {
    fn drop(&mut self) {
        STATE.with(|s| {
            let mut st = s.borrow_mut();
            if let Some(prev) = self.prev_active.take() {
                st.active = prev;
                st.generation = st.generation.wrapping_add(1);
                st.cached_file = None;
            }
            if self.dec_depth {
                st.depth = st.depth.saturating_sub(1);
            }
            if st.owned_files.len() > self.prev_files_len {
                st.owned_files.truncate(self.prev_files_len);
                st.cached_file = None;
            }
        });
    }
}

/// Enter a fresh empty root scope (used at user-facing entry points such as
/// `classify_extended`, `anytime::frontend`, incremental revisions).
pub fn enter_fresh() -> SyntheticScope {
    STATE.with(|s| {
        let mut st = s.borrow_mut();
        let prev = std::mem::take(&mut st.active);
        let prev_files_len = st.owned_files.len();
        st.depth += 1;
        st.generation = st.generation.wrapping_add(1);
        st.cached_file = None;
        SyntheticScope {
            prev_active: Some(prev),
            prev_files_len,
            dec_depth: true,
        }
    })
}

/// Enter a fresh empty root scope iff no outer scope is already active on this
/// thread; otherwise inherit the active scope transparently.
pub fn enter_root_if_needed() -> SyntheticScope {
    STATE.with(|s| {
        let mut st = s.borrow_mut();
        let prev_files_len = st.owned_files.len();
        if st.depth == 0 {
            let prev = std::mem::take(&mut st.active);
            st.depth = 1;
            st.generation = st.generation.wrapping_add(1);
            st.cached_file = None;
            SyntheticScope {
                prev_active: Some(prev),
                prev_files_len,
                dec_depth: true,
            }
        } else {
            SyntheticScope {
                prev_active: None,
                prev_files_len,
                dec_depth: false,
            }
        }
    })
}

/// Push a nested scope whose active set is `current_local ∪ delta`.
pub fn enter(delta: &SyntheticEntities) -> SyntheticScope {
    STATE.with(|s| {
        let mut st = s.borrow_mut();
        let prev = st.active.clone();
        let prev_files_len = st.owned_files.len();
        st.active.merge(delta);
        st.depth += 1;
        st.generation = st.generation.wrapping_add(1);
        st.cached_file = None;
        SyntheticScope {
            prev_active: Some(prev),
            prev_files_len,
            dec_depth: true,
        }
    })
}

/// Replace the active thread-local set with `exact` for the duration of the
/// guard (used when propagating the parent thread's snapshot into worker
/// threads spawned by `std::thread::scope`).
pub fn enter_exact(exact: SyntheticEntities) -> SyntheticScope {
    STATE.with(|s| {
        let mut st = s.borrow_mut();
        let prev = std::mem::replace(&mut st.active, exact);
        let prev_files_len = st.owned_files.len();
        st.depth += 1;
        st.generation = st.generation.wrapping_add(1);
        st.cached_file = None;
        SyntheticScope {
            prev_active: Some(prev),
            prev_files_len,
            dec_depth: true,
        }
    })
}

/// Convenience helper: enter a scope adding fresh rewrite classes.
pub fn enter_fresh_classes<I, S>(classes: I) -> SyntheticScope
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let mut delta = SyntheticEntities::default();
    delta.add_classes(classes);
    enter(&delta)
}

/// Convenience helper: enter a scope adding `rule_components` part classes.
pub fn enter_rule_part_classes<I, S>(classes: I) -> SyntheticScope
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let mut delta = SyntheticEntities::default();
    delta.add_rule_part_classes(classes);
    enter(&delta)
}

/// Convenience helper: enter a scope adding `ground_rule_source` private entities.
pub fn enter_ground_rule(
    private_classes: &BTreeSet<String>,
    private_individuals: &BTreeSet<String>,
    private_roles: &BTreeSet<String>,
) -> SyntheticScope {
    let mut delta = SyntheticEntities::default();
    delta.add_ground_private_classes(private_classes.iter());
    delta.add_individuals(private_individuals.iter());
    delta.add_roles(private_roles.iter());
    enter(&delta)
}

/// Convenience helper: enter a scope adding the short names corresponding to
/// `ground_private_classes` for `konclude_ht::bridge` workers.
pub fn enter_ground_private_shorts<I, S>(shorts: I) -> SyntheticScope
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let mut delta = SyntheticEntities::default();
    delta.add_ground_private_shorts(shorts);
    enter(&delta)
}

/// Attach the active [`SyntheticEntities`] to a child worker [`Command`].
///
/// When the active set is empty, [`SYNTHETIC_FILE_ENV`] is explicitly removed
/// from the child environment. Otherwise, the active set is serialized once per
/// scope generation into a scope-owned temporary JSON file and passed to the
/// child via [`SYNTHETIC_FILE_ENV`].
pub fn attach_to_command(cmd: &mut Command) {
    let local_empty = STATE.with(|s| s.borrow().active.is_empty());
    if local_empty {
        if let Some(existing) = std::env::var_os(SYNTHETIC_FILE_ENV) {
            cmd.env(SYNTHETIC_FILE_ENV, existing);
        } else {
            cmd.env_remove(SYNTHETIC_FILE_ENV);
        }
        return;
    }
    let path_opt: Option<PathBuf> = STATE.with(|s| {
        let mut st = s.borrow_mut();
        if let Some((gen, ref path)) = st.cached_file {
            if gen == st.generation && path.exists() {
                return Some(path.clone());
            }
        }
        let mut merged = st.active.clone();
        if let Some(path) = std::env::var_os(SYNTHETIC_FILE_ENV) {
            let hit = st
                .env_cache
                .as_ref()
                .is_some_and(|(cached_path, _)| *cached_path == path);
            if !hit {
                let loaded = std::fs::read(&path)
                    .ok()
                    .and_then(|bytes| serde_json::from_slice::<SyntheticEntities>(&bytes).ok());
                st.env_cache = loaded.map(|entities| (path, entities));
            }
            if let Some((_, ref env_set)) = st.env_cache {
                merged.merge(env_set);
            }
        }
        let Ok(bytes) = serde_json::to_vec(&merged) else {
            return None;
        };
        let file = TempPath::new(".synthetic.json");
        if std::fs::write(file.path(), bytes).is_err() {
            return None;
        }
        let path = file.path().to_path_buf();
        st.cached_file = Some((st.generation, path.clone()));
        st.owned_files.push(file);
        Some(path)
    });
    match path_opt {
        Some(path) => {
            cmd.env(SYNTHETIC_FILE_ENV, path);
        }
        None => {
            cmd.env_remove(SYNTHETIC_FILE_ENV);
        }
    }
}

/// Whether `token` (with or without `<...>`) is one of the exact Skolemized
/// anonymous individuals generated by lenient mode in THIS run.
pub fn is_tracked_skolem_anon_iri(token: &str) -> bool {
    let inner = normalize_iri(token);
    if inner.is_empty() {
        return false;
    }
    if STATE.with(|s| s.borrow().active.skolem_individuals.contains(inner)) {
        return true;
    }
    with_env_entities(|env_set| env_set.is_some_and(|e| e.skolem_individuals.contains(inner)))
}

/// Whether `datatype_iri` (without `<...>`) is an exact opaque probe datatype
/// registered by `data_properties::extension` in THIS run.
pub fn is_data_probe_datatype(datatype_iri: &str) -> bool {
    let inner = normalize_iri(datatype_iri);
    if inner.is_empty() {
        return false;
    }
    if STATE.with(|s| s.borrow().active.data_probe_datatypes.contains(inner)) {
        return true;
    }
    with_env_entities(|env_set| env_set.is_some_and(|e| e.data_probe_datatypes.contains(inner)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nested_scopes_merge_and_restore_cleanly() {
        let _root = enter_fresh();
        assert!(current().is_empty());

        record_skolems(["<urn:km:lenient:anon#km_lenient_anon_b0>"]);
        assert!(is_tracked_skolem_anon_iri("urn:km:lenient:anon#km_lenient_anon_b0"));
        assert!(current()
            .individuals
            .contains("urn:km:lenient:anon#km_lenient_anon_b0"));

        {
            let mut delta = SyntheticEntities::default();
            delta.add_probe_classes(["http://km.invalid/top#thing"]);
            delta.add_data_probe_datatype("http://km.invalid/dataproperties#free");
            let _nested = enter(&delta);
            let cur = current();
            assert!(cur.skolem_individuals.contains("urn:km:lenient:anon#km_lenient_anon_b0"));
            assert!(cur.probe_classes.contains("http://km.invalid/top#thing"));
            assert!(cur.classes.contains("http://km.invalid/top#thing"));
            assert!(is_data_probe_datatype("http://km.invalid/dataproperties#free"));
        }

        let after = current();
        assert!(after.skolem_individuals.contains("urn:km:lenient:anon#km_lenient_anon_b0"));
        assert!(after.probe_classes.is_empty());
        assert!(!is_data_probe_datatype("http://km.invalid/dataproperties#free"));
    }

    #[test]
    fn enter_root_if_needed_inherits_existing_scope() {
        let _outer = enter_fresh();
        record_skolems(["urn:km:lenient:anon#km_lenient_anon_b1"]);
        {
            let _inner = enter_root_if_needed();
            assert!(is_tracked_skolem_anon_iri("urn:km:lenient:anon#km_lenient_anon_b1"));
        }
        assert!(is_tracked_skolem_anon_iri("urn:km:lenient:anon#km_lenient_anon_b1"));
    }

    #[test]
    fn attach_to_command_serializes_active_set_and_cleans_up_on_drop() {
        let mut exported_path: Option<PathBuf> = None;
        {
            let _root = enter_fresh();
            record_skolems(["urn:km:lenient:anon#km_lenient_anon_b0"]);
            let mut cmd = Command::new("true");
            attach_to_command(&mut cmd);
            for (k, v) in cmd.get_envs() {
                if k == SYNTHETIC_FILE_ENV {
                    let p = PathBuf::from(v.expect("path value"));
                    let loaded: SyntheticEntities =
                        serde_json::from_slice(&std::fs::read(&p).expect("read file"))
                            .expect("parse json");
                    assert!(loaded
                        .skolem_individuals
                        .contains("urn:km:lenient:anon#km_lenient_anon_b0"));
                    exported_path = Some(p);
                }
            }
        }
        let p = exported_path.expect("synthetic env path set");
        assert!(!p.exists(), "temp synthetic file should be removed when scope drops");
    }
}
