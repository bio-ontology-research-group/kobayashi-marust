//! Certified CB classification (`km classify --cbalg-checker`,
//! docs/CB-RUST-REFINEMENT.md section 3): the last step before publication.
//!
//! Every CB worker that the Lean checker accepted leaves the exact answer
//! bytes the checker read in the rows directory (`KM_CB_CBALG_LOG` + `.rows`).
//! The orchestrator records the name tables it mapped worker answers with
//! (`record_names`).  Before anything reaches stdout, [`audit`] maps every
//! checked row with those tables, exactly as the output mapping does
//! (internal names and self pairs dropped, a row holding `owl:Nothing` read
//! as an unsatisfiable class, its other pairs kept), and requires the published answer to be that
//! set: no published pair, unsatisfiable class or consistency verdict that
//! no checked row supports, and none missing.  Any difference refuses the
//! answer, so an output the checker never read (an alias row, a row added
//! by a later rewrite or fallback) cannot be published.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Mutex;

/// The name tables of every worker answer the orchestrator mapped in this
/// process: `(short → published name, names that are never internal)`.
static NAMES: Mutex<Option<(BTreeMap<String, String>, HashSet<String>)>> = Mutex::new(None);
/// Set when two mapped answers disagree on a name (the audit then refuses).
static CONFLICT: Mutex<Option<String>> = Mutex::new(None);

/// Whether this process runs under `km classify --cbalg-checker`.
pub fn enabled() -> bool {
    std::env::var_os("KM_CB_CBALG_LOG").is_some()
}

/// The directory where gated workers leave the answers the checker accepted.
pub fn rows_dir() -> Option<PathBuf> {
    let log = std::env::var_os("KM_CB_CBALG_LOG")?;
    let mut dir = log;
    dir.push(".rows");
    Some(PathBuf::from(dir))
}

/// Record the name tables used to map a worker answer (certified runs only).
pub(crate) fn record_names(iri_map: &BTreeMap<String, String>, named: &[String]) {
    if !enabled() {
        return;
    }
    let mut guard = NAMES.lock().unwrap_or_else(|e| e.into_inner());
    let (map, keep) = guard.get_or_insert_with(Default::default);
    for (short, full) in iri_map {
        match map.get(short) {
            Some(old) if old != full => {
                *CONFLICT.lock().unwrap_or_else(|e| e.into_inner()) =
                    Some(format!("name {short} maps to both {old} and {full}"));
            }
            Some(_) => {}
            None => {
                map.insert(short.clone(), full.clone());
            }
        }
    }
    keep.extend(named.iter().cloned());
}

fn is_bottom(s: &str) -> bool {
    s == "owl:Nothing" || s == "http://www.w3.org/2002/07/owl#Nothing" || s == "\u{22A5}"
}

/// The published answer, as the audit compares it.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Published {
    pub consistent: bool,
    pub pairs: BTreeSet<(String, String)>,
    pub unsatisfiable: BTreeSet<String>,
}

/// One accepted worker answer (`km engine` output: rows by subject).
#[derive(serde::Deserialize)]
struct Answer {
    subsumptions: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    inconsistent: bool,
}

/// What the checked rows say after the output mapping.
pub fn expected_from_answers(
    answers: &[(BTreeMap<String, Vec<String>>, bool)],
    iri_map: &BTreeMap<String, String>,
    named: &HashSet<String>,
) -> Published {
    let is_internal = |n: &str| -> bool {
        if named.contains(n) {
            return false;
        }
        n.starts_with("Q_")
            || n.starts_with("__")
            || n.starts_with("aux_")
            || n.starts_with("def_")
            || (n.contains(':') && !is_bottom(n))
    };
    let map = |n: &str| -> String { iri_map.get(n).cloned().unwrap_or_else(|| n.to_string()) };
    let mut out = Published { consistent: true, ..Default::default() };
    for (_, inconsistent) in answers {
        if *inconsistent {
            out.consistent = false;
        }
    }
    if !out.consistent {
        return out;
    }
    for (rows, _) in answers {
        for (a, sups) in rows {
            if is_internal(a) {
                continue;
            }
            let fa = map(a);
            // plain classify lists an unsatisfiable class and keeps its row
            // (docs/V1.7.0-SPEED.md 4(c3)); the row's pairs are entailed
            if sups.iter().any(|s| is_bottom(s)) {
                out.unsatisfiable.insert(fa.clone());
            }
            for s in sups {
                if is_bottom(s) || is_internal(s) || s == a {
                    continue;
                }
                let fs = map(s);
                if fs != fa {
                    out.pairs.insert((fa.clone(), fs));
                }
            }
        }
    }
    out
}

/// Read every accepted answer of the rows directory.
fn read_answers(dir: &Path) -> Result<Answers, String> {
    let mut answers = Vec::new();
    let entries = std::fs::read_dir(dir)
        .map_err(|e| format!("no checked worker answer ({}: {e})", dir.display()))?;
    for entry in entries {
        let path = entry.map_err(|e| e.to_string())?.path();
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        let answer: Answer = serde_json::from_slice(&bytes)
            .map_err(|e| format!("checked answer {}: {e}", path.display()))?;
        answers.push((answer.subsumptions, answer.inconsistent));
    }
    if answers.is_empty() {
        return Err("no checked worker answer".into());
    }
    Ok(answers)
}

type Answers = Vec<(BTreeMap<String, Vec<String>>, bool)>;

/// The checked answers, read by [`take_rows`].
static ANSWERS: Mutex<Option<Result<Answers, String>>> = Mutex::new(None);

/// Read the checked answers into memory and remove the rows directory
/// (called by the supervisor's gate, before the answer is mapped).
pub fn take_rows() {
    let Some(dir) = rows_dir() else { return };
    let answers = read_answers(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    *ANSWERS.lock().unwrap_or_else(|e| e.into_inner()) = Some(answers);
}

/// Compare the answer about to be published with the checked rows that
/// [`take_rows`] read; `Err` names the first difference.
pub fn audit(published: &Published) -> Result<(), String> {
    let answers = ANSWERS
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .take()
        .unwrap_or_else(|| Err("the checked answers were not read".into()));
    let answers = answers?;
    if let Some(conflict) = CONFLICT.lock().unwrap_or_else(|e| e.into_inner()).clone() {
        return Err(conflict);
    }
    let guard = NAMES.lock().unwrap_or_else(|e| e.into_inner());
    let empty = Default::default();
    let (map, named) = guard.as_ref().unwrap_or(&empty);
    let expected = expected_from_answers(&answers, map, named);
    compare(published, &expected)
}

/// `Ok` when `published` is `expected`; otherwise the first difference.
pub fn compare(published: &Published, expected: &Published) -> Result<(), String> {
    if published.consistent != expected.consistent {
        return Err(format!(
            "published consistent={} but the checked answers say consistent={}",
            published.consistent, expected.consistent
        ));
    }
    if !published.consistent {
        // An inconsistent answer publishes no pair; every class is
        // unsatisfiable, which the checked inconsistency entails.
        if let Some((a, b)) = published.pairs.iter().next() {
            return Err(format!("published pair {a} ⊑ {b} beside an inconsistency"));
        }
        return Ok(());
    }
    // Plain `classify` prints the row of an unsatisfiable class on some
    // routes and not on others (docs/V1.7.0-SPEED.md 4(c3)); the certified
    // route cannot know which one plain takes, so it does not publish one.
    if let Some((a, b)) = published.pairs.iter().find(|(a, _)| published.unsatisfiable.contains(a)) {
        return Err(format!(
            "the unsatisfiable class {a} has a row ({a} ⊑ {b}), whose printing depends on the route"
        ));
    }
    if let Some((a, b)) = published.pairs.difference(&expected.pairs).next() {
        return Err(format!("published pair {a} ⊑ {b} is not a checked row"));
    }
    if let Some((a, b)) = expected.pairs.difference(&published.pairs).next() {
        return Err(format!("checked pair {a} ⊑ {b} is not published"));
    }
    if let Some(a) = published.unsatisfiable.difference(&expected.unsatisfiable).next() {
        return Err(format!("published unsatisfiable class {a} is not a checked row"));
    }
    if let Some(a) = expected.unsatisfiable.difference(&published.unsatisfiable).next() {
        return Err(format!("checked unsatisfiable class {a} is not published"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rows(r: &[(&str, &[&str])]) -> BTreeMap<String, Vec<String>> {
        r.iter()
            .map(|(a, s)| (a.to_string(), s.iter().map(|x| x.to_string()).collect()))
            .collect()
    }

    #[test]
    fn mapping_drops_internal_names_and_reads_bottom_rows() {
        let _test_env = crate::test_env::read();
        let map: BTreeMap<String, String> =
            [("A", ":A"), ("B", ":B"), ("C", ":C")].iter().map(|(a, b)| (a.to_string(), b.to_string())).collect();
        let answers = vec![(rows(&[("A", &["B", "Q_0", "A"]), ("C", &["owl:Nothing", "A"]), ("Q_1", &["A"])]), false)];
        let e = expected_from_answers(&answers, &map, &HashSet::new());
        assert!(e.consistent);
        assert_eq!(
            e.pairs,
            [(":A".to_string(), ":B".to_string()), (":C".to_string(), ":A".to_string())].into_iter().collect()
        );
        assert_eq!(e.unsatisfiable, [":C".to_string()].into_iter().collect());
    }

    #[test]
    fn an_unchecked_row_is_refused() {
        let _test_env = crate::test_env::read();
        let map = BTreeMap::new();
        let answers = vec![(rows(&[("A", &["B"]), ("B", &[])]), false)];
        let expected = expected_from_answers(&answers, &map, &HashSet::new());
        let mut published = Published { consistent: true, ..Default::default() };
        published.pairs.insert(("A".into(), "B".into()));
        assert!(compare(&published, &expected).is_ok());
        // an alias row the checker never read
        published.pairs.insert(("A2".into(), "B".into()));
        assert!(compare(&published, &expected).is_err());
        published.pairs.remove(&("A2".to_string(), "B".to_string()));
        published.unsatisfiable.insert("D".into());
        assert!(compare(&published, &expected).is_err());
        published.unsatisfiable.clear();
        // a row of an unsatisfiable class is refused even when checked
        let answers2 = vec![(rows(&[("A", &["B", "owl:Nothing"]), ("B", &[])]), false)];
        let expected2 = expected_from_answers(&answers2, &map, &HashSet::new());
        let published2 = Published {
            consistent: true,
            pairs: [("A".to_string(), "B".to_string())].into_iter().collect(),
            unsatisfiable: ["A".to_string()].into_iter().collect(),
        };
        assert!(compare(&published2, &expected2).is_err());
        published.consistent = false;
        assert!(compare(&published, &expected).is_err());
    }
}
