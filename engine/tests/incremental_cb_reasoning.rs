use std::collections::BTreeMap;
use std::io::Write;
use std::process::{Command, Stdio};
use std::sync::Mutex;

use kobayashi_marust::incremental::{
    classify_fresh, ChangeStrategy, IncrementalBackend, IncrementalClassifier,
    IncrementalReasoningError, IncrementalResult,
};
use kobayashi_marust::json_io::{JAtom, JClause, JTerm};

static ENV_LOCK: Mutex<()> = Mutex::new(());

fn var(name: &str) -> JTerm {
    JTerm::Var {
        name: name.to_string(),
    }
}

fn fun(function: &str) -> JTerm {
    JTerm::Fun {
        function: function.to_string(),
        arg: Box::new(var("x")),
    }
}

fn ind(name: &str) -> JTerm {
    JTerm::Ind {
        name: name.to_string(),
    }
}

fn concept(name: &str, term: JTerm) -> JAtom {
    JAtom::Concept {
        concept: name.to_string(),
        term,
    }
}

fn role(name: &str, source: JTerm, target: JTerm) -> JAtom {
    JAtom::Role {
        role: name.to_string(),
        source,
        target,
    }
}

fn equality(left: JTerm, right: JTerm) -> JAtom {
    JAtom::Eq { left, right }
}

fn clause(body: Vec<JAtom>, head: Vec<JAtom>) -> JClause {
    JClause { body, head }
}

fn fresh_worker(clauses: &[JClause], worker: &str, nominals: bool) -> IncrementalResult {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    command
        .arg(worker)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .env("KM_THREADS", "1")
        .env_remove("KM_ELC_CERT")
        .env_remove("KM_ENGINE_MAX_CONTEXTS")
        .env_remove("KM_ENGINE_MAX_CLAUSES")
        .env_remove("KM_MSG_CAP")
        .env_remove("KM_NOM_BUDGET")
        .env_remove("KM_NOMINALS");
    if nominals {
        command.env("KM_NOMINALS", "1");
    }
    let mut child = command.spawn().expect("spawn fresh KM worker");
    serde_json::to_writer(
        child.stdin.as_mut().expect("worker stdin"),
        &serde_json::json!({"clauses": clauses}),
    )
    .expect("write fresh worker input");
    child
        .stdin
        .take()
        .expect("close worker stdin")
        .flush()
        .unwrap();
    let output = child.wait_with_output().expect("wait for fresh KM worker");
    assert!(
        output.status.success(),
        "fresh {worker} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let value: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("fresh worker JSON output");
    let subsumptions: BTreeMap<String, Vec<String>> =
        serde_json::from_value(value["subsumptions"].clone()).expect("subsumption map");
    let dropped = value["dropped"].as_u64().unwrap_or(0) as usize;
    assert_eq!(dropped, 0, "fresh worker unexpectedly dropped clauses");
    IncrementalResult {
        subsumptions,
        inconsistent: value["inconsistent"].as_bool().expect("consistency flag"),
        dropped,
        unresolved: value["unresolved"]
            .as_array()
            .map(|items| {
                items
                    .iter()
                    .map(|item| item.as_str().unwrap().to_string())
                    .collect()
            })
            .unwrap_or_default(),
    }
}

fn assert_fresh_cb(session: &IncrementalClassifier, snapshot: &[JClause], nominals: bool) {
    let fresh = fresh_worker(snapshot, "engine", nominals);
    assert_eq!(session.result(), fresh);
}

fn assert_fresh_route(session: &IncrementalClassifier, snapshot: &[JClause]) {
    let (backend, fresh) = classify_fresh(snapshot).expect("fresh exact route");
    assert_eq!(session.backend(), backend);
    assert_eq!(session.result(), fresh);
}

#[test]
fn cb_additions_removals_and_rejections_match_every_fresh_fixpoint() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    std::env::remove_var("KM_ELC_CERT");
    std::env::remove_var("KM_MSG_CAP");
    std::env::remove_var("KM_NOM_BUDGET");
    std::env::remove_var("KM_NOMINALS");

    let disjunction = clause(
        vec![concept("A", var("x"))],
        vec![concept("B", var("x")), concept("C", var("x"))],
    );
    let b_to_d = clause(vec![concept("B", var("x"))], vec![concept("D", var("x"))]);
    let c_to_d = clause(vec![concept("C", var("x"))], vec![concept("D", var("x"))]);
    let mut snapshot = vec![disjunction.clone()];
    let mut session = IncrementalClassifier::new(snapshot.clone()).expect("CB snapshot");
    assert_eq!(session.backend(), IncrementalBackend::Cb);
    assert_fresh_cb(&session, &snapshot, false);

    let update = session
        .add_clauses(vec![b_to_d.clone(), c_to_d.clone()])
        .expect("CB addition");
    snapshot.extend([b_to_d.clone(), c_to_d.clone()]);
    assert_eq!(update.strategy, ChangeStrategy::ExactRebuild);
    assert_eq!(update.added_clause_ids, vec![2, 3]);
    assert_eq!(session.is_subsumed_by("A", "D"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);

    let removal = session.remove_clauses(&[2]).expect("CB removal");
    snapshot.remove(1);
    assert_eq!(removal.strategy, ChangeStrategy::ExactRebuild);
    assert_eq!(session.is_subsumed_by("A", "D"), Some(false));
    assert_fresh_cb(&session, &snapshot, false);

    let removal = session.remove_clauses(&[1]).expect("CB to EL removal");
    snapshot.remove(0);
    assert_eq!(removal.backend_before, IncrementalBackend::Cb);
    assert_eq!(removal.backend_after, IncrementalBackend::El);
    assert_eq!(session.clause_ids(), vec![3]);
    assert_fresh_route(&session, &snapshot);

    let update = session
        .add_clauses(vec![disjunction.clone()])
        .expect("EL to CB addition");
    snapshot.push(disjunction);
    assert_eq!(update.added_clause_ids, vec![4]);
    assert_eq!(update.backend_after, IncrementalBackend::Cb);
    assert_fresh_cb(&session, &snapshot, false);

    let replacement = clause(
        vec![concept("A", var("x"))],
        vec![concept("B", var("x")), concept("E", var("x"))],
    );
    let update = session
        .apply_change(&[4], vec![replacement.clone()])
        .expect("atomic CB replacement");
    snapshot.pop();
    snapshot.push(replacement);
    assert_eq!(update.revision, 5);
    assert_eq!(update.removed_clause_ids, vec![4]);
    assert_eq!(update.added_clause_ids, vec![5]);
    assert_eq!(session.clause_ids(), vec![3, 5]);
    assert_fresh_cb(&session, &snapshot, false);

    let before = session.result();
    let before_revision = session.revision();
    let unsupported = clause(
        Vec::new(),
        vec![concept(
            "Unsupported",
            JTerm::Aux {
                root: "r".to_string(),
                label: Vec::new(),
            },
        )],
    );
    assert_eq!(
        session.apply_change(&[5], vec![unsupported]),
        Err(IncrementalReasoningError::UnsupportedClauses { dropped: 1 })
    );
    assert_eq!(session.revision(), before_revision);
    assert_eq!(session.result(), before);
    assert_eq!(session.clause_ids(), vec![3, 5]);

    assert_eq!(
        session.remove_clauses(&[5, 5]),
        Err(IncrementalReasoningError::DuplicateClauseIds { ids: vec![5] })
    );
    assert_eq!(
        session.remove_clauses(&[999]),
        Err(IncrementalReasoningError::UnknownClauseIds { ids: vec![999] })
    );
    assert_eq!(session.revision(), before_revision);
    assert_eq!(session.result(), before);
}

#[test]
fn cb_removal_and_replacement_retain_disconnected_component_fixpoints() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    std::env::remove_var("KM_ELC_CERT");
    std::env::remove_var("KM_MSG_CAP");
    std::env::remove_var("KM_NOM_BUDGET");
    std::env::remove_var("KM_NOMINALS");

    let mut snapshot = vec![
        clause(
            vec![concept("A", var("x"))],
            vec![concept("B", var("x")), concept("C", var("x"))],
        ),
        clause(vec![concept("B", var("x"))], vec![concept("D", var("x"))]),
        clause(vec![concept("C", var("x"))], vec![concept("D", var("x"))]),
        clause(
            vec![concept("X", var("x"))],
            vec![concept("Y", var("x")), concept("Z", var("x"))],
        ),
        clause(vec![concept("Y", var("x"))], vec![concept("W", var("x"))]),
        clause(vec![concept("Z", var("x"))], vec![concept("W", var("x"))]),
    ];
    let mut session = IncrementalClassifier::new(snapshot.clone()).expect("two-component CB");
    assert_eq!(session.backend(), IncrementalBackend::Cb);
    assert_eq!(session.is_subsumed_by("A", "D"), Some(true));
    assert_eq!(session.is_subsumed_by("X", "W"), Some(true));

    let removal = session.remove_clauses(&[2]).expect("component CB removal");
    snapshot.remove(1);
    assert_eq!(removal.strategy, ChangeStrategy::CbDelta);
    assert!(removal.reused_fixpoint);
    assert!(removal.reused_subsumptions > 0);
    assert_eq!(session.is_subsumed_by("A", "D"), Some(false));
    assert_eq!(session.is_subsumed_by("X", "W"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);

    let replacement = clause(vec![concept("C", var("x"))], vec![concept("E", var("x"))]);
    let update = session
        .apply_change(&[3], vec![replacement.clone()])
        .expect("component CB replacement");
    snapshot.remove(1);
    snapshot.push(replacement);
    assert_eq!(update.strategy, ChangeStrategy::CbDelta);
    assert!(update.reused_fixpoint);
    assert!(update.reused_subsumptions > 0);
    assert_eq!(session.is_subsumed_by("X", "W"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);
}

#[test]
fn roles_chains_and_cardinality_equalities_match_fresh_batches() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    std::env::remove_var("KM_ELC_CERT");
    std::env::remove_var("KM_MSG_CAP");
    std::env::remove_var("KM_NOM_BUDGET");
    std::env::remove_var("KM_NOMINALS");

    let role_chain_snapshot = vec![
        clause(
            vec![concept("A", var("x"))],
            vec![role("R", var("x"), fun("f"))],
        ),
        clause(vec![concept("A", var("x"))], vec![concept("B", fun("f"))]),
        clause(
            vec![concept("B", var("x"))],
            vec![role("S", var("x"), fun("g"))],
        ),
        clause(vec![concept("B", var("x"))], vec![concept("C", fun("g"))]),
        clause(
            vec![role("R", var("x"), var("y")), role("S", var("y"), var("z"))],
            vec![role("T", var("x"), var("z"))],
        ),
        clause(
            vec![role("T", var("x"), var("y")), concept("C", var("y"))],
            vec![concept("D", var("x"))],
        ),
    ];
    let mut chain_session =
        IncrementalClassifier::new(role_chain_snapshot[..4].to_vec()).expect("initial EL roles");
    assert_fresh_route(&chain_session, &role_chain_snapshot[..4]);
    let update = chain_session
        .add_clauses(role_chain_snapshot[4..].to_vec())
        .expect("EL role-chain addition");
    assert_eq!(update.strategy, ChangeStrategy::ElDelta);
    assert_eq!(chain_session.is_subsumed_by("A", "D"), Some(true));
    assert_fresh_route(&chain_session, &role_chain_snapshot);
    assert_eq!(
        chain_session.result(),
        fresh_worker(&role_chain_snapshot, "elc", false)
    );
    chain_session
        .remove_clauses(&update.added_clause_ids)
        .expect("role-chain removal");
    assert_fresh_route(&chain_session, &role_chain_snapshot[..4]);

    let distinct = clause(
        vec![concept("Q", var("x")), equality(fun("f"), fun("g"))],
        Vec::new(),
    );
    let at_most = clause(
        vec![concept("Q", var("x"))],
        vec![equality(fun("f"), fun("g"))],
    );
    let mut cardinality_snapshot = vec![
        clause(
            vec![concept("Q", var("x"))],
            vec![role("R", var("x"), fun("f"))],
        ),
        clause(
            vec![concept("Q", var("x"))],
            vec![role("R", var("x"), fun("g"))],
        ),
        distinct,
    ];
    let mut cardinality_session = IncrementalClassifier::new(cardinality_snapshot.clone())
        .expect("CB number-restriction normal forms");
    assert_eq!(cardinality_session.backend(), IncrementalBackend::Cb);
    assert_fresh_cb(&cardinality_session, &cardinality_snapshot, false);
    let update = cardinality_session
        .add_clauses(vec![at_most.clone()])
        .expect("at-most equality addition");
    cardinality_snapshot.push(at_most);
    assert_eq!(update.strategy, ChangeStrategy::CbDelta);
    assert!(update.reused_fixpoint);
    assert_eq!(
        cardinality_session.is_subsumed_by("Q", "owl:Nothing"),
        Some(true)
    );
    assert_fresh_cb(&cardinality_session, &cardinality_snapshot, false);
    cardinality_session
        .remove_clauses(&update.added_clause_ids)
        .expect("at-most equality removal");
    cardinality_snapshot.pop();
    assert_eq!(
        cardinality_session.is_subsumed_by("Q", "owl:Nothing"),
        Some(false)
    );
    assert_fresh_cb(&cardinality_session, &cardinality_snapshot, false);
}

#[test]
fn nominal_updates_match_fresh_nominal_cb() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    std::env::remove_var("KM_ELC_CERT");
    std::env::remove_var("KM_MSG_CAP");
    std::env::remove_var("KM_NOM_BUDGET");
    std::env::set_var("KM_NOMINALS", "1");
    let nominal_fact = clause(Vec::new(), vec![concept("B", ind("a"))]);
    let nominal_link = clause(
        vec![concept("A", var("x"))],
        vec![equality(var("x"), ind("a"))],
    );
    // B is an existing CB trigger, so that only the individual prevents reuse.
    let b_to_d = clause(vec![concept("B", var("x"))], vec![concept("D", var("x"))]);
    let b_to_c = clause(vec![concept("B", var("x"))], vec![concept("C", var("x"))]);
    let mut snapshot = vec![nominal_fact, nominal_link, b_to_d];
    let mut session = IncrementalClassifier::new(snapshot.clone()).expect("nominal CB snapshot");
    assert_eq!(session.backend(), IncrementalBackend::Cb);
    assert_fresh_cb(&session, &snapshot, true);
    let update = session
        .add_clauses(vec![b_to_c.clone()])
        .expect("nominal CB addition");
    snapshot.push(b_to_c);
    // Clauses that name an individual are never retained.
    assert_eq!(update.strategy, ChangeStrategy::ExactRebuild);
    assert!(!update.reused_fixpoint);
    assert_fresh_cb(&session, &snapshot, true);
    session
        .remove_clauses(&update.added_clause_ids)
        .expect("nominal CB removal");
    snapshot.pop();
    assert_fresh_cb(&session, &snapshot, true);

    let new_individual_fact = clause(Vec::new(), vec![concept("B", ind("b"))]);
    let update = session
        .add_clauses(vec![new_individual_fact.clone()])
        .expect("new-individual fact exact fallback");
    snapshot.push(new_individual_fact);
    assert_eq!(update.strategy, ChangeStrategy::ExactRebuild);
    assert!(!update.reused_fixpoint);
    assert_fresh_cb(&session, &snapshot, true);

    let asserted_same = clause(Vec::new(), vec![equality(ind("a"), ind("b"))]);
    let update = session
        .add_clauses(vec![asserted_same.clone()])
        .expect("asserted same-individual exact fallback");
    snapshot.push(asserted_same);
    assert_eq!(update.strategy, ChangeStrategy::ExactRebuild);
    assert!(!update.reused_fixpoint);
    assert_fresh_cb(&session, &snapshot, true);
    std::env::remove_var("KM_NOMINALS");
}

#[test]
fn retained_cb_disjunction_and_role_updates_match_each_fresh_worker_revision() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    std::env::remove_var("KM_ELC_CERT");
    std::env::remove_var("KM_MSG_CAP");
    std::env::remove_var("KM_NOM_BUDGET");
    std::env::remove_var("KM_NOMINALS");

    // The named disjunction selects CB. The harmless consumers establish all
    // existing-symbol trigger bits used by the later insertions, so cached
    // literal ordering remains valid and the context graph can be retained.
    let mut snapshot = vec![
        clause(
            vec![concept("Choice", var("x"))],
            vec![concept("Left", var("x")), concept("Right", var("x"))],
        ),
        clause(
            vec![concept("Left", var("x"))],
            vec![concept("LeftSeen", var("x"))],
        ),
        clause(
            vec![concept("Right", var("x"))],
            vec![concept("RightSeen", var("x"))],
        ),
        clause(
            vec![role("R", var("x"), var("y"))],
            vec![concept("HasR", var("x"))],
        ),
        clause(
            vec![concept("Source", var("x"))],
            vec![role("R", var("x"), fun("f"))],
        ),
        clause(
            vec![concept("Source", var("x"))],
            vec![concept("Left", fun("f"))],
        ),
    ];
    let mut session = IncrementalClassifier::new(snapshot.clone()).expect("initial CB state");
    assert_eq!(session.backend(), IncrementalBackend::Cb);
    assert_fresh_cb(&session, &snapshot, false);

    let force_common = vec![
        clause(
            vec![concept("Left", var("x"))],
            vec![concept("Common", var("x"))],
        ),
        clause(
            vec![concept("Right", var("x"))],
            vec![concept("Common", var("x"))],
        ),
    ];
    let update = session
        .add_clauses(force_common.clone())
        .expect("retained disjunctive insertion");
    snapshot.extend(force_common);
    assert_eq!(update.strategy, ChangeStrategy::CbDelta);
    assert!(update.reused_fixpoint);
    assert!(update.reused_subsumptions > 0);
    assert_eq!(session.is_subsumed_by("Choice", "Common"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);

    // A rejected revision after a real CB delta must not perturb the retained
    // engine, its public answer, revision, or id allocator. Compare serialized
    // bytes (not only map equality), then continue with another old-symbol
    // delta to prove the same live graph remains usable.
    let before_bytes = serde_json::to_vec(&session.result()).unwrap();
    let before_revision = session.revision();
    let before_ids = session.clause_ids();
    let unsupported = clause(
        Vec::new(),
        vec![concept(
            "UnsupportedAfterDelta",
            JTerm::Aux {
                root: "r".to_string(),
                label: Vec::new(),
            },
        )],
    );
    assert_eq!(
        session.add_clauses(vec![unsupported]),
        Err(IncrementalReasoningError::UnsupportedClauses { dropped: 1 })
    );
    assert_eq!(session.revision(), before_revision);
    assert_eq!(session.clause_ids(), before_ids);
    assert_eq!(serde_json::to_vec(&session.result()).unwrap(), before_bytes);
    assert_fresh_cb(&session, &snapshot, false);

    // Force a resumed candidate to hit the inter-context message backstop.
    // The retained fork and the subsequent fresh fallback both decline; the
    // original engine must remain byte-identical and continue working after
    // the cap is removed.
    let bounded_delta = vec![
        clause(
            vec![concept("Source", var("x"))],
            vec![concept("BoundedFiller", fun("f"))],
        ),
        clause(
            vec![concept("BoundedFiller", var("x"))],
            vec![concept("BoundedSeen", var("x"))],
        ),
    ];
    std::env::set_var("KM_MSG_CAP", "0");
    assert_eq!(
        session.add_clauses(bounded_delta),
        Err(IncrementalReasoningError::IncompleteFixpoint)
    );
    std::env::remove_var("KM_MSG_CAP");
    assert_eq!(session.revision(), before_revision);
    assert_eq!(session.clause_ids(), before_ids);
    assert_eq!(serde_json::to_vec(&session.result()).unwrap(), before_bytes);
    assert_fresh_cb(&session, &snapshot, false);

    let role_delta = vec![
        clause(
            vec![concept("Left", var("x"))],
            vec![concept("Filler", var("x"))],
        ),
        clause(
            vec![role("R", var("x"), var("y")), concept("Filler", var("y"))],
            vec![concept("Reached", var("x"))],
        ),
    ];
    let update = session
        .add_clauses(role_delta.clone())
        .expect("retained Succ/Pred insertion");
    snapshot.extend(role_delta);
    assert_eq!(update.strategy, ChangeStrategy::CbDelta);
    assert!(update.reused_fixpoint);
    assert_eq!(session.is_subsumed_by("Source", "Reached"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);

    // This is the normalised recognition/consumer shape emitted for a chain
    // R o S <= T: recognise an S edge at the neighbour, then consume that
    // internal reachability concept across the existing R edge.
    let role_chain_delta = vec![
        clause(
            vec![concept("Left", var("x"))],
            vec![role("S", var("x"), fun("g"))],
        ),
        clause(
            vec![role("S", var("x"), var("y"))],
            vec![concept("__chain__S__", var("x"))],
        ),
        clause(
            vec![
                role("R", var("x"), var("y")),
                concept("__chain__S__", var("y")),
            ],
            vec![concept("ChainReached", var("x"))],
        ),
    ];
    let update = session
        .add_clauses(role_chain_delta.clone())
        .expect("retained normalised role-chain insertion");
    snapshot.extend(role_chain_delta);
    assert_eq!(update.strategy, ChangeStrategy::CbDelta);
    assert_eq!(session.is_subsumed_by("Source", "ChainReached"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);

    let fresh_successor = vec![
        clause(
            vec![concept("Source", var("x"))],
            vec![role("R2", var("x"), fun("h"))],
        ),
        clause(
            vec![concept("Source", var("x"))],
            vec![concept("Filler2", fun("h"))],
        ),
        clause(
            vec![role("R2", var("x"), var("y")), concept("Filler2", var("y"))],
            vec![concept("Reached2", var("x"))],
        ),
    ];
    let update = session
        .add_clauses(fresh_successor.clone())
        .expect("retained new-symbol/new-successor insertion");
    snapshot.extend(fresh_successor);
    assert_eq!(update.strategy, ChangeStrategy::CbDelta);
    assert_eq!(session.is_subsumed_by("Source", "Reached2"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);

    let global_fact = clause(Vec::new(), vec![concept("Global", var("x"))]);
    let update = session
        .add_clauses(vec![global_fact.clone()])
        .expect("insertion of a clause about every element");
    snapshot.push(global_fact);
    assert_eq!(update.strategy, ChangeStrategy::ExactRebuild);
    assert_eq!(session.is_subsumed_by("Source", "Global"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);
}

/// A retained insertion that adds the first backward-role clause would turn on
/// r-Succ in a fresh engine. The retained graph was saturated without r-Succ,
/// so the session must rebuild: otherwise the successor of a `B` context never
/// sees its parent's `D(y)` and `B <= Q3` is lost (Q3 == exists t.(exists
/// inverse(t).D), TOP <= D, B <= exists t.C).
#[test]
fn retained_cb_insertion_that_enables_r_succ_rebuilds() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    std::env::remove_var("KM_ELC_CERT");
    std::env::remove_var("KM_MSG_CAP");
    std::env::remove_var("KM_NOM_BUDGET");
    std::env::remove_var("KM_NOMINALS");
    std::env::remove_var("KM_RSUCC");

    let mut snapshot = vec![
        clause(Vec::new(), vec![concept("D", var("x"))]),
        clause(vec![concept("B", var("x"))], vec![role("t", var("x"), fun("f_b"))]),
        clause(vec![concept("B", var("x"))], vec![concept("C", fun("f_b"))]),
        clause(
            vec![role("t", var("x"), var("y")), concept("C", var("y"))],
            vec![concept("E", var("x"))],
        ),
        clause(
            vec![concept("A", var("x"))],
            vec![concept("B", var("x")), concept("C", var("x"))],
        ),
    ];
    let mut session = IncrementalClassifier::new(snapshot.clone()).expect("CB snapshot");
    assert_eq!(session.backend(), IncrementalBackend::Cb);
    assert_fresh_cb(&session, &snapshot, false);
    assert_eq!(session.is_subsumed_by("B", "Q3"), Some(false));

    let additions = vec![
        clause(vec![role("t", var("x"), var("y"))], vec![role("inv_t", var("y"), var("x"))]),
        clause(vec![role("inv_t", var("x"), var("y"))], vec![role("t", var("y"), var("x"))]),
        clause(
            vec![role("inv_t", var("x"), var("y")), concept("D", var("y"))],
            vec![concept("P", var("x"))],
        ),
        clause(
            vec![role("t", var("x"), var("y")), concept("P", var("y"))],
            vec![concept("Q3", var("x"))],
        ),
    ];
    let update = session.add_clauses(additions.clone()).expect("CB addition");
    snapshot.extend(additions);
    assert_eq!(update.strategy, ChangeStrategy::ExactRebuild);
    assert_eq!(session.is_subsumed_by("B", "Q3"), Some(true));
    assert_fresh_cb(&session, &snapshot, false);
}

/// A clause that holds for every element reaches the rows of components that
/// share no name with it. The component rebuild kept rows without `G`, left out
/// `G` when it rebuilt the changed component, dropped the rows that named a
/// removed `G`, and forgot that a domain with one element makes `A` empty.
#[test]
fn clauses_about_every_element_reach_every_component() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    for name in ["KM_ELC_CERT", "KM_MSG_CAP", "KM_NOM_BUDGET", "KM_NOMINALS"] {
        std::env::remove_var(name);
    }
    let x = || var("x");
    let sub = |a: &str, b: &str| clause(vec![concept(a, x())], vec![concept(b, x())]);
    let all = |names: &[&str]| {
        clause(vec![], names.iter().map(|name| concept(name, x())).collect())
    };
    let union = clause(vec![concept("K", x())], vec![concept("L", x()), concept("M", x())]);
    let one = clause(vec![], vec![equality(x(), ind("o"))]);
    let successor = [
        clause(vec![concept("A", x())], vec![role("r", x(), fun("f"))]),
        clause(vec![concept("A", x())], vec![concept("B", fun("f"))]),
        clause(vec![concept("A", x()), concept("B", x())], vec![]),
    ];
    let base = || vec![union.clone(), sub("Z", "Y")];
    let with = |extra: &[JClause]| base().into_iter().chain(extra.iter().cloned()).collect::<Vec<_>>();
    // (name, nominals, first clauses, index removed, clauses added, expected (class, superclass or none))
    let mut one_element = vec![one, sub("Z", "Y")];
    one_element.extend(successor);
    one_element.push(sub("A", "E"));
    let mut loaded_nominal = vec![clause(vec![concept("N", x())], vec![equality(x(), ind("o"))])];
    loaded_nominal.extend([sub("Z", "Y"), all(&["G"]), sub("P", "Q")]);
    let cases = [
        ("kept", false, with(&[all(&["G"]), sub("P", "Q")]), 3, vec![sub("P", "R")]),
        ("added", false, with(&[sub("P", "G")]), 2, vec![all(&["G"])]),
        ("removed", false, with(&[all(&["G"]), sub("V", "W")]), 2, vec![]),
        ("cover", false, with(&[sub("P", "Q"), sub("V", "W")]), 3, vec![all(&["P", "Q"])]),
        ("nominal", true, loaded_nominal, 3, vec![sub("P", "R")]),
        ("one element", true, one_element, 5, vec![]),
        ("local", false, with(&[sub("P", "Q")]), 2, vec![sub("P", "R")]),
    ];
    for (name, nominals, first, removed, added) in cases {
        if nominals {
            std::env::set_var("KM_NOMINALS", "1");
        } else {
            std::env::remove_var("KM_NOMINALS");
        }
        let mut session = IncrementalClassifier::new(first.clone()).expect(name);
        assert_eq!(session.backend(), IncrementalBackend::Cb, "{name}");
        let id = session.clause_ids()[removed];
        let change = session.apply_change(&[id], added.clone()).expect(name);
        let mut last = first;
        last.remove(removed);
        last.extend(added);
        assert_eq!(session.result(), classify_fresh(&last).expect(name).1, "{name}");
        // Without such a clause the component rebuild is still used.
        assert_eq!(change.strategy == ChangeStrategy::CbDelta, name == "local", "{name}");
    }

    // Pure additions: `⊤ ⊑ A` reaches an individual that only a condition names.
    std::env::set_var("KM_NOMINALS", "1");
    let not_a = clause(vec![concept("A", ind("b"))], vec![]);
    let steps = [
        (vec![not_a.clone(), union.clone()], vec![all(&["A"])]),
        (vec![not_a, sub("C", "A"), union.clone()], vec![all(&["C"])]),
        (
            vec![all(&["A"]), all(&["C"]), union],
            vec![clause(vec![concept("A", ind("b")), concept("C", ind("b"))], vec![])],
        ),
    ];
    for (index, (first, added)) in steps.into_iter().enumerate() {
        let mut session = IncrementalClassifier::new(first.clone()).unwrap();
        assert!(!session.result().inconsistent, "{index}");
        session.add_clauses(added.clone()).unwrap();
        assert!(session.result().inconsistent, "{index}");
        let last: Vec<JClause> = first.into_iter().chain(added).collect();
        assert!(classify_fresh(&last).unwrap().1.inconsistent, "{index}");
    }
    std::env::remove_var("KM_NOMINALS");
}

/// Long edit sessions of additions, removals and replacements, with clauses
/// about every element present from the start, added later or taken away again,
/// have the result of a fresh classification after every step.
#[test]
fn random_edit_sessions_match_fresh_classifications() {
    let _env = ENV_LOCK.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    std::env::set_var("KM_THREADS", "1");
    for name in ["KM_ELC_CERT", "KM_MSG_CAP", "KM_NOM_BUDGET"] {
        std::env::remove_var(name);
    }
    std::env::set_var("KM_NOMINALS", "1");
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = |bound: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state >> 33) as usize % bound
    };
    let x = || var("x");
    // An unsatisfiable class is below every class; not all of them are listed.
    let rows = |result: IncrementalResult| -> BTreeMap<String, Vec<String>> {
        let bottom = "owl:Nothing".to_string();
        let mut rows = result.subsumptions;
        for supers in rows.values_mut().filter(|supers| supers.contains(&bottom)) {
            *supers = vec![bottom.clone()];
        }
        rows
    };
    let (mut retained, mut rebuilt) = (0, 0);
    for round in 0..240 {
        // Two components with their own names; `n` picks a class of one of them.
        let mut random_clause = |unguarded: bool| {
            let part = below(2);
            let names = [["A", "B", "C", "D"], ["P", "Q", "R", "S"]][part];
            let link = ["r", "t"][part];
            let function = ["f", "g"][part];
            let mut n = || names[below(4)];
            let (a, b, c) = (n(), n(), n());
            match (unguarded, below(6)) {
                (false, 0) => clause(vec![concept(a, x())], vec![concept(b, x()), concept(c, x())]),
                (false, 1) => clause(vec![concept(a, x())], vec![role(link, x(), fun(function))]),
                (false, 2) => clause(vec![concept(a, x())], vec![concept(b, fun(function))]),
                (false, 3) => clause(vec![role(link, x(), var("y")), concept(a, var("y"))], vec![concept(b, x())]),
                (false, 4) => clause(vec![concept(a, x()), concept(b, x())], vec![]),
                (false, _) => clause(vec![concept(a, x())], vec![concept(b, x())]),
                (true, 0 | 1) => clause(vec![], vec![concept(a, x())]),
                (true, 2) => clause(vec![], vec![concept(a, x()), concept(b, x())]),
                (true, 3) => clause(vec![], vec![equality(x(), ind("o"))]),
                (true, 4) => clause(vec![concept(a, ind("o"))], vec![]),
                (true, _) => clause(vec![concept(a, x())], vec![equality(x(), ind("o"))]),
            }
        };
        let mut snapshot: Vec<JClause> = (0..8).map(|_| random_clause(false)).collect();
        // Never, from the start, or from the third step on.
        if round % 3 == 1 {
            snapshot.push(random_clause(true));
        }
        let mut session = IncrementalClassifier::new(snapshot.clone()).unwrap();
        for step in 0..8 {
            let removed = if step % 3 == 0 { None } else { Some(step * 5 % snapshot.len()) };
            let mut added = Vec::new();
            if step % 3 != 1 {
                added.push(random_clause(false));
            }
            if round % 3 == 2 && step == 2 {
                added.push(random_clause(true));
            }
            let mut ids: Vec<u64> = removed.map(|index| session.clause_ids()[index]).into_iter().collect();
            let mut gone: Vec<usize> = removed.into_iter().collect();
            if round % 3 != 0 && step == 5 {
                // The clause about every element is taken away.
                for (index, stored) in snapshot.iter().enumerate() {
                    let individual = stored.body.iter().chain(&stored.head).any(|atom| {
                        matches!(atom, JAtom::Eq { .. })
                            || matches!(atom, JAtom::Concept { term: JTerm::Ind { .. }, .. })
                    });
                    if (stored.body.is_empty() || individual) && !gone.contains(&index) {
                        ids.push(session.clause_ids()[index]);
                        gone.push(index);
                    }
                }
            }
            let change = session.apply_change(&ids, added.clone()).unwrap();
            gone.sort_unstable();
            for index in gone.into_iter().rev() {
                snapshot.remove(index);
            }
            snapshot.extend(added);
            let (backend, fresh) = classify_fresh(&snapshot).unwrap();
            assert_eq!(session.result().inconsistent, fresh.inconsistent, "round {round} step {step}");
            if !fresh.inconsistent {
                assert_eq!(rows(session.result()), rows(fresh), "round {round} step {step}");
            }
            if backend == IncrementalBackend::Cb {
                match change.strategy {
                    ChangeStrategy::CbDelta => retained += 1,
                    _ => rebuilt += 1,
                }
            }
        }
    }
    std::env::remove_var("KM_NOMINALS");
    assert!(retained > 50 && rebuilt > 50, "retained {retained}, rebuilt {rebuilt}");
}
