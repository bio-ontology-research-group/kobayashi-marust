//! Small ontologies as clauses, with answers worked out by hand.
use super::{classify, Limits, NOTHING};
use crate::json_io::{JAtom, JClause, JTerm};
use std::time::{Duration, Instant};

fn term(s: &str) -> JTerm {
    match s.strip_suffix("(x)") {
        Some(f) => JTerm::Fun { function: f.into(), arg: Box::new(JTerm::Var { name: "x".into() }) },
        None => JTerm::Var { name: s.into() },
    }
}
/// `A x`, `r x y`, `= y z`.
fn atom(s: &str) -> JAtom {
    let p: Vec<&str> = s.split_whitespace().collect();
    match p[..] {
        ["=", a, b] => JAtom::Eq { left: term(a), right: term(b) },
        [c, a] => JAtom::Concept { concept: c.into(), term: term(a) },
        [r, a, b] => JAtom::Role { role: r.into(), source: term(a), target: term(b) },
        _ => panic!("atom {s}"),
    }
}
fn clauses(text: &str) -> Vec<JClause> {
    let side = |s: &str, sep: char| s.split(sep).map(str::trim).filter(|a| !a.is_empty()).map(atom).collect();
    text.lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| {
            let (b, h) = l.split_once("->").unwrap();
            JClause { body: side(b, '&'), head: side(h, '|') }
        })
        .collect()
}
/// Every test asks twice: with model runs in forked copies of the process
/// (the copy only computes and writes to a pipe, which is safe next to other
/// test threads), and with model runs in place and the proved state in a file,
/// as on a system without `fork`. Both must say the same.
fn answer(text: &str) -> Result<Vec<String>, String> {
    static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let number = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let file = std::env::temp_dir().join(format!("km-horn-contexts-test-{}-{number}.state", std::process::id()));
    let ask = |state: Option<std::path::PathBuf>| {
        let limits = Limits { until: Instant::now() + Duration::from_secs(60), bytes: u64::MAX, state };
        let rows = classify(&clauses(text), &["Z".into()], limits)?;
        Ok(rows.into_iter().map(|(c, s)| format!("{c}: {}", s.join(" "))).filter(|l| l != "Z: ").collect())
    };
    let in_place: Result<Vec<String>, String> = ask(Some(file.clone()));
    let name = file.file_name().unwrap().to_string_lossy().into_owned();
    let left = std::fs::read_dir(std::env::temp_dir()).unwrap().flatten();
    let left: Vec<_> = left.map(|e| e.file_name()).filter(|n| n.to_string_lossy().starts_with(&name)).collect();
    assert!(left.is_empty(), "the state file is removed after the model runs: {left:?}");
    #[cfg(unix)]
    assert_eq!(ask(None), in_place, "model runs in forked copies and in place disagree");
    in_place
}
#[test]
fn horn_part() {
    // A < ex r.B, B < C, ex r.C < D; E < ex r.top & all r.C, so E < D; F contradictory.
    let rows = answer(
        "A x -> r x f(x)
         A x -> B f(x)
         B x -> C x
         C y & r x y -> D x
         E x -> r x g(x)
         E x & r x y -> C y
         F x -> A x
         F x & D x ->",
    );
    assert_eq!(rows.unwrap(), ["A: D", "B: C", "C: ", "D: ", "E: D", &format!("F: {NOTHING}")]);
}
#[test]
fn inverse_roles_and_sub_roles() {
    // A < ex r.B, r < s, B < all s^-.C
    let rows = answer(
        "A x -> r x f(x)
         A x -> B f(x)
         r x y -> s x y
         B x & s y x -> C y",
    );
    assert_eq!(rows.unwrap(), ["A: C", "B: ", "C: "]);
}
/// A27 < ex p.A27, ex p.A27 = ex p.A26 or ex p.A4, A4 contradictory, A26 < B or C with
/// both contradictory one step down. The successor made for A26 exists, unused, from
/// an earlier case distinction, and its open disjunction must still be seen.
#[test]
fn contexts_that_come_into_use_are_checked() {
    let q = |n: u32, role: &str, fill: &str| {
        format!("Q_{n} x -> {role} x f{n}(x)\nQ_{n} x -> {fill} f{n}(x)\n{fill} y & {role} x y -> Q_{n} x\n")
    };
    let text = q(0, "p", "A27")
        + &q(16, "p", "A26")
        + &q(17, "p", "A4")
        + &q(1, "s", "D")
        + "A27 x -> Q_0 x
           Q_0 x -> Q_15 x
           Q_15 x -> Q_0 x
           Q_15 x -> Q_16 x | Q_17 x
           Q_16 x -> Q_15 x
           Q_17 x -> Q_15 x
           A26 x -> A14 x
           A14 x -> Q_21 x
           Q_21 x -> B x | C x
           B x -> Q_1 x
           C x -> Q_1 x
           A4 x -> Q_1 x
           D x ->";
    let rows = answer(&text).unwrap();
    for c in ["A27", "A26", "A14", "A4", "B", "C", "D"] {
        assert!(rows.contains(&format!("{c}: {NOTHING}")), "{c} in {rows:?}");
    }
}
/// B has two different r-successors, both in ex s.E only by recognition
/// (their s-successor is in F, and F < E), but at most one such is allowed.
#[test]
fn recognised_neighbours_are_counted() {
    let text = "B x -> r x g1(x)
        B x -> G1 g1(x)
        B x -> r x g2(x)
        B x -> G2 g2(x)
        G1 x & G2 x ->
        G1 x -> s x h1(x)
        G1 x -> F h1(x)
        G2 x -> s x h2(x)
        G2 x -> F h2(x)
        F x -> E x
        Q_1 x -> s x h3(x)
        Q_1 x -> E h3(x)
        E y & s x y -> Q_1 x
        B x & Q_1 y & Q_1 z & r x y & r x z -> = y z";
    match answer(text) {
        Ok(rows) => assert!(rows.contains(&format!("B: {NOTHING}")), "{rows:?}"),
        Err(why) => assert!(why.contains("not decided"), "{why}"),
    }
}
/// Every element is in A or C, so an element that is not in C has the superclass A.
/// A occurs in no other clause, and must be stored all the same.
#[test]
fn a_class_chosen_true_is_reported() {
    let rows = answer("-> A x | C x\nB x & C x ->\nD x -> D x").unwrap();
    assert!(rows.contains(&"B: A".to_string()) && rows.contains(&"D: ".to_string()), "{rows:?}");
}
#[test]
fn unsupported_clauses_are_refused() {
    for c in ["A x & B y -> C x", "A x -> r x y", "r x y & A x & B y & C x -> D x", "A x & r x y & r x z -> = y z | = x y"] {
        assert!(answer(c).is_err(), "{c}");
    }
    assert!(answer("Z x ->").is_err());
}

/// One class needs a case distinction; the many others are answered before a new
/// engine takes over the rest, and their rows must be there all the same.
#[test]
fn classes_left_over_are_finished_alone() {
    let mut text = String::from(
        "A x -> r x f0(x)
         A x -> B f0(x)
         B x -> C x | D x
         C x -> G x
         D x -> H x
         r x y & G y -> K x
         r x y & H y -> K x",
    );
    for i in 0..30 {
        text += &format!("\nE{i} x -> F{i} x");
    }
    let rows = answer(&text).unwrap();
    assert_eq!(rows.len(), 7 + 60, "{rows:?}");
    assert!(rows.iter().any(|r| r.starts_with("A:") && r.contains('K')), "{rows:?}");
    assert!(rows.contains(&"E7: F7".to_string()), "{rows:?}");
}

/// A has two r-successors, in B and in C, both below D, and at least two in D
/// make Q (so E). They can be the same element, also when B with two makes P.
#[test]
fn successors_that_can_be_one_are_not_counted_twice() {
    let text = "A x -> r x f(x)
        A x -> B f(x)
        A x -> r x g(x)
        A x -> C g(x)
        B x -> D x
        C x -> D x
        r x y & r x z & D y & D z -> Q_1 x | = y z
        Q_1 x -> E x
        r x y & r x z & B y & B z -> Q_2 x | = y z
        Q_2 x -> r x h(x)
        Q_2 x -> D h(x)
        Q_2 x -> F x";
    let rows = answer(text).unwrap();
    assert!(rows.contains(&"A: ".to_string()), "{rows:?}");
}
