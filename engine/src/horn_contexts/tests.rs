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
fn answer(text: &str) -> Result<Vec<String>, String> {
    let limits = Limits { until: Instant::now() + Duration::from_secs(60), bytes: u64::MAX };
    let rows = classify(&clauses(text), &["Z".into()], limits)?;
    Ok(rows.into_iter().map(|(c, s)| format!("{c}: {}", s.join(" "))).filter(|l| l != "Z: ").collect())
}
/// The model runs fork this process: the copy only computes and writes to a pipe,
/// which is safe next to other test threads.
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
#[test]
fn unsupported_clauses_are_refused() {
    for c in ["A x & B y -> C x", "A x -> r x y", "r x y & A x & B y & C x -> D x", "A x & r x y & r x z -> = y z | = x y"] {
        assert!(answer(c).is_err(), "{c}");
    }
    assert!(answer("Z x ->").is_err());
}
