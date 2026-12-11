//! GitHub issue 12: T. Liebig's "1b" satisfiability test did not terminate.
//!
//! `G` has three `rs1`-successors in `C`, three `rs2`-successors in `D`, three
//! `rs3`-successors in `H` and three `rs5`-successors in `E ⊓ ¬(C ⊓ D)`, all
//! of them `r`-successors, and at most four `r`-successors. Three of four
//! nodes in `C` and three in `D` leave at most two nodes outside `C ⊓ D`, so
//! `G` is unsatisfiable; with two `rs5`-successors it is satisfiable.
//!
//! The at-most rule offered every mergeable pair of successors as an
//! alternative, so one grouping of the successors was explored once per order
//! of its merges. It now decides one successor at a time.
use std::process::Command;

fn unsatisfiable(rs5_successors: u32) -> Vec<String> {
    let source = format!(
        "Prefix(:=<urn:t#>)\nOntology(<urn:t>\n\
         Declaration(Class(:C)) Declaration(Class(:D)) Declaration(Class(:E)) Declaration(Class(:G)) Declaration(Class(:H))\n\
         Declaration(ObjectProperty(:r)) Declaration(ObjectProperty(:rs1)) Declaration(ObjectProperty(:rs2))\n\
         Declaration(ObjectProperty(:rs3)) Declaration(ObjectProperty(:rs5))\n\
         SubObjectPropertyOf(:rs1 :r) SubObjectPropertyOf(:rs2 :r) SubObjectPropertyOf(:rs3 :r) SubObjectPropertyOf(:rs5 :r)\n\
         ObjectPropertyRange(:rs1 :C) ObjectPropertyRange(:rs2 :D) ObjectPropertyRange(:rs3 :H)\n\
         ObjectPropertyRange(:rs5 ObjectIntersectionOf(:E ObjectComplementOf(ObjectIntersectionOf(:C :D))))\n\
         EquivalentClasses(:G ObjectIntersectionOf(ObjectMinCardinality(3 :rs1) ObjectMinCardinality(3 :rs2)\n\
         ObjectMinCardinality(3 :rs3) ObjectMinCardinality({rs5_successors} :rs5) ObjectMaxCardinality(4 :r))))\n"
    );
    let dir = std::env::temp_dir().join(format!("km-issue12-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("case-{rs5_successors}.ofn"));
    std::fs::write(&path, &source).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_km"))
        .arg("classify")
        .arg(&path)
        .output()
        .expect("run km classification");
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let output: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(output["consistent"], true);
    assert_eq!(output["dropped"], 0);
    output["unsatisfiable"]
        .as_array()
        .unwrap()
        .iter()
        .map(|class| class.as_str().unwrap().to_string())
        .collect()
}

#[test]
fn too_many_successors_for_the_bound_are_refuted() {
    assert_eq!(unsatisfiable(3), [":G"]);
}

#[test]
fn successors_that_fit_the_bound_are_merged() {
    assert!(unsatisfiable(2).is_empty());
}
