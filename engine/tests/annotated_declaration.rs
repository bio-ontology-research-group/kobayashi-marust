//! A class known only from an annotated declaration belongs to the answer.
//! `C0 ≡ C4` and `¬C0 ⊑ C4` make both equivalent to owl:Thing, so C2 is below
//! them whether or not its declaration carries annotations.
use std::process::Command;

#[test]
fn an_annotated_class_declaration_counts_as_a_declaration() {
    for (index, note) in [
        "",
        "Annotation(rdfs:label \"x\") ",
        "Annotation(rdfs:label \"x\") Annotation(Annotation(rdfs:label \"y\") rdfs:comment \"z\") ",
    ]
    .iter()
    .enumerate()
    {
        let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("annotated_declaration_{}_{index}.ofn", std::process::id()));
        let text = format!(
            "Prefix(:=<http://e/>)\nPrefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)\n\
             Ontology(<http://e/o>\nDeclaration(Class(:C0))\nDeclaration({note}Class(:C2))\n\
             Declaration(Class(:C4))\nEquivalentClasses(:C4 :C0)\n\
             SubClassOf(ObjectComplementOf(:C0) :C4)\n)\n"
        );
        std::fs::write(&path, text).unwrap();
        for lenient in [false, true] {
            let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
            for (key, _) in std::env::vars_os() {
                if key.to_string_lossy().starts_with("KM_") {
                    command.env_remove(key);
                }
            }
            command.args(["classify", "--lines"]);
            if lenient {
                command.arg("--lenient");
            }
            let output = command.arg(&path).output().unwrap();
            assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            let answer = String::from_utf8(output.stdout).unwrap();
            for row in ["SUB\t:C2\t:C0", "SUB\t:C2\t:C4"] {
                assert!(answer.lines().any(|line| line == row), "{note:?} lenient={lenient}: {answer}");
            }
        }
        let _ = std::fs::remove_file(&path);
    }
}
