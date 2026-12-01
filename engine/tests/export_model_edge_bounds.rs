//! `km classify --export-model` must not panic when the harvested bridge
//! components disagree on the element list (four inputs of
//! `tests/konclude-ht-nn/gen.py` seed 1: 0127, 0138, 0144, 0186; the writer
//! used to index past the elements at `model_export.rs` `is_cell_vec`).
//! The export may decline; the classification must still be printed.
use std::path::{Path, PathBuf};
use std::process::Command;

fn fixtures() -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/export_model_edge_bounds");
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|x| x == "ofn"))
        .collect();
    paths.sort();
    assert_eq!(paths.len(), 4);
    paths
}

#[test]
fn export_model_never_panics_on_disagreeing_components() {
    for path in fixtures() {
        let out = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "export_edge_bounds_{}_{}.jsonl",
            std::process::id(),
            path.file_stem().unwrap().to_string_lossy()
        ));
        let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
        for (key, _) in std::env::vars() {
            if key.starts_with("KM_") {
                command.env_remove(key);
            }
        }
        let result = command
            .env("KM_THREADS", "1")
            .args(["classify", "--route", "ht_bridge", "--export-model"])
            .arg(&out)
            .arg(&path)
            .output()
            .expect("run km");
        assert!(
            result.status.success(),
            "{}: {}",
            path.display(),
            String::from_utf8_lossy(&result.stderr)
        );
        let text = std::fs::read_to_string(&out).unwrap();
        let _ = std::fs::remove_file(&out);
        let header: serde_json::Value =
            serde_json::from_str(text.lines().next().unwrap()).unwrap();
        assert_eq!(header["kind"], "model", "{}", path.display());
        for line in text.lines() {
            serde_json::from_str::<serde_json::Value>(line).unwrap();
        }
    }
}
