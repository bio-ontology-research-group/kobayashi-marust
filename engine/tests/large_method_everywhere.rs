//! The method for very large ontologies on every system (docs/LARGE-ONTOLOGIES.md).
//!
//! Two things differ between systems. Linux replaces the process to hand an
//! input to the method, every other system keeps a waiting process and starts
//! a child (`orchestrate::handoff`). Unix makes a model run in a forked copy of
//! the process, Windows makes it in place and keeps the proved state in a file
//! meanwhile (`horn_contexts::snapshot`). Both second forms can be asked for on
//! Linux, so every form is tested where it can run, and the same tests run on
//! the systems that have only one of them.
//!
//! Each test compares with the answer of the ordinary route. The inputs are
//! small, so that the workflow can run them on every system: the fixtures of
//! the hand-over test and generated ontologies of the kind the method is for
//! (parts and wholes, transitive and inverse properties, disjoint classes,
//! unions, defined classes).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const HANDED: &str = "starting again with the method";
const ANSWERED: &str = "horn contexts: complete answer";
/// Printed (with `KM_TIMING`) when a model run was made in place.
const IN_PLACE: &str = "proved state read back";
const FORKS: bool = cfg!(unix);

fn km(path: &Path, env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.args(["classify", "--iris", "full", "--lenient"]).arg(path).env("KM_THREADS", "1");
    for (key, value) in env {
        command.env(key, value);
    }
    let begin = std::time::Instant::now();
    let output = command.output().unwrap();
    // With `--nocapture`: what each run took.
    println!("{:6.2} s {:?} {env:?}", begin.elapsed().as_secs_f64(), path.file_name().unwrap());
    output
}
fn answer(path: &Path, env: &[(&str, &str)]) -> Output {
    let output = km(path, env);
    assert!(output.status.success(), "{path:?} {env:?}: {}", String::from_utf8_lossy(&output.stderr));
    output
}
fn said(output: &Output, what: &str) -> usize {
    String::from_utf8_lossy(&output.stderr).matches(what).count()
}

/// A small generator of numbers: the same ontologies on every system.
struct Numbers(u64);
impl Numbers {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % n.max(1)
    }
}

/// An ontology of `n` classes in a tree, with parts, defined classes, covering
/// unions and disjoint siblings; `seed` chooses which.
fn anatomy(n: usize, seed: u64) -> String {
    let mut r = Numbers(seed);
    let mut text = String::from("Prefix(:=<http://example.org/anatomy#>)\nOntology(<http://example.org/anatomy>\n");
    for i in 0..n {
        text += &format!("Declaration(Class(:C{i}))\n");
    }
    for p in ["part_of", "has_part", "develops_from", "located_in"] {
        text += &format!("Declaration(ObjectProperty(:{p}))\n");
    }
    text += "TransitiveObjectProperty(:part_of)\nInverseObjectProperties(:part_of :has_part)\n";
    text += "SubObjectPropertyOf(ObjectPropertyChain(:located_in :part_of) :located_in)\n";
    text += "SubObjectPropertyOf(ObjectPropertyChain(:develops_from :part_of) :develops_from)\n";
    let mut parent = vec![0; n];
    for i in 1..n {
        parent[i] = r.below(i);
        text += &format!("SubClassOf(:C{i} :C{})\n", parent[i]);
    }
    for i in 1..n {
        let (a, b, c) = (r.below(n), r.below(n), r.below(n));
        match r.below(12) {
            0 | 1 | 2 => text += &format!("SubClassOf(:C{i} ObjectSomeValuesFrom(:part_of :C{a}))\n"),
            3 => text += &format!("SubClassOf(:C{i} ObjectSomeValuesFrom(:has_part :C{a}))\n"),
            4 => text += &format!("SubClassOf(:C{i} ObjectSomeValuesFrom(:develops_from :C{a}))\n"),
            5 => {
                let whole = format!("ObjectIntersectionOf(:C{a} ObjectSomeValuesFrom(:part_of :C{b}))");
                text += &format!("EquivalentClasses(:C{i} {whole})\n");
            }
            6 => text += &format!("SubClassOf(:C{i} ObjectUnionOf(:C{a} :C{b}))\n"),
            7 => text += &format!("SubClassOf(:C{i} ObjectUnionOf(:C{a} ObjectSomeValuesFrom(:located_in :C{b}) :C{c}))\n"),
            8 => text += &format!("SubClassOf(:C{i} ObjectAllValuesFrom(:has_part ObjectUnionOf(:C{a} :C{b})))\n"),
            9 if parent[i] == parent[a] && a != i && a != 0 => text += &format!("DisjointClasses(:C{i} :C{a})\n"),
            10 => text += &format!("EquivalentClasses(:C{i} ObjectUnionOf(:C{a} :C{b}))\n"),
            _ => {}
        }
    }
    // Siblings that are disjoint, and a class below two of them.
    for _ in 0..n / 12 {
        let (a, b, c) = (1 + r.below(n - 1), 1 + r.below(n - 1), 1 + r.below(n - 1));
        if a != b {
            text += &format!("DisjointClasses(:C{a} :C{b})\n");
            if r.below(3) == 0 {
                text += &format!("SubClassOf(:C{c} ObjectIntersectionOf(:C{a} ObjectSomeValuesFrom(:part_of :C{b})))\n");
            }
        }
    }
    text + ")\n"
}

const GENERATED: [(usize, u64); 6] = [(40, 1), (60, 2), (140, 4), (200, 5), (300, 6), (300, 7)];

struct Inputs {
    directory: PathBuf,
    files: Vec<PathBuf>,
}
impl Drop for Inputs {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.directory);
    }
}
/// The fixtures of the hand-over test, and generated ontologies in a directory of this test.
fn inputs(test: &str) -> Inputs {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/bridge_free_disjunct");
    let mut files: Vec<PathBuf> = std::fs::read_dir(fixtures).unwrap().map(|entry| entry.unwrap().path()).collect();
    files.sort();
    let directory = std::env::temp_dir().join(format!("km-large-method-{}-{test}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    // Sizes and seeds whose ontologies every form classifies in a few seconds.
    for (number, (classes, seed)) in GENERATED.into_iter().enumerate() {
        let file = directory.join(format!("anatomy-{number}.ofn"));
        std::fs::write(&file, anatomy(classes, seed)).unwrap();
        files.push(file);
    }
    Inputs { directory, files }
}

/// The hand-over in the form of this system, and in the form with a waiting
/// process, gives the answer of a run without it; so does the method with its
/// model runs made in place.
#[test]
fn a_hand_over_gives_the_ordinary_answer_in_every_form() {
    let inputs = inputs("handover");
    let (mut handed, mut answered, mut in_place) = ([0; 3], [0; 3], 0);
    for path in &inputs.files {
        let ordinary = answer(path, &[]);
        assert_eq!(said(&ordinary, HANDED), 0, "{path:?}");
        let test = ("KM_LARGE_HANDOFF_TEST", "1");
        let (timing, waiting, file) = (("KM_TIMING", "1"), ("KM_LARGE_HANDOFF_FORM", "launcher"), ("KM_HC_TRIAL", "file"));
        let forms: [&[(&str, &str)]; 3] = [&[test, timing], &[test, timing, waiting], &[test, timing, waiting, file, ("KM_HC_TRIAL_CHECK", "1")]];
        for (form, env) in forms.into_iter().enumerate() {
            let switched = answer(path, env);
            assert_eq!(ordinary.stdout, switched.stdout, "{path:?} {env:?}");
            assert!(said(&switched, HANDED) <= 1, "{path:?} {env:?}");
            handed[form] += said(&switched, HANDED);
            answered[form] += said(&switched, ANSWERED);
            if form == 2 {
                in_place += said(&switched, IN_PLACE);
            }
        }
    }
    println!("handed over {handed:?}, answered by the method {answered:?}, model runs in place {in_place}");
    for form in 0..3 {
        assert!(handed[form] >= 6, "form {form}: handed over on {} runs only", handed[form]);
        assert!(answered[form] >= 4, "form {form}: the method answered on {} runs only", answered[form]);
    }
    assert!(in_place >= 4, "{in_place} model runs in place only");
}

/// The method alone (`KM_HORN_CONTEXTS=only` refuses where it has no answer):
/// whatever it answers is the answer of the ordinary route, with model runs in
/// forked copies and with model runs in place.
#[test]
fn the_method_alone_answers_as_the_ordinary_route() {
    let inputs = inputs("alone");
    let (mut answers, mut in_place) = (0, 0);
    for path in &inputs.files {
        let ordinary = answer(path, &[("KM_HORN_CONTEXTS", "0")]);
        let only = ("KM_HORN_CONTEXTS", "only");
        let file: &[(&str, &str)] = &[only, ("KM_TIMING", "1"), ("KM_HC_TRIAL", "file"), ("KM_HC_TRIAL_CHECK", "1")];
        let forked: &[(&str, &str)] = &[only, ("KM_TIMING", "1")];
        for env in [file, forked] {
            if env.len() == 2 && !FORKS {
                continue;
            }
            let alone = km(path, env);
            if alone.status.success() {
                assert_eq!(ordinary.stdout, alone.stdout, "{path:?} {env:?}");
                answers += 1;
            } else {
                assert!(alone.stdout.is_empty(), "{path:?} {env:?}: an answer and a failure");
                assert_eq!(alone.status.code(), Some(3), "{path:?} {env:?}: {}", String::from_utf8_lossy(&alone.stderr));
            }
            if env.len() > 2 {
                in_place += said(&alone, IN_PLACE);
                assert_eq!(said(&alone, "is not the state written"), 0, "{path:?}");
            }
        }
    }
    println!("answers of the method alone {answers}, model runs in place {in_place}");
    assert!(answers >= 8, "the method answered {answers} times only");
    assert!(in_place >= 6, "{in_place} model runs in place only");
}

/// A model run that stops in the middle (as at a memory limit) or fails, and a
/// memory limit of nothing: the answer is still the ordinary one, or (for the
/// method alone) there is none.
#[test]
fn a_model_run_that_fails_costs_no_answer() {
    let inputs = inputs("fault");
    let mut answered_after_a_stop = 0;
    // Every second fixture and all generated ontologies: each takes fifteen runs.
    let fixtures = inputs.files.len() - GENERATED.len();
    for path in inputs.files.iter().enumerate().filter(|(i, _)| *i >= fixtures || i % 2 == 0).map(|(_, path)| path) {
        let ordinary = answer(path, &[("KM_HORN_CONTEXTS", "0")]);
        for trial in ["file", "fork"] {
            if trial == "fork" && !FORKS {
                continue;
            }
            for fault in ["1:stop", "2:stop", "1:panic"] {
                let env = [("KM_HC_TRIAL", trial), ("KM_HC_TEST_RUN", fault), ("KM_TIMING", "1")];
                let first: Vec<_> = env.iter().copied().chain([("KM_HORN_CONTEXTS", "1")]).collect();
                let with_ordinary = answer(path, &first);
                assert_eq!(ordinary.stdout, with_ordinary.stdout, "{path:?} {first:?}");
                let only: Vec<_> = env.iter().copied().chain([("KM_HORN_CONTEXTS", "only")]).collect();
                let alone = km(path, &only);
                if alone.status.success() {
                    assert_eq!(ordinary.stdout, alone.stdout, "{path:?} {only:?}");
                    answered_after_a_stop += fault.ends_with("stop") as usize;
                } else {
                    assert!(alone.stdout.is_empty(), "{path:?} {only:?}: an answer and a failure");
                }
            }
            let none = [("KM_HC_TRIAL", trial), ("KM_HORN_CONTEXTS_GB", "0"), ("KM_HORN_CONTEXTS", "1"), ("KM_TIMING", "1")];
            let limited = answer(path, &none);
            assert_eq!(ordinary.stdout, limited.stdout, "{path:?} {none:?}");
            assert_eq!(said(&limited, ANSWERED), 0, "{path:?}: an answer of the method without memory");
        }
    }
    println!("answers of the method alone after a stopped model run {answered_after_a_stop}");
    // After a run that stopped, the proved state must be whole again: the method goes on and answers.
    assert!(answered_after_a_stop >= 2, "the method went on after a stopped model run {answered_after_a_stop} times only");
}

/// Files of the proved state anywhere below `directory`.
fn state_files(directory: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in std::fs::read_dir(directory).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.is_dir() {
            found.extend(state_files(&path));
        } else if entry.file_name().to_string_lossy().contains("horn-contexts.state") {
            found.push(path);
        }
    }
    found
}

/// Printed (with `KM_TIMING`) when the state file was not what was written.
const CHANGED: &str = "its content is not what was written";

/// One bit of the state file changes while a model run is made in place, as
/// by a fault of the disk: the method notices and gives no answer, and the
/// answer of the run is the ordinary one. No state file is left behind,
/// neither then nor when the process of the method is killed in mid-run.
#[test]
fn a_damaged_state_file_costs_no_answer() {
    let inputs = inputs("damage");
    let temp = inputs.directory.join("temp");
    std::fs::create_dir_all(&temp).unwrap();
    let temp = temp.to_str().unwrap();
    let here = [("TMPDIR", temp), ("TMP", temp), ("TEMP", temp), ("KM_NO_MEMORY_RUN_DIR", "1"), ("KM_TIMING", "1")];
    let (mut noticed, mut refused_alone, mut after_a_hand_over) = (0, 0, 0);
    let fixtures = inputs.files.len() - GENERATED.len();
    for path in inputs.files.iter().enumerate().filter(|(i, _)| *i >= fixtures || i % 2 == 0).map(|(_, path)| path) {
        let ordinary = answer(path, &[("KM_HORN_CONTEXTS", "0")]);
        for fault in ["1:damage", "2:damage", "1:panic"] {
            let env: Vec<_> = here.iter().copied().chain([("KM_HC_TRIAL", "file"), ("KM_HC_TEST_RUN", fault)]).collect();
            // The method first, then the ordinary route.
            let first: Vec<_> = env.iter().copied().chain([("KM_HORN_CONTEXTS", "1")]).collect();
            let with_ordinary = answer(path, &first);
            assert_eq!(ordinary.stdout, with_ordinary.stdout, "{path:?} {first:?}");
            if said(&with_ordinary, CHANGED) > 0 {
                noticed += 1;
                assert_eq!(said(&with_ordinary, ANSWERED), 0, "{path:?} {first:?}: an answer from a damaged state");
            }
            // The method alone: no answer once the file was damaged.
            let only: Vec<_> = env.iter().copied().chain([("KM_HORN_CONTEXTS", "only")]).collect();
            let alone = km(path, &only);
            if alone.status.success() {
                assert_eq!(ordinary.stdout, alone.stdout, "{path:?} {only:?}");
                assert_eq!(said(&alone, CHANGED), 0, "{path:?} {only:?}: an answer from a damaged state");
            } else {
                assert!(alone.stdout.is_empty(), "{path:?} {only:?}: an answer and a failure");
                refused_alone += said(&alone, CHANGED).min(1);
            }
            // After a hand-over through a waiting process.
            let handed: Vec<_> =
                env.iter().copied().chain([("KM_LARGE_HANDOFF_TEST", "1"), ("KM_LARGE_HANDOFF_FORM", "launcher")]).collect();
            let switched = answer(path, &handed);
            assert_eq!(ordinary.stdout, switched.stdout, "{path:?} {handed:?}");
            after_a_hand_over += said(&switched, CHANGED).min(1);
            let left = state_files(Path::new(temp));
            assert!(left.is_empty(), "{path:?} {fault}: state files left: {left:?}");
        }
    }
    println!("damage noticed: {noticed} with the method first, {refused_alone} alone, {after_a_hand_over} after a hand-over");
    assert!(noticed >= 6 && refused_alone >= 6, "noticed {noticed} and {refused_alone} times only");
    assert!(after_a_hand_over >= 2, "noticed after a hand-over {after_a_hand_over} times only");
}

/// A model run that fails after a hand-over, in each form: the process of the
/// method ends (the program is built to abort), and the answer is the
/// ordinary one.
#[test]
fn a_model_run_that_fails_after_a_hand_over_costs_no_answer() {
    let inputs = inputs("abort");
    let (mut handed, mut answered) = ([0; 3], [0; 3]);
    for path in &inputs.files {
        let ordinary = answer(path, &[]);
        let (test, fault) = (("KM_LARGE_HANDOFF_TEST", "1"), ("KM_HC_TEST_RUN", "1:panic"));
        let (timing, waiting, file) = (("KM_TIMING", "1"), ("KM_LARGE_HANDOFF_FORM", "launcher"), ("KM_HC_TRIAL", "file"));
        let forms: [&[(&str, &str)]; 3] = [&[test, fault, timing], &[test, fault, timing, waiting], &[test, fault, timing, waiting, file]];
        for (form, env) in forms.into_iter().enumerate() {
            let switched = answer(path, env);
            assert_eq!(ordinary.stdout, switched.stdout, "{path:?} {env:?}");
            handed[form] += said(&switched, HANDED);
            answered[form] += said(&switched, ANSWERED);
        }
    }
    println!("with a failing model run: handed over {handed:?}, answered by the method {answered:?}");
    for form in 0..3 {
        assert!(handed[form] >= 6, "form {form}: handed over on {} runs only", handed[form]);
        // Where the method needs a model run it has no answer now.
        assert!(answered[form] < handed[form], "form {form}: no run lost the method's answer");
    }
}

/// The variable by which a waiting process tells its child what it is, set by
/// a caller: it changes nothing, the run answers.
#[test]
fn a_callers_variable_does_not_take_the_answer() {
    let inputs = inputs("variable");
    let mark = inputs.directory.join("large-handoff-launched");
    // As a waiting process leaves it, but not by the process that starts km.
    std::fs::write(inputs.directory.join("large-handoff-waiting"), "1").unwrap();
    let stray = inputs.directory.join("somewhere");
    let mut handed = 0;
    for path in inputs.files.iter().step_by(3) {
        let ordinary = answer(path, &[]);
        for variable in [&stray, &mark] {
            // Windows cannot tell whose child a process is: there only a name that no waiting process made is tested.
            if variable == &mark && !cfg!(unix) {
                continue;
            }
            let variable = ("KM_LARGE_HANDOFF_LAUNCHED", variable.to_str().unwrap());
            let test = ("KM_LARGE_HANDOFF_TEST", "1");
            let forms: [&[(&str, &str)]; 3] = [&[variable], &[variable, test], &[variable, test, ("KM_LARGE_HANDOFF_FORM", "launcher")]];
            for env in forms {
                let with = answer(path, env);
                assert_eq!(ordinary.stdout, with.stdout, "{path:?} {env:?}");
                assert!(!mark.exists() && !stray.exists(), "{path:?} {env:?}: the caller's file was written");
                handed += said(&with, HANDED);
            }
        }
    }
    println!("handed over with a caller's variable: {handed}");
    // Where the process is replaced, the hand-over goes on as without the variable.
    #[cfg(unix)]
    assert!(handed >= 3, "handed over on {handed} runs only");
}

/// A mark made to look like that of a waiting process, by the very process
/// that starts km, where no waiting process exists: km takes itself for a
/// first child and says that it hands over. Nobody takes that; it must not
/// wait for ever, and gives the ordinary answer.
#[test]
fn a_forged_mark_of_a_waiting_process_does_not_stop_the_answer() {
    let inputs = inputs("forged");
    std::fs::write(inputs.directory.join("large-handoff-waiting"), std::process::id().to_string()).unwrap();
    let mark = inputs.directory.join("large-handoff-launched");
    let mut went_on = 0;
    for path in &inputs.files {
        let ordinary = answer(path, &[]);
        let env = [
            ("KM_LARGE_HANDOFF_LAUNCHED", mark.to_str().unwrap()),
            ("KM_LARGE_HANDOFF_TEST", "1"),
            ("KM_LARGE_HANDOFF_FORM", "launcher"),
        ];
        let begin = std::time::Instant::now();
        let forged = answer(path, &env);
        assert_eq!(ordinary.stdout, forged.stdout, "{path:?} {env:?}");
        assert!(begin.elapsed() < std::time::Duration::from_secs(120), "{path:?}: waited {:?}", begin.elapsed());
        went_on += said(&forged, "nobody took the classification over");
        // One input that waits is enough: each costs the whole waiting time.
        if went_on >= 1 {
            break;
        }
    }
    assert!(went_on >= 1, "no run took itself for the child of a waiting process");
}

/// The waiting process cannot start the program a second time: the first
/// child goes on and gives the answer.
#[test]
fn the_first_process_goes_on_if_no_second_can_be_started() {
    const ITSELF: &str = "could not be started again";
    let inputs = inputs("restart");
    let mut itself = 0;
    for path in &inputs.files {
        let ordinary = answer(path, &[]);
        let env = [("KM_LARGE_HANDOFF_TEST", "1"), ("KM_LARGE_HANDOFF_FORM", "launcher-no-restart"), ("KM_TIMING", "1")];
        let alone = answer(path, &env);
        assert_eq!(ordinary.stdout, alone.stdout, "{path:?} {env:?}");
        assert_eq!(said(&alone, ITSELF), said(&alone, HANDED), "{path:?}");
        assert_eq!(said(&alone, ANSWERED), 0, "{path:?}");
        itself += said(&alone, ITSELF);
    }
    println!("no second start: the first process went on {itself} times");
    assert!(itself >= 6, "the first process went on {itself} times only");
}

/// Windows: what a killed run left in the temp directory is removed by the
/// next run; what belongs to a run that still lives is not.
#[cfg(windows)]
#[test]
fn run_directories_of_dead_runs_are_removed() {
    use std::os::windows::fs::OpenOptionsExt;
    let inputs = inputs("sweep");
    let temp = inputs.directory.join("temp");
    let (dead, live, young) = (temp.join("km-run-4000000-1-0"), temp.join("km-run-4000001-1-0"), temp.join("km-run-4000002-1-0"));
    for directory in [&dead, &live, &young] {
        std::fs::create_dir_all(directory).unwrap();
        std::fs::write(directory.join("km-1-0-horn-contexts.state.0123456789abcdef"), vec![7u8; 1 << 16]).unwrap();
    }
    // The owner of `dead` is gone: nobody holds its file. The owner of `live`
    // is this test. `young` has no such file yet.
    std::fs::write(dead.join(".km-lock"), "").unwrap();
    let held = std::fs::OpenOptions::new().write(true).create_new(true).share_mode(0).open(live.join(".km-lock")).unwrap();
    let temp_text = temp.to_str().unwrap();
    let output = answer(&inputs.files[0], &[("TMP", temp_text), ("TEMP", temp_text)]);
    assert!(!output.stdout.is_empty());
    let left: Vec<_> = std::fs::read_dir(&temp).unwrap().map(|entry| entry.unwrap().file_name()).collect();
    println!("left in the temp directory: {left:?}");
    assert!(!dead.exists(), "the directory of a dead run is still there: {left:?}");
    assert!(live.join(".km-lock").exists() && young.exists(), "a directory in use was removed: {left:?}");
    drop(held);
}

/// The waiting process adds nothing and takes nothing: exit code, standard
/// output and standard error are those of a run without it, also for an input
/// that is refused and for one that is inconsistent.
#[test]
fn the_waiting_process_passes_everything_through() {
    let inputs = inputs("waiting");
    let directory = &inputs.directory;
    let broken = directory.join("broken.ofn");
    std::fs::write(&broken, "Prefix(:=<http://example.org/b#>)\nOntology(<http://example.org/b>\nSubClassOf(:A\n").unwrap();
    let inconsistent = directory.join("inconsistent.ofn");
    let text = "Prefix(:=<http://example.org/i#>)\nOntology(<http://example.org/i>\nDeclaration(Class(:A))\n\
                Declaration(NamedIndividual(:a))\nClassAssertion(:A :a)\nClassAssertion(ObjectComplementOf(:A) :a)\n)\n";
    std::fs::write(&inconsistent, text).unwrap();
    let missing = directory.join("no-such-file.ofn");
    let mut codes = std::collections::BTreeSet::new();
    for path in inputs.files.iter().take(6).chain([&broken, &inconsistent, &missing]) {
        let plain = km(path, &[("KM_HORN_CONTEXTS", "0")]);
        let waiting = km(path, &[("KM_LARGE_HANDOFF_FORM", "launcher")]);
        assert_eq!(plain.status.code(), waiting.status.code(), "{path:?}");
        assert_eq!(plain.stdout, waiting.stdout, "{path:?}");
        assert_eq!(String::from_utf8_lossy(&plain.stderr), String::from_utf8_lossy(&waiting.stderr), "{path:?}");
        codes.insert(plain.status.code());
    }
    assert!(codes.len() >= 2, "one exit code only: {codes:?}");
}

/// After a hand-over by replacing the process, the new program stops the
/// workers of the old one: for that it must see its own children.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn a_process_sees_its_children() {
    let mut children: Vec<_> = (0..3).map(|_| Command::new("sleep").arg("60").spawn().unwrap()).collect();
    let seen = kobayashi_marust::orchestrate::handoff::children_of_this_process();
    for child in &mut children {
        let listed = seen.contains(&(child.id() as i32));
        let _ = child.kill();
        let _ = child.wait();
        assert!(listed, "child {} is not among {seen:?}", child.id());
    }
}

/// The memory ceilings of the ordinary route and of the method rest on two
/// readings, which every supported system must give: how much memory this
/// process holds, and how much it may use.
#[cfg(any(target_os = "linux", target_os = "macos", windows))]
#[test]
fn the_system_tells_its_memory() {
    let (before, usable) = kobayashi_marust::mem::readings();
    let (before, usable) = (before.expect("no resident size"), usable.expect("no usable memory"));
    assert!(usable >= 1 << 30 && usable < 1 << 50, "usable memory of {usable} bytes");
    assert!(before >= 1 << 20 && before < usable, "resident size of {before} bytes, usable {usable}");
    // Memory that is written to is counted.
    let block = vec![1u8; 256 << 20];
    let after = kobayashi_marust::mem::readings().0.unwrap();
    assert!(block.iter().map(|byte| *byte as usize).sum::<usize>() == 256 << 20);
    assert!(after >= before + (200 << 20), "resident size {before} before and {after} after writing 256 MiB");
}
