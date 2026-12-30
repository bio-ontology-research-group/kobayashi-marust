//! Reviewer finding F4 of the 2.1.5 work, in every release up to 2.1.4: an
//! input that can be read only once (a pipe, a process substitution, a FIFO)
//! was answered as an EMPTY or cut-off ontology with exit code 0, because the
//! input is opened several times. Such an input is now refused (exit code 2),
//! in every syntax; standard input redirected from a file is that file and is
//! answered as before.
#![cfg(unix)]
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant};

const FUNCTIONAL: &str = "Prefix(:=<urn:t:>)\nOntology(<urn:t:ont>\nDeclaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C))\nSubClassOf(:A :B)\nSubClassOf(:B :C)\n)\n";
const TURTLE: &str = "<urn:t:ont> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Ontology> .\n\
<urn:t:A> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .\n\
<urn:t:B> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .\n\
<urn:t:C> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .\n\
<urn:t:A> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:t:B> .\n\
<urn:t:B> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:t:C> .\n";
const RDF_XML: &str = "<?xml version=\"1.0\"?>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\">\n\
<owl:Ontology rdf:about=\"urn:t:ont\"/>\n\
<owl:Class rdf:about=\"urn:t:A\"><rdfs:subClassOf rdf:resource=\"urn:t:B\"/></owl:Class>\n\
<owl:Class rdf:about=\"urn:t:B\"><rdfs:subClassOf rdf:resource=\"urn:t:C\"/></owl:Class>\n\
<owl:Class rdf:about=\"urn:t:C\"/>\n</rdf:RDF>\n";
const OWL_XML: &str = "<?xml version=\"1.0\"?>\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"urn:t:ont\">\n\
<Declaration><Class IRI=\"urn:t:A\"/></Declaration><Declaration><Class IRI=\"urn:t:B\"/></Declaration><Declaration><Class IRI=\"urn:t:C\"/></Declaration>\n\
<SubClassOf><Class IRI=\"urn:t:A\"/><Class IRI=\"urn:t:B\"/></SubClassOf>\n\
<SubClassOf><Class IRI=\"urn:t:B\"/><Class IRI=\"urn:t:C\"/></SubClassOf>\n</Ontology>\n";

fn file(name: &str, text: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!("km-read-once-{}-{name}", std::process::id()));
    std::fs::write(&path, text).unwrap();
    path
}

/// Run a shell line with `$KM` the program and `$F` the file; every other
/// `KM_` setting of the caller is removed.
fn shell(shell: &str, line: &str, input: &Path, settings: &[(&str, &str)]) -> Output {
    let mut command = Command::new(shell);
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command
        .args(["-c", line])
        .env("KM", env!("CARGO_BIN_EXE_km"))
        .env("F", input)
        .env("KM_THREADS", "1")
        .envs(settings.iter().copied())
        .stdin(Stdio::null())
        .output()
        .unwrap()
}

fn refused(out: &Output, what: &str) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{what}: {stderr}");
    assert!(out.stdout.is_empty(), "{what}: an answer was printed");
    assert!(stderr.contains("not a regular file"), "{what}: {stderr}");
}

#[test]
fn an_input_that_can_be_read_only_once_is_refused_in_every_syntax() {
    let bash = Path::new("/bin/bash").exists() || Path::new("/usr/bin/bash").exists();
    for (name, text) in [("a.ofn", FUNCTIONAL), ("a.ttl", TURTLE), ("a.rdf", RDF_XML), ("a.owx", OWL_XML)] {
        let path = file(name, text);
        for settings in [&[][..], &[("KM_LARGE_HANDOFF_TEST", "1")], &[("KM_LENIENT", "1")]] {
            // The file itself: three classes in a chain (A below B, A below C, B below C).
            let direct = shell("sh", "\"$KM\" classify --lines \"$F\"", &path, settings);
            assert!(direct.status.success(), "{name} {settings:?}: {}", String::from_utf8_lossy(&direct.stderr));
            let answer = String::from_utf8(direct.stdout).unwrap();
            assert_eq!(answer.lines().filter(|line| line.starts_with("SUB\t")).count(), 3, "{name}: {answer}");
            // Standard input redirected from the file is the file.
            let redirected = shell("sh", "\"$KM\" classify --lines /dev/stdin < \"$F\"", &path, settings);
            assert!(redirected.status.success(), "{name}: {}", String::from_utf8_lossy(&redirected.stderr));
            assert_eq!(String::from_utf8(redirected.stdout).unwrap(), answer, "{name} {settings:?}");
            // A pipe.
            let piped = shell("sh", "cat \"$F\" | \"$KM\" classify --lines /dev/stdin", &path, settings);
            refused(&piped, &format!("{name} through a pipe, {settings:?}"));
            if bash {
                let substituted = shell("bash", "\"$KM\" classify --lines <(cat \"$F\")", &path, settings);
                refused(&substituted, &format!("{name} through a process substitution, {settings:?}"));
            }
        }
        for command in ["classify --realize", "classify --properties", "classify --top", "classify --format functional"] {
            let piped = shell("sh", &format!("cat \"$F\" | \"$KM\" {command} /dev/stdin"), &path, &[]);
            assert_eq!(piped.status.code(), Some(2), "{command} {name}: {}", String::from_utf8_lossy(&piped.stderr));
        }
        let _ = std::fs::remove_file(&path);
    }
}

/// A FIFO nobody writes to: refused at once, where the program used to wait
/// for ever.
#[test]
fn a_fifo_is_refused_without_waiting() {
    let path = std::env::temp_dir().join(format!("km-read-once-{}-fifo.ofn", std::process::id()));
    let _ = std::fs::remove_file(&path);
    assert!(Command::new("mkfifo").arg(&path).status().unwrap().success());
    let mut child = Command::new(env!("CARGO_BIN_EXE_km"))
        .args(["classify", "--lines"])
        .arg(&path)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    loop {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        if started.elapsed() > Duration::from_secs(60) {
            let _ = child.kill();
            let _ = child.wait();
            let _ = std::fs::remove_file(&path);
            panic!("the program waits on a FIFO");
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    let out = child.wait_with_output().unwrap();
    let _ = std::fs::remove_file(&path);
    refused(&out, "a FIFO");
}
