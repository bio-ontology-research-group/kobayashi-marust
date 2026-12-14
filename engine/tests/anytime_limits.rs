//! `km classify --time-limit / --memory-limit` (docs/ANYTIME.md): without a
//! limit the output is unchanged; with a generous limit it is the normal
//! answer marked complete; with a tiny limit on a hard input the run stops in
//! time, marks the answer incomplete, publishes only entailed rows, and
//! leaves no worker process behind.
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

const SMALL: &str = "Prefix(:=<http://ex.org/>)
Ontology(<http://ex.org/small>
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:C)) Declaration(Class(:D))
SubClassOf(:A :B)
SubClassOf(:B :C)
SubClassOf(:D ObjectIntersectionOf(:A ObjectComplementOf(:C)))
)
";

/// Random ontology with a told tree, an EL part and live disjunctions; the
/// generator of `n = 200, nd = 25, seed = 7` needs about 10 s on the
/// automatic route (most classes are unsatisfiable).
fn hard_ontology(n: u64, nd: u64, seed: u64) -> String {
    let mut x = seed;
    let mut next = |bound: u64| {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (x >> 33) % bound
    };
    let pick = |k: usize, next: &mut dyn FnMut(u64) -> u64| {
        let mut out: Vec<u64> = Vec::new();
        while out.len() < k {
            let v = next(n);
            if !out.contains(&v) {
                out.push(v);
            }
        }
        out
    };
    let roles = (n / 50).max(3);
    let mut o = vec![
        "Prefix(:=<http://example.org/hard#>)".to_string(),
        "Ontology(<http://example.org/hard>".to_string(),
    ];
    o.extend((0..n).map(|i| format!("Declaration(Class(:C{i}))")));
    o.extend((0..roles).map(|i| format!("Declaration(ObjectProperty(:r{i}))")));
    for i in 1..n {
        o.push(format!("SubClassOf(:C{i} :C{})", next(i)));
    }
    for _ in 0..n {
        let v = pick(2, &mut next);
        let p = next(roles);
        o.push(format!("SubClassOf(:C{} ObjectSomeValuesFrom(:r{p} :C{}))", v[0], v[1]));
        let v = pick(3, &mut next);
        let p = next(roles);
        o.push(format!(
            "SubClassOf(ObjectIntersectionOf(:C{} ObjectSomeValuesFrom(:r{p} :C{})) :C{})",
            v[0], v[1], v[2]
        ));
    }
    for _ in 0..nd {
        let v = pick(4, &mut next);
        o.push(format!("SubClassOf(:C{} ObjectUnionOf(:C{} :C{} :C{}))", v[0], v[1], v[2], v[3]));
        let v = pick(2, &mut next);
        let p = next(roles);
        o.push(format!("SubClassOf(:C{} ObjectAllValuesFrom(:r{p} :C{}))", v[0], v[1]));
        let v = pick(3, &mut next);
        o.push(format!(
            "SubClassOf(ObjectIntersectionOf(:C{} :C{}) ObjectComplementOf(:C{}))",
            v[0], v[1], v[2]
        ));
    }
    o.push(")".to_string());
    o.join("\n") + "\n"
}

fn write(name: &str, text: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("km-anytime-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(name);
    std::fs::write(&path, text).unwrap();
    path
}

fn km(args: &[&str], path: &Path, env: &[(&str, &str)]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.arg("classify").args(args).arg(path);
    for (k, v) in env {
        command.env(k, v);
    }
    command.output().expect("run km classify")
}

fn text(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

struct Lines {
    consistent: String,
    mark: Option<String>,
    subs: BTreeSet<(String, String)>,
    unsat: BTreeSet<String>,
}

fn lines(o: &Output) -> Lines {
    let mut l = Lines { consistent: String::new(), mark: None, subs: BTreeSet::new(), unsat: BTreeSet::new() };
    for line in text(o).lines() {
        if let Some(c) = line.strip_prefix("CONSISTENT ") {
            l.consistent = c.to_string();
        } else if let Some(rest) = line.strip_prefix("SUB\t") {
            let (a, b) = rest.split_once('\t').unwrap();
            l.subs.insert((a.to_string(), b.to_string()));
        } else if let Some(c) = line.strip_prefix("UNSAT\t") {
            l.unsat.insert(c.to_string());
        } else if line == "COMPLETE" || line.starts_with("INCOMPLETE\t") {
            l.mark = Some(line.to_string());
        }
    }
    l
}

/// Every row of `partial` is entailed: it is in the complete answer, or is a
/// SUB row of a class the complete answer lists as unsatisfiable.
fn assert_sound(partial: &Lines, full: &Lines) {
    if full.consistent == "0" {
        assert!(partial.consistent == "0" || partial.consistent == "?");
        return;
    }
    assert_ne!(partial.consistent, "0", "partial answer claims an inconsistency");
    assert!(
        partial.consistent == "?" || full.consistent == partial.consistent,
        "partial answer claims consistency {} against {}",
        partial.consistent,
        full.consistent
    );
    for (a, b) in &partial.subs {
        assert!(
            full.subs.contains(&(a.clone(), b.clone())) || full.unsat.contains(a),
            "unentailed SUB {a} {b}"
        );
    }
    for c in &partial.unsat {
        assert!(full.unsat.contains(c), "unentailed UNSAT {c}");
    }
}

#[test]
fn without_limits_the_output_is_unchanged() {
    let path = write("small.ofn", SMALL);
    let json = km(&[], &path, &[]);
    assert!(json.status.success());
    assert_eq!(
        text(&json),
        "{\"consistent\": true, \"subsumptions\": [[\":A\", \":B\"], [\":A\", \":C\"], [\":B\", \":C\"]], \
         \"unsatisfiable\": [\":D\"], \"dropped\": 0}\n"
    );
    let l = km(&["--lines"], &path, &[]);
    assert_eq!(text(&l), "CONSISTENT 1\nDROPPED 0\nSUB\t:A\t:B\nSUB\t:A\t:C\nSUB\t:B\t:C\nUNSAT\t:D\n");
}

#[test]
fn a_generous_limit_gives_the_normal_answer_marked_complete() {
    let path = write("small-generous.ofn", SMALL);
    let plain = text(&km(&[], &path, &[]));
    let limited = km(&["--time-limit", "120", "--memory-limit", "64"], &path, &[]);
    assert!(limited.status.success());
    let expected = plain.trim_end().strip_suffix('}').unwrap().to_string() + ", \"complete\": true}\n";
    assert_eq!(text(&limited), expected);
    let plain = text(&km(&["--lines"], &path, &[]));
    let limited = km(&["--lines"], &path, &[("KM_TIME_LIMIT", "120")]);
    let mut rows: Vec<&str> = plain.lines().collect();
    rows.insert(2, "COMPLETE");
    assert_eq!(text(&limited), rows.join("\n") + "\n");
    // the graph-edge form keeps its marker and gains the same field
    let edges = km(&["--json-edges", "--time-limit=120"], &path, &[]);
    let v: serde_json::Value = serde_json::from_slice(&edges.stdout).unwrap();
    assert_eq!(v["complete"], true);
    assert_eq!(v["subsumptions_are_graph_edges"], true);
}

#[test]
fn a_tiny_limit_on_a_hard_input_stops_in_time_with_entailed_rows_only() {
    let path = write("hard.ofn", &hard_ontology(200, 25, 7));
    let t0 = Instant::now();
    let full_out = km(&["--lines"], &path, &[]);
    let full_s = t0.elapsed().as_secs_f64();
    assert!(full_out.status.success(), "{}", String::from_utf8_lossy(&full_out.stderr));
    let full = lines(&full_out);
    for limit in [0.3f64, 1.0, 2.0] {
        if limit > full_s * 0.7 {
            continue; // this machine is fast enough to finish; nothing to test
        }
        let tag = format!("km-anytime-test-{}-{limit}", std::process::id());
        let t0 = Instant::now();
        let out = km(
            &["--lines", "--time-limit", &limit.to_string()],
            &path,
            &[("ANYTIME_TEST_TAG", &tag)],
        );
        let wall = t0.elapsed().as_secs_f64();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        assert!(wall < limit + 1.0, "limit {limit} s took {wall:.2} s");
        let partial = lines(&out);
        assert_eq!(partial.mark.as_deref(), Some("INCOMPLETE\ttime limit"));
        assert_sound(&partial, &full);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("the answer may be incomplete"), "{stderr}");
        assert_no_process_with_tag(&tag);
    }
    // JSON form of the partial answer
    if full_s > 1.0 {
        let out = km(&["--time-limit", "0.3"], &path, &[]);
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(v["complete"], false);
        assert_eq!(v["incomplete_reason"], "time limit");
        assert!(v["consistent"].is_null() || v["consistent"] == true);
    }
}

/// No process that inherited the test's tag is alive (the supervisor kills
/// its whole tree before it writes the answer).
fn assert_no_process_with_tag(tag: &str) {
    #[cfg(target_os = "linux")]
    {
        let deadline = Instant::now() + Duration::from_millis(500);
        loop {
            let mut alive = Vec::new();
            for entry in std::fs::read_dir("/proc").unwrap().flatten() {
                let Ok(pid) = entry.file_name().to_string_lossy().parse::<u32>() else { continue };
                let Ok(env) = std::fs::read(format!("/proc/{pid}/environ")) else { continue };
                let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
                let zombie = stat.rsplit_once(')').is_some_and(|(_, r)| r.trim_start().starts_with('Z'));
                if !zombie && env.split(|&b| b == 0).any(|kv| kv == format!("ANYTIME_TEST_TAG={tag}").as_bytes()) {
                    alive.push(pid);
                }
            }
            if alive.is_empty() {
                return;
            }
            assert!(Instant::now() < deadline, "processes left behind: {alive:?}");
            std::thread::sleep(Duration::from_millis(20));
        }
    }
}

#[test]
#[cfg(target_os = "linux")]
fn a_memory_limit_stops_the_run() {
    let path = write("hard-memory.ofn", &hard_ontology(200, 25, 7));
    let tag = format!("km-anytime-test-{}-memory", std::process::id());
    let t0 = Instant::now();
    // 1 MB: the supervisor alone holds more.
    let out = km(&["--lines", "--memory-limit", "0.001"], &path, &[("ANYTIME_TEST_TAG", &tag)]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(t0.elapsed() < Duration::from_secs(5));
    let partial = lines(&out);
    assert_eq!(partial.mark.as_deref(), Some("INCOMPLETE\tmemory limit"));
    assert_eq!(partial.consistent, "?");
    assert_no_process_with_tag(&tag);
    // a generous memory limit alone gives the complete answer
    let small = write("small-memory.ofn", SMALL);
    let out = km(&["--lines", "--memory-limit", "64"], &small, &[]);
    assert_eq!(lines(&out).mark.as_deref(), Some("COMPLETE"));
}

#[test]
fn limits_cannot_be_combined_with_checked_or_extended_answers() {
    let path = write("small-refused.ofn", SMALL);
    let refused: &[(&[&str], &[(&str, &str)])] = &[
        (&["--certified"], &[]),
        (&["--cbalg-checker", "/nonexistent"], &[]),
        (&["--el-front-checker=/nonexistent"], &[]),
        (&["--realize"], &[]),
        (&["--properties"], &[]),
        (&["--top"], &[]),
        (&["--export-model", "/nonexistent/model.jsonl"], &[]),
        (&[], &[("KM_LEAN_CHECKERS", "/nonexistent")]),
        (&[], &[("KM_CLASSIFICATION_CHECK", "1")]),
        (&[], &[("KM_FRONTEND_CHECK", "1")]),
    ];
    for (args, env) in refused {
        let mut a: Vec<&str> = args.to_vec();
        a.extend(["--time-limit", "10"]);
        let out = km(&a, &path, env);
        assert_eq!(out.status.code(), Some(2), "{args:?} {env:?}");
        assert!(out.stdout.is_empty(), "{args:?} {env:?}");
    }
    for bad in [["--time-limit", "0"], ["--time-limit", "-1"], ["--memory-limit", "x"]] {
        assert_eq!(km(&bad, &path, &[]).status.code(), Some(2), "{bad:?}");
    }
    assert_eq!(km(&[], &path, &[("KM_TIME_LIMIT", "soon")]).status.code(), Some(2));
}

#[test]
fn an_inconsistent_el_part_gives_the_complete_inconsistent_answer() {
    // The hard input plus an EL inconsistency: whether the normal run or the
    // EL lower bound finds it first, the answer is the complete one.
    let hard = hard_ontology(200, 25, 7);
    let text = hard.trim_end().strip_suffix(')').unwrap().to_string()
        + "Declaration(Class(:X)) Declaration(Class(:Y)) Declaration(NamedIndividual(:a))
ClassAssertion(:X :a)
SubClassOf(:X :Y)
DisjointClasses(:X :Y)
)
";
    let path = write("inconsistent.ofn", &text);
    let plain = lines(&km(&["--lines"], &path, &[]));
    assert_eq!(plain.consistent, "0");
    for limit in ["0.5", "30"] {
        let limited = lines(&km(&["--lines", "--time-limit", limit], &path, &[]));
        assert_eq!(limited.consistent, "0", "limit {limit}");
        assert_eq!(limited.mark.as_deref(), Some("COMPLETE"), "limit {limit}");
        assert_eq!(limited.unsat, plain.unsat, "limit {limit}");
        assert!(limited.subs.is_empty());
    }
}

/// A non-EL input whose classes need a two-level case split (`A ⊑ B ⊔ C`,
/// `B ⊑ X ⊔ Y`, `C ⊑ Y ⊔ Z`, `{X, Y, Z} ⊑ D`, `X ⊓ Z ⊑ ⊥`) so the `A/B/C/F ⊑ D`
/// rows are found neither by the told closure nor by the EL part, and
/// saturation leaves a substantial residue for the Konclude-port tableau's
/// verification phase (~60% of the full wall time) rather than settling nearly
/// every class before the first snapshot.
fn disjunctive_ontology(n: usize) -> String {
    let mut out = String::from("Prefix(:=<http://example.org/d#>)\nOntology(<http://example.org/d>\nDeclaration(ObjectProperty(:r))\n");
    for i in 0..n {
        for p in ["A", "B", "C", "D", "E", "F", "X", "Y", "Z"] {
            out.push_str(&format!("Declaration(Class(:{p}{i}))\n"));
        }
    }
    for i in 0..n {
        out.push_str(&format!("SubClassOf(:A{i} ObjectUnionOf(:B{i} :C{i}))\n"));
        out.push_str(&format!("SubClassOf(:B{i} ObjectUnionOf(:X{i} :Y{i}))\n"));
        out.push_str(&format!("SubClassOf(:C{i} ObjectUnionOf(:Y{i} :Z{i}))\n"));
        out.push_str(&format!("SubClassOf(:X{i} :D{i})\nSubClassOf(:Y{i} :D{i})\nSubClassOf(:Z{i} :D{i})\n"));
        for j in 1..=2 {
            out.push_str(&format!("SubClassOf(:D{i} ObjectSomeValuesFrom(:r :E{}))\n", (i * 7 + j * 13) % n));
        }
        out.push_str(&format!(
            "SubClassOf(:E{i} ObjectAllValuesFrom(:r ObjectUnionOf(:A{} :F{})))\n",
            (i + 1) % n,
            (i + 3) % n
        ));
        out.push_str(&format!("SubClassOf(:F{i} ObjectUnionOf(:B{i} :C{i}))\n"));
        out.push_str(&format!("SubClassOf(ObjectIntersectionOf(:X{i} :Z{i}) owl:Nothing)\n"));
    }
    out.push_str(")\n");
    out
}

#[test]
fn the_tableau_harvest_adds_entailed_rows_beyond_the_lower_bounds() {
    // Scale the fixture automatically on faster CPUs so the test never passes
    // by silently skipping, and fail loudly if even the largest size is too
    // fast to interrupt the verification phase.
    let mut n = 8_000usize;
    let (path, full_s, full) = loop {
        let path = write(&format!("disjunctive-{n}.ofn"), &disjunctive_ontology(n));
        let t0 = Instant::now();
        let full_out = km(&["--lines"], &path, &[]);
        let full_s = t0.elapsed().as_secs_f64();
        assert!(full_out.status.success(), "{}", String::from_utf8_lossy(&full_out.stderr));
        if full_s >= 8.0 {
            break (path, full_s, lines(&full_out));
        }
        assert!(
            n < 64_000,
            "disjunctive_ontology({n}) finished in {full_s:.2} s (< 8.0 s): \
             fixture is too fast to interrupt tableau verification; raise the scale cap rather than skipping"
        );
        n *= 2;
    };
    // The tableau publishes its rows after saturation and periodically during
    // verification; try mid-to-late fractions before reporting no harvested row.
    let mut last = String::new();
    for fraction in [0.6, 0.75, 0.85] {
        let limit = (full_s * fraction).to_string();
        let bounds = lines(&km(&["--lines", "--time-limit", &limit], &path, &[("KM_ANYTIME_STAGES", "AB")]));
        let out = km(&["--lines", "--time-limit", &limit], &path, &[]);
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        let harvested = lines(&out);
        if harvested.mark.as_deref() == Some("COMPLETE") {
            // The run finished inside this limit: nothing was cut off.
            last = format!("complete at {fraction} of the full time");
            continue;
        }
        assert_eq!(harvested.mark.as_deref(), Some("INCOMPLETE\ttime limit"), "{stderr}");
        assert_sound(&bounds, &full);
        assert_sound(&harvested, &full);
        if !stderr.contains("tableau 1") {
            // The saturation passes had not handed over their rows yet.
            last = format!("no tableau snapshot at {fraction} of the full time ({stderr})");
            continue;
        }
        // A model of the whole ABox-free input was found: consistency is known.
        assert_eq!(harvested.consistent, "1", "{stderr}");
        if harvested.subs.len() > bounds.subs.len() {
            eprintln!(
                "limit {limit} s: lower bounds {} rows, with the tableau harvest {} rows, complete {} rows",
                bounds.subs.len(),
                harvested.subs.len(),
                full.subs.len()
            );
            return;
        }
        last = format!("tableau rows {} vs lower bounds {} ({stderr})", harvested.subs.len(), bounds.subs.len());
    }
    panic!("no tableau row beyond the lower bounds at any limit: {last}");
}

/// A finished answer that leaves part of the input out (a forced route with
/// `KM_ALLOW_APPROXIMATE=1`) is not complete; without the variable the
/// route's refusal (exit 3) is passed through with nothing published.
#[test]
fn a_finished_answer_that_approximates_is_marked_incomplete() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/sorts_differential/max2_three.ofn");
    let allow = [("KM_ALLOW_APPROXIMATE", "1")];
    let out = km(&["--lines", "--route", "default", "--time-limit", "120"], &path, &allow);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let rows: Vec<String> = text(&out).lines().map(str::to_string).collect();
    assert_eq!(rows[1], "DROPPED 3");
    assert!(rows[2].starts_with("INCOMPLETE\tthe complete procedure's answer is approximate: "), "{rows:?}");
    assert!(rows[3].starts_with("APPROXIMATE\t"), "{rows:?}");
    // The rest is the normal answer unchanged.
    let plain = km(&["--lines", "--route", "default"], &path, &allow);
    let mut expected: Vec<String> = text(&plain).lines().map(str::to_string).collect();
    expected.insert(2, rows[2].clone());
    assert_eq!(rows, expected);
    let json = km(&["--route", "default", "--time-limit", "120"], &path, &allow);
    let v: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
    assert_eq!(v["complete"], false);
    assert_eq!(v["dropped"], 3);
    assert!(v["incomplete_reason"].as_str().unwrap().contains("approximate"), "{v}");
    assert!(v["approximate"].is_string());
    // Refused by the route: exit 3, its message, no answer.
    let refused = km(&["--lines", "--route", "default", "--time-limit", "120"], &path, &[]);
    assert_eq!(refused.status.code(), Some(3));
    assert!(refused.stdout.is_empty());
    assert!(String::from_utf8_lossy(&refused.stderr).contains("unsupported: route `default` drops"));
}

/// A crash of the normal procedure is named in the reason and on stderr; the
/// partial answer is published (exit 0) and is sound.
#[test]
#[cfg(target_os = "linux")]
fn a_crashed_complete_procedure_is_reported_and_the_partial_answer_published() {
    let path = write("hard-crash.ofn", &hard_ontology(200, 25, 7));
    let t0 = Instant::now();
    let full_out = km(&["--lines"], &path, &[]);
    if t0.elapsed() < Duration::from_secs(2) {
        return; // too fast to crash it on purpose in the middle
    }
    let full = lines(&full_out);
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars() {
        if key.starts_with("KM_") {
            command.env_remove(key);
        }
    }
    command.args(["classify", "--lines", "--time-limit", "120"]).arg(&path);
    command.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped());
    let supervisor = command.spawn().unwrap();
    let me = supervisor.id().to_string();
    // The child: the process whose parent is the supervisor.
    let deadline = Instant::now() + Duration::from_secs(10);
    let child = loop {
        let found = std::fs::read_dir("/proc").unwrap().flatten().find_map(|e| {
            let pid = e.file_name().to_string_lossy().parse::<i32>().ok()?;
            let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
            let ppid = stat.rsplit_once(')')?.1.split_whitespace().nth(1)?.to_string();
            (ppid == me).then_some(pid)
        });
        if let Some(pid) = found {
            break pid;
        }
        assert!(Instant::now() < deadline, "no child process");
        std::thread::sleep(Duration::from_millis(5));
    };
    std::thread::sleep(Duration::from_millis(500));
    let status = Command::new("kill").args(["-ABRT", &child.to_string()]).status().unwrap();
    assert!(status.success());
    let out = supervisor.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let partial = lines(&out);
    assert_eq!(partial.mark.as_deref(), Some("INCOMPLETE\tcomplete procedure crashed (signal 6, abort)"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("km classify: the complete procedure crashed (signal 6, abort) after"), "{stderr}");
    assert!(stderr.contains("published the partial answer instead"), "{stderr}");
    assert_sound(&partial, &full);
}

/// A `KM_*` variable outside the tolerated list (most change the clause
/// stream) disables the lower bounds and the snapshots: fail-closed.
#[test]
fn an_unknown_km_variable_disables_the_lower_bounds() {
    let path = write("hard-env.ofn", &hard_ontology(200, 25, 7));
    let t0 = Instant::now();
    let _ = km(&["--lines"], &path, &[]);
    if t0.elapsed() < Duration::from_secs(1) {
        return;
    }
    let out = km(&["--lines", "--time-limit", "0.5"], &path, &[("KM_NO_PRUNE", "1")]);
    assert!(out.status.success());
    let partial = lines(&out);
    assert_eq!(partial.mark.as_deref(), Some("INCOMPLETE\ttime limit"));
    assert!(partial.subs.is_empty() && partial.unsat.is_empty());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("no lower bound: KM_NO_PRUNE set"), "{stderr}");
}

/// Round-3 MINOR-3: `anytime_limits` directly covers inert-role ABox probe
/// ontologies (consistent partial lower bounds + EL-subset probe clash
/// detection) so it independently kills M2, M10, and M11 without relying on
/// `review_a40_regressions`.
#[test]
fn inert_role_abox_probes_preserve_lower_bounds_and_detect_clashes() {
    let n = 1_500usize;
    let build = |inconsistent: bool| {
        let mut s = String::from(
            "Prefix(:=<http://example.org/anytime-inert#>)\n\
             Prefix(owl:=<http://www.w3.org/2002/07/owl#>)\n\
             Ontology(<http://example.org/anytime-inert>\n\
             Declaration(ObjectProperty(:p)) Declaration(ObjectProperty(:r))\n\
             Declaration(NamedIndividual(:a)) Declaration(NamedIndividual(:b))\n\
             SubObjectPropertyOf(:p :r)\n",
        );
        for i in 0..n {
            for c in ["A", "B", "C", "D", "X", "Y", "Z"] {
                s.push_str(&format!("Declaration(Class(:{c}{i}))\n"));
            }
        }
        for i in 0..n {
            s.push_str(&format!(
                "SubClassOf(:A{i} ObjectUnionOf(:B{i} :C{i}))\n\
                 SubClassOf(:B{i} ObjectUnionOf(:X{i} :Y{i}))\n\
                 SubClassOf(:C{i} ObjectUnionOf(:Y{i} :Z{i}))\n\
                 SubClassOf(:X{i} :D{i})\nSubClassOf(:Y{i} :D{i})\nSubClassOf(:Z{i} :D{i})\n\
                 SubClassOf(:D{i} ObjectSomeValuesFrom(:p :A{}))\n\
                 SubClassOf(:D{i} ObjectAllValuesFrom(:p ObjectUnionOf(:B{} :C{})))\n\
                 SubClassOf(ObjectIntersectionOf(:X{i} :Z{i}) owl:Nothing)\n",
                (i * 17 + 5) % n,
                (i + 1) % n,
                (i + 3) % n,
            ));
        }
        if inconsistent {
            s.push_str("ClassAssertion(:X0 :a)\nClassAssertion(:Z0 :a)\n");
        } else {
            s.push_str("ClassAssertion(:A0 :a)\n");
        }
        s.push_str("ObjectPropertyAssertion(:r :a :b)\nDifferentIndividuals(:a :b)\n)\n");
        s
    };

    let cons_path = write("inert-probe-cons.ofn", &build(false));
    for stages in ["A", "AB", "ABCT"] {
        let out = km(&["--lines", "--time-limit", "1.0"], &cons_path, &[("KM_ANYTIME_STAGES", stages)]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "stages={stages} stderr={stderr}");
        assert!(
            !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
            "probe leak under anytime stages={stages}"
        );
        let l = lines(&out);
        assert!(
            l.subs.len() >= 3 * n,
            "anytime stages={stages} lost told lower bound on inert-role probe ontology (got {} < {}): {stderr}",
            l.subs.len(),
            3 * n
        );
        if l.mark.as_deref() == Some("COMPLETE") {
            assert_eq!(l.consistent, "1", "stages={stages}: {stderr}");
        } else {
            assert_eq!(l.consistent, "?", "partial ABox answer must not claim consistency: {stderr}");
        }
    }

    let incons_path = write("inert-probe-incons.ofn", &build(true));
    for stages in ["AB", "ABCT"] {
        let out = km(&["--lines", "--time-limit", "1.5"], &incons_path, &[("KM_ANYTIME_STAGES", stages)]);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "inconsistent stages={stages} stderr={stderr}");
        assert!(
            !stdout.contains("__km_abox_probe_") && !stderr.contains("__km_abox_probe_"),
            "probe leak on inconsistent anytime stages={stages}"
        );
        let l = lines(&out);
        assert_eq!(l.consistent, "0", "inconsistent inert-role probe ontology must return CONSISTENT 0 (stages={stages}): {stderr}");
        assert_eq!(l.mark.as_deref(), Some("COMPLETE"), "EL probe clash must finish COMPLETE (stages={stages}): {stderr}");
    }
}
