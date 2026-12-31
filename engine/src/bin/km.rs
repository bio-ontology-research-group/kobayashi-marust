//! `km`: the multi-call entry point — the whole reasoner in one binary.
//!
//!   `km classify [--lines | --json-edges] <ont.ofn>`  the pure-Rust classify orchestrator
//!                                      (replacement for `owl_classify.py`)
//!   `km classify --realize[=all|direct] ...`  also report the entailed types
//!                                      (`TYPE a C`) and equalities (`SAME a b`)
//!                                      of named individuals; see docs/REALIZATION.md
//!   `km classify --properties ...`     also report the inferred object property
//!                                      hierarchy, domains and ranges; see docs/PROPERTIES.md
//!   `km explain <ont.ofn> ...`          one source-axiom justification
//!   `km ofn|elc|engine|tableau`        the worker reasoners
//!   `km incremental`                   stateful exact EL++/CB/direct-HT session
//!
//! `km classify` spawns the workers by re-invoking ITSELF with the worker
//! subcommand (`current_exe()` + `ofn`/`elc`/`engine`/`tableau`), unless a
//! `KM_*_BIN` env var overrides a worker with a standalone binary. The standalone
//! `ofn`/`elc`/`kobayashi-marust`/`tableau_cli` binaries remain as thin shims
//! over the same `cli::*` entrypoints. Either way, classifying needs no Python.

use std::path::Path;
use std::process::exit;

use kobayashi_marust::cli;

#[cfg(feature = "mimalloc")]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;
use kobayashi_marust::orchestrate::{self, Config, OrchestrateError};

fn main() {
    // E4: before any allocation of note and before any worker starts.
    kobayashi_marust::mem::disable_transparent_huge_pages();
    #[cfg(feature = "sample-profiler")]
    kobayashi_marust::sample_prof::install();
    // Before any route bundle rewrites KM_THREADS (`routing::apply_environment`).
    kobayashi_marust::routing::capture_caller_thread_budget();
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("classify") => classify_cmd(&args[2..]),
        Some("explain") => explain_cmd(&args[2..]),
        Some("check-query") => check_query_cmd(&args[2..]),
        Some("decide-query") => decide_query_cmd(&args[2..]),
        Some("finite-cover-model") => finite_cover_model_cmd(&args[2..]),
        Some("check-model") => check_model_cmd(&args[2..]),
        // worker subcommands: the orchestrator re-invokes `km <sub>` for these.
        Some("ofn") => cli::run_ofn(&args[2..]),
        Some("horn-contexts") => {
            if let Err(reason) = kobayashi_marust::horn_contexts::worker(&args[2..]) {
                eprintln!("{reason}");
                exit(3);
            }
        }
        Some("finite-check") => {
            if let Err(reason) = kobayashi_marust::horn_contexts::finite_check_command(&args[2..]) {
                eprintln!("{reason}");
                exit(3);
            }
        }
        Some("elc") => cli::run_elc(),
        Some("engine") => cli::run_engine(),
        Some("tableau") => cli::run_tableau(),
        Some("incremental") => cli::run_incremental(),
        Some("incremental-source") => cli::run_source_incremental(),
        Some("locality-probe") if args.len() == 4 => {
            let read = |p: &str| std::fs::read_to_string(p).unwrap_or_else(|e| { eprintln!("{p}: {e}"); exit(2) });
            match kobayashi_marust::source_locality::probe(&read(&args[2]), &read(&args[3])) {
                Ok(line) => println!("{line}"),
                Err(e) => { eprintln!("locality probe: {e}"); exit(1) }
            }
        }
        // Single-pass Konclude-compatible expressivity and structural stats.
        // The same profile is carried by the normal classify frontend meta, so
        // offline training and production routing cannot drift.
        Some("profile") => profile_cmd(&args[2..]),
        Some("routes") => routes_cmd(&args[2..]),
        // routing features: the structural + DL-construct vector the decision-tree
        // router consumes. `km features <ont>...` prints one JSON object per
        // ontology (NDJSON for >1) — same code path used at classify time.
        Some("features") => features_cmd(&args[2..]),
        // hidden debug subcommand: stdin {clauses, rbox?} -> TInput JSON (the
        // Phase-2 byte-identity gate vs engine/py/cb_to_ht.py)
        Some("cb_to_ht") => cb_to_ht_cmd(),
        // hidden gate subcommand: verify that lenient mode never drops any
        // logical axiom of a strict-valid ontology (counts by axiom head type).
        Some("lenient-audit") => lenient_audit_cmd(&args[2..]),
        // One line, `km <version>`, and nothing else: the Protégé plugin
        // reads it and refuses an executable of another version
        // (`KMExecutable.requireSameVersion`).
        Some("--version" | "-V" | "version") if args.len() == 2 => {
            println!("km {}", env!("CARGO_PKG_VERSION"));
        }
        _ => {
            eprintln!("usage: km classify [--lines | --json-edges] [--realize[=all|direct]] [--properties] [--top] [--route ROUTE] [--format FORMAT] [--iris source|full] [--cbalg-checker CHECKER] <ontology>");
            eprintln!("       km explain [OPTIONS] <ontology.ofn> subclass <SUB> <SUPER>");
            eprintln!("       km explain [OPTIONS] <ontology.ofn> unsatisfiable <CLASS>");
            eprintln!("       km explain [OPTIONS] <ontology.ofn> inconsistent");
            eprintln!("       km check-query SOURCE.ofn QUERY.ofn --answer true|false");
            eprintln!("       km decide-query SOURCE.ofn QUERY.ofn");
            eprintln!("       km features [--format FORMAT] <ontology> ...");
            eprintln!("       km finite-cover-model <ontology.ofn> [nonsub <A> <B> | nontype <C> <a>]");
            eprintln!("       km check-model <ontology> <export.jsonl>");
            eprintln!("       km profile [--format FORMAT] <ontology> ...");
            eprintln!("       km routes [--help]");
            eprintln!("       km --version");
            eprintln!("       km incremental   (JSONL exact EL++/CB/direct-HT session)");
            eprintln!("       km incremental-source   (JSONL complete OWL source session)");
            eprintln!("       km ofn|elc|engine|tableau   (worker subcommands)");
            exit(2);
        }
    }
}

/// Check a supplied Boolean candidate, without transforming the original source
/// or query document. Failure never produces a Boolean answer.
fn check_query_cmd(rest: &[String]) {
    let (source_path, query_path, answer) = match rest {
        [source, query, flag, answer] if flag == "--answer" && (answer == "true" || answer == "false") =>
            (source, query, answer == "true"),
        _ => {
            eprintln!("usage: km check-query SOURCE.ofn QUERY.ofn --answer true|false");
            exit(2);
        }
    };
    let read = |path: &str| std::fs::read_to_string(path).unwrap_or_else(|error| {
        eprintln!("check-query: {path}: {error}; no answer published");
        exit(2)
    });
    let source = read(source_path);
    let query = read(query_path);
    match orchestrate::query_check::verify(&source, &query, answer) {
        Ok(checked) => println!("{}", serde_json::to_string(&checked).expect("checked query serializes")),
        Err(error) => {
            eprintln!("{error}");
            exit(error.exit_code());
        }
    }
}

/// Compute one typed answer through the independent original-source decision
/// procedure. No caller-supplied Boolean or private candidate producer is used.
fn decide_query_cmd(rest: &[String]) {
    let [source_path, query_path] = rest else {
        eprintln!("usage: km decide-query SOURCE.ofn QUERY.ofn");
        exit(2);
    };
    let read = |path: &str| std::fs::read_to_string(path).unwrap_or_else(|error| {
        eprintln!("decide-query: {path}: {error}; no answer published");
        exit(2)
    });
    let source = read(source_path);
    let query = read(query_path);
    match orchestrate::query_check::decide(&source, &query) {
        Ok(checked) => println!("{}", serde_json::to_string(&checked).expect("checked decision serializes")),
        Err(error) => {
            eprintln!("{error}");
            exit(error.exit_code());
        }
    }
}

/// `km check-model ONTOLOGY EXPORT`: check a `--export-model` file against
/// the ontology (every source axiom on the exported structure). Exit 0: a
/// model; 1: not a model; 3: the check cannot decide (data values, rules,
/// blocked nodes, ...).
fn check_model_cmd(rest: &[String]) {
    let [ontology, export] = rest else {
        eprintln!("usage: km check-model <ontology> <export.jsonl>");
        exit(2);
    };
    let text = orchestrate::input::prepare(Path::new(ontology))
        .map_err(|e| e.to_string())
        .and_then(|p| std::fs::read_to_string(p.path()).map_err(|e| e.to_string()))
        .unwrap_or_else(|e| {
            eprintln!("{ontology}: {e}");
            exit(2)
        });
    let model = std::fs::read_to_string(export).unwrap_or_else(|e| {
        eprintln!("{export}: {e}");
        exit(2)
    });
    use orchestrate::model_check::Verdict;
    match orchestrate::model_check::check_export(&text, &model) {
        Verdict::Model => println!("model: every axiom of the ontology holds in the exported structure"),
        Verdict::NotModel(why) => {
            println!("not a model: {why}");
            exit(1);
        }
        Verdict::Unchecked(why) => {
            println!("cannot check: {why}");
            exit(3);
        }
    }
}

fn finite_cover_model_cmd(rest: &[String]) {
    use orchestrate::CoverQuery;
    let (path, query) = match rest {
        [path] => (path, CoverQuery::Consistent),
        [path, kind, a, b] if kind == "nonsub" => (path, CoverQuery::NonSub(a.clone(), b.clone())),
        [path, kind, c, a] if kind == "nontype" => (path, CoverQuery::NonType(c.clone(), a.clone())),
        _ => {
            eprintln!("usage: km finite-cover-model <ontology.ofn> [nonsub <full-class-IRI> <full-class-IRI> | nontype <full-class-IRI> <full-individual-IRI>]");
            exit(2);
        }
    };
    let source = std::fs::read_to_string(path).unwrap_or_else(|e| { eprintln!("{path}: {e}"); exit(2) });
    match orchestrate::find_cover_model(&source, &query) {
        Ok(Some(model)) => {
            println!("{}", serde_json::to_string(&model).expect("finite model serializes"));
            eprintln!("candidate model; verify against the original source with km-owl-finite-model-check");
        }
        Ok(None) => { eprintln!("no candidate model found; this is not a certified entailment answer"); exit(3); }
        Err(reason) => { eprintln!("finite-cover model search declined: {reason}"); exit(2); }
    }
}

fn explain_cmd(rest: &[String]) {
    strip_worker_only_environment("explain");
    // Workers watch this pid and exit when the supervisor is gone
    // (`cli::die_with_supervisor`). Set before any thread is spawned.
    std::env::set_var(cli::SUPERVISOR_PID_ENV, std::process::id().to_string());
    // E11: one run directory for every temporary file, removed on exit.
    kobayashi_marust::orchestrate::tmpfile::install_supervisor_run_dir();
    use kobayashi_marust::orchestrate::explain::{self, ExplainError, Options, Query};

    let usage = || {
        eprintln!("usage: km explain [--pretty] [--lenient] [--unknown-datatypes=strict|free] [--format FORMAT] [--route auto] [--max-axioms N] [--max-checks N] [--max-justifications N] [--max-source-bytes N] <ontology> subclass <SUB> <SUPER>");
        eprintln!("       km explain [OPTIONS] <ontology> unsatisfiable <CLASS>");
        eprintln!("       km explain [OPTIONS] <ontology> inconsistent");
    };
    // Match `km classify`: enable full lenient repair when `--lenient` / `KM_LENIENT=1`
    // is active so `explain` and `classify` share one lenient policy.
    orchestrate::request_full_repair();
    let mut pretty = false;
    let mut route: Option<String> = None;
    let mut max_axioms = explain::DEFAULT_MAX_AXIOMS;
    let mut max_checks: Option<usize> = None;
    let mut max_justifications = explain::DEFAULT_MAX_JUSTIFICATIONS;
    let mut max_source_bytes = explain::DEFAULT_MAX_SOURCE_BYTES;
    let mut positional: Vec<&str> = Vec::new();

    let parse_usize = |option: &str, value: &str| -> usize {
        match value.parse::<usize>() {
            Ok(number) => number,
            Err(_) => {
                eprintln!("{option} requires a non-negative integer, got {value:?}");
                exit(2);
            }
        }
    };
    let mut index = 0usize;
    while index < rest.len() {
        match rest[index].as_str() {
            "--pretty" => pretty = true,
            "--route"
            | "--max-axioms"
            | "--max-checks"
            | "--max-justifications"
            | "--max-source-bytes" => {
                let option = rest[index].as_str();
                index += 1;
                let Some(value) = rest.get(index) else {
                    eprintln!("{option} requires a value");
                    usage();
                    exit(2);
                };
                match option {
                    "--route" => route = Some(value.clone()),
                    "--max-axioms" => max_axioms = parse_usize(option, value),
                    "--max-checks" => max_checks = Some(parse_usize(option, value)),
                    "--max-justifications" => max_justifications = parse_usize(option, value),
                    "--max-source-bytes" => max_source_bytes = parse_usize(option, value) as u64,
                    _ => unreachable!(),
                }
            }
            value if value.starts_with("--route=") => {
                route = Some(value.strip_prefix("--route=").unwrap_or("").to_string())
            }
            value if value.starts_with("--max-axioms=") => {
                max_axioms = parse_usize("--max-axioms", value.strip_prefix("--max-axioms=").unwrap_or(""))
            }
            value if value.starts_with("--max-checks=") => {
                max_checks = Some(parse_usize(
                    "--max-checks",
                    value.strip_prefix("--max-checks=").unwrap_or(""),
                ))
            }
            value if value.starts_with("--max-justifications=") => {
                max_justifications = parse_usize(
                    "--max-justifications",
                    value.strip_prefix("--max-justifications=").unwrap_or(""),
                )
            }
            value if value.starts_with("--max-source-bytes=") => {
                max_source_bytes = parse_usize(
                    "--max-source-bytes",
                    value.strip_prefix("--max-source-bytes=").unwrap_or(""),
                ) as u64
            }
            "--format" => {
                index += 1;
                let Some(format) = rest.get(index) else {
                    eprintln!("--format requires a format name");
                    usage();
                    exit(2);
                };
                std::env::set_var("KM_INPUT_FORMAT", format);
            }
            value if value.starts_with("--format=") => {
                std::env::set_var(
                    "KM_INPUT_FORMAT",
                    value.strip_prefix("--format=").unwrap_or(""),
                );
            }
            "--unknown-datatypes=strict" => std::env::remove_var("KM_UNKNOWN_DATATYPES"),
            "--unknown-datatypes=free" => std::env::set_var("KM_UNKNOWN_DATATYPES", "free"),
            "--lenient" | "--lenient=true" | "--lenient=1" => std::env::set_var("KM_LENIENT", "1"),
            "--lenient=false" | "--lenient=0" => std::env::remove_var("KM_LENIENT"),
            value if value.starts_with("--lenient=") => {
                eprintln!("--lenient takes true or false, got {value:?}");
                exit(2);
            }
            value if value.starts_with("--unknown-datatypes") => {
                eprintln!("--unknown-datatypes takes strict or free, got {value:?}");
                exit(2);
            }
            value if value.starts_with('-') => {
                eprintln!("unknown explain option: {value}");
                usage();
                exit(2);
            }
            value => positional.push(value),
        }
        index += 1;
    }

    let query = match positional.as_slice() {
        [_, "subclass", sub_class, super_class] => Query::SubClass {
            sub_class: (*sub_class).to_string(),
            super_class: (*super_class).to_string(),
        },
        [_, "unsatisfiable", class_iri] => Query::Unsatisfiable {
            class_iri: (*class_iri).to_string(),
        },
        [_, "inconsistent"] => Query::Inconsistent,
        _ => {
            usage();
            exit(2);
        }
    };
    let ontology = Path::new(positional[0]);

    // Unlike `classify`, explanation extraction never inherits an ambient
    // KM_ROUTE. Its no-option default is unconditionally the production gate.
    let requested_route_name = route.unwrap_or_else(|| "auto".to_string());
    let requested_route = match requested_route_name.parse::<kobayashi_marust::routing::Route>() {
        Ok(route) => route,
        Err(error) => {
            eprintln!("{error}");
            exit(2);
        }
    };
    if !requested_route.is_explanation_safe() {
        eprintln!(
            "route {:?} is not an explanation-safe production oracle; use auto",
            requested_route.as_str()
        );
        exit(3);
    }
    std::env::set_var("KM_ROUTE", requested_route.as_str());
    let options = Options {
        max_axioms,
        max_checks: max_checks.unwrap_or_else(|| {
            max_axioms
                .saturating_add(2)
                .saturating_mul(max_justifications)
        }),
        max_source_bytes,
        max_justifications,
    };
    let cfg = Config::from_env();
    match explain::explain(&cfg, ontology, query, &options, requested_route) {
        Ok(report) => {
            use std::io::Write;
            let stdout = std::io::stdout();
            let mut writer = stdout.lock();
            let result = if pretty {
                serde_json::to_writer_pretty(&mut writer, &report)
            } else {
                serde_json::to_writer(&mut writer, &report)
            };
            if let Err(error) = result {
                eprintln!("explanation serialise error: {error}");
                exit(1);
            }
            let _ = writer.write_all(b"\n");
            let _ = writer.flush();
        }
        Err(error) => {
            eprintln!("explanation failed: {error}");
            match error {
                ExplainError::Classify(ref inner) => exit(inner.exit_code()),
                ExplainError::Parse(_)
                | ExplainError::Limit(_)
                | ExplainError::UnsafeRoute(_)
                | ExplainError::Verification(_) => exit(3),
                _ => exit(1),
            }
        }
    }
}

fn routes_help() {
    println!("usage: km routes [--help]");
    println!();
    println!("Prints one route per line: `auto`, `manual`, then every named procedure.");
    println!("`km classify --route ROUTE` (or KM_ROUTE=ROUTE) forces one.");
    println!("A route marked `switched off` answered only with KM's own hypertableau,");
    println!("which gave wrong \"consistent\" answers; km classify refuses it (exit 2,");
    println!("docs/OWN-HT-OFF.md).");
    println!();
    println!("auto applies the source gate that selects, for each input, a mechanism");
    println!("that represents it; where none represents part of it, classify exits 3 and");
    println!("names what would be left out. A forced route (manual or any named route)");
    println!("bypasses that gate. When the forced mechanism drops or approximates part of");
    println!("the input (ABox assertions outside nominal clausification, nominals,");
    println!("data-property assertions, unread DL-safe rules, keys, unknown axioms,");
    println!("clauses outside the worker's fragment), classify exits 3 and names the");
    println!("route and the dropped constructs instead of publishing a consistent answer.");
    println!("With KM_ALLOW_APPROXIMATE=1 it publishes that answer, marked by an");
    println!("`APPROXIMATE<TAB>reason` line (JSON key `approximate`) and a DROPPED count");
    println!("that includes every drop. Drops never make an inconsistent answer");
    println!("approximate: each one only weakens the ontology. Measurement-only routes");
    println!("can still be incomplete on input they represent (docs/ROUTING.md, \"Named");
    println!("procedures\" and \"Forced routes\").");
}

fn routes_cmd(rest: &[String]) {
    match rest.first().map(String::as_str) {
        None => {}
        Some("-h" | "--help") => {
            routes_help();
            exit(0);
        }
        Some(other) => {
            eprintln!("unknown routes option: {other}");
            exit(2);
        }
    }
    println!("auto\tgeneral source-profile policy: fragment gate, certificate and construct rules, portfolio default (classify default)");
    println!("manual\tpreserve individually supplied KM_* options (forced: fails closed on input it does not represent)");
    for route in kobayashi_marust::routing::Route::NAMED {
        if route.own_hypertableau_only() {
            println!("{}\tswitched off: KM's own hypertableau only (docs/OWN-HT-OFF.md)", route.as_str());
        } else {
            println!("{}", route.as_str());
        }
    }
}

fn profile_cmd(rest: &[String]) {
    strip_worker_only_environment("profile");
    #[derive(serde::Serialize)]
    struct ProfileRow {
        ont: String,
        status: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        el_rbox_safe: Option<bool>,
        /// Route selected from the source profile under the current automatic
        /// production policy. This is diagnostic only: `km profile` still
        /// normalizes with the stable plain frontend below.
        #[serde(skip_serializing_if = "Option::is_none")]
        selected_route: Option<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        routing_policy: Option<&'static str>,
        /// Every general-policy rule that matches, in evaluation order; the
        /// first one selects the route (contract G4 admission counts).
        #[serde(skip_serializing_if = "Option::is_none")]
        matched_rules: Option<Vec<&'static str>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        profile: Option<kobayashi_marust::frontend::profile::OntologyProfile>,
        #[serde(skip_serializing_if = "Option::is_none")]
        error: Option<String>,
    }

    let onts = parse_multi_input_args("profile", rest);
    if onts.is_empty() {
        eprintln!("usage: km profile [--format FORMAT] <ontology> ...");
        exit(2);
    }
    // Full statistics are intentionally opt-in on the normal frontend path so
    // the production classifier does not rescan its complete clause vector.
    std::env::set_var("KM_PROFILE_CLAUSES", "1");
    // Profile under the automatic request so that the source certificates and
    // the selected route are the ones `km classify` computes (routing
    // contract G3). `KM_PROFILE_MANUAL=1` restores the v1.5.3 plain-frontend
    // profile.
    if std::env::var_os("KM_PROFILE_MANUAL").is_some() {
        kobayashi_marust::routing::Route::CbPlain16.apply_environment();
        std::env::set_var("KM_ROUTE", "manual");
    } else {
        std::env::set_var("KM_ROUTE", "auto");
    }
    let cfg = Config::from_env();
    let multi = onts.len() > 1;
    let stdout = std::io::stdout();
    let mut w = stdout.lock();
    use std::io::Write;
    for ont in onts {
        let path = Path::new(ont);
        let name = path
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_else(|| ont.to_string());
        let row = match orchestrate::frontend_run::run_ofn_split(&cfg, path) {
            Ok((_clauses, meta)) => {
                let selected_route = kobayashi_marust::routing::select(&meta.profile)
                    .as_str()
                    .to_string();
                let matched_rules = kobayashi_marust::routing::general_rules(&meta.profile)
                    .into_iter()
                    .filter(|r| r.matched)
                    .map(|r| r.rule)
                    .collect();
                ProfileRow {
                    ont: name,
                    status: "ok".to_string(),
                    el_rbox_safe: Some(meta.el_rbox_safe),
                    selected_route: Some(selected_route),
                    routing_policy: Some(match kobayashi_marust::routing::routing_policy() {
                        kobayashi_marust::routing::RoutingPolicy::General => "general",
                        kobayashi_marust::routing::RoutingPolicy::V153 => "v153",
                    }),
                    matched_rules: Some(matched_rules),
                    profile: Some(meta.profile),
                    error: None,
                }
            }
            Err(e) => ProfileRow {
                ont: name,
                status: "error".to_string(),
                el_rbox_safe: None,
                selected_route: None,
                routing_policy: None,
                matched_rules: None,
                profile: None,
                error: Some(e.to_string()),
            },
        };
        if multi {
            let _ = serde_json::to_writer(&mut w, &row);
            let _ = w.write_all(b"\n");
        } else {
            let _ = serde_json::to_writer_pretty(&mut w, &row);
            let _ = w.write_all(b"\n");
        }
    }
    let _ = w.flush();
}

fn features_cmd(rest: &[String]) {
    strip_worker_only_environment("features");
    let onts = parse_multi_input_args("features", rest);
    if onts.is_empty() {
        eprintln!("usage: km features [--format FORMAT] <ontology> ...");
        exit(2);
    }
    let cfg = Config::from_env();
    let multi = onts.len() > 1;
    let stdout = std::io::stdout();
    let mut w = stdout.lock();
    use std::io::Write;
    for o in onts {
        let f = orchestrate::features::extract(&cfg, Path::new(o));
        if multi {
            // NDJSON: one compact object per line (the training-table format)
            let _ = serde_json::to_writer(&mut w, &f);
            let _ = w.write_all(b"\n");
        } else {
            let s = serde_json::to_string_pretty(&f).unwrap_or_default();
            let _ = writeln!(w, "{s}");
        }
    }
    let _ = w.flush();
}

fn parse_multi_input_args<'a>(command: &str, rest: &'a [String]) -> Vec<&'a str> {
    let mut onts = Vec::new();
    let mut index = 0;
    while index < rest.len() {
        match rest[index].as_str() {
            "--format" => {
                index += 1;
                let Some(format) = rest.get(index) else {
                    eprintln!("--format requires a format name");
                    exit(2);
                };
                std::env::set_var("KM_INPUT_FORMAT", format);
            }
            value if value.starts_with("--format=") => {
                std::env::set_var("KM_INPUT_FORMAT", value.strip_prefix("--format=").unwrap_or(""));
            }
            value if value.starts_with('-') => {
                eprintln!("unknown {command} option: {value}");
                exit(2);
            }
            value => onts.push(value),
        }
        index += 1;
    }
    onts
}

fn lenient_audit_cmd(rest: &[String]) {
    strip_worker_only_environment("lenient-audit");
    if rest.is_empty() {
        eprintln!("usage: km lenient-audit <ontology> ...");
        exit(2);
    }
    use std::io::Write;
    let stdout = std::io::stdout();
    let mut w = stdout.lock();
    let mut any_violation = false;
    for ont in rest {
        let path = Path::new(ont);
        let _synth_strict = kobayashi_marust::frontend::synthetic::enter_fresh();
        std::env::remove_var("KM_LENIENT");
        std::env::remove_var("KM_UNKNOWN_DATATYPES");
        std::env::remove_var("KM_LENIENT_FULL_REPAIR");
        std::env::remove_var("KM_LENIENT_DECLARE_MISSING");
        std::env::remove_var("KM_LENIENT_SKIP_OPT_REWRITES");
        let strict_text = match orchestrate::input::prepare(path)
            .and_then(|p| std::fs::read_to_string(p.path()).map_err(Into::into))
        {
            Ok(s) => s,
            Err(_) => {
                let _ = writeln!(
                    w,
                    "{}",
                    serde_json::json!({"ont": ont, "strict_valid": false})
                );
                continue;
            }
        };
        if kobayashi_marust::frontend::conformance::check_user_source(&strict_text).is_err() {
            let _ = writeln!(
                w,
                "{}",
                serde_json::json!({"ont": ont, "strict_valid": false})
            );
            continue;
        }
        let before = kobayashi_marust::frontend::lenient::logical_axiom_counts_by_type(&strict_text);

        let _synth_lenient = kobayashi_marust::frontend::synthetic::enter_fresh();
        let _env_guard = kobayashi_marust::routing::EnvironmentGuard::capture();
        std::env::set_var("KM_LENIENT", "1");
        std::env::set_var("KM_UNKNOWN_DATATYPES", "free");
        std::env::set_var("KM_LENIENT_FULL_REPAIR", "1");
        std::env::set_var("KM_LENIENT_SKIP_OPT_REWRITES", "1");
        let lenient_res: Result<(String, Vec<String>), String> =
            orchestrate::input::prepare(path)
                .map_err(|e| e.to_string())
                .and_then(|p| std::fs::read_to_string(p.path()).map_err(|e| e.to_string()))
                .and_then(|src| {
                    kobayashi_marust::frontend::lenient::rewrite_source(&src)
                        .map(|(cow, notes)| (cow.into_owned(), notes))
                });
        match lenient_res {
            Ok((after_text, notes)) => {
                let after = kobayashi_marust::frontend::lenient::logical_axiom_counts_by_type(&after_text);
                let mut dropped: std::collections::BTreeMap<String, usize> =
                    std::collections::BTreeMap::new();
                for (kind, &b) in &before {
                    let a = after.get(kind).copied().unwrap_or(0);
                    if a < b {
                        dropped.insert(kind.clone(), b - a);
                    }
                }
                let ignored_axiom_notes: Vec<&String> = notes
                    .iter()
                    .filter(|n| n.starts_with("ignored ") && n.contains("axiom"))
                    .collect();
                let ok = dropped.is_empty() && ignored_axiom_notes.is_empty();
                if !ok {
                    any_violation = true;
                }
                let _ = writeln!(
                    w,
                    "{}",
                    serde_json::json!({
                        "ont": ont,
                        "strict_valid": true,
                        "ok": ok,
                        "before_total": before.values().sum::<usize>(),
                        "after_total": after.values().sum::<usize>(),
                        "dropped": dropped,
                        "ignored_axiom_notes": ignored_axiom_notes,
                    })
                );
            }
            Err(err) => {
                any_violation = true;
                let _ = writeln!(
                    w,
                    "{}",
                    serde_json::json!({
                        "ont": ont,
                        "strict_valid": true,
                        "ok": false,
                        "error": err,
                    })
                );
            }
        }
    }
    let _ = w.flush();
    if any_violation {
        exit(1);
    }
}

fn cb_to_ht_cmd() {
    use kobayashi_marust::json_io::JClause;
    use std::io::Read;
    #[derive(serde::Deserialize)]
    struct CbInput {
        clauses: Vec<JClause>,
        #[serde(default)]
        rbox: Option<Vec<Vec<String>>>,
        #[serde(default)]
        cardinalities: Vec<kobayashi_marust::json_io::CardMeta>,
        #[serde(default)]
        definers: Vec<kobayashi_marust::json_io::DefinerMeta>,
        #[serde(default)]
        source_axioms: Vec<kobayashi_marust::json_io::SourceAxiomMeta>,
        #[serde(default)]
        source_axioms_complete: bool,
        #[serde(default)]
        nominal_abox: kobayashi_marust::json_io::NominalAboxMeta,
        #[serde(default)]
        rules: Vec<kobayashi_marust::json_io::JRule>,
        /// declared class names (frontend meta `named`): a declared class is
        /// always a query even when its local name looks internal (contains
        /// ':' or a Q_/__/aux_/def_ prefix)
        #[serde(default)]
        named: Vec<String>,
        #[serde(default)]
        synthetic_individuals: Vec<String>,
    }
    let mut buf = String::new();
    if std::io::stdin().read_to_string(&mut buf).is_err() {
        eprintln!("failed to read stdin");
        exit(1);
    }
    let input: CbInput = match serde_json::from_str(&buf) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("bad input JSON: {e}");
            exit(1);
        }
    };
    let named: std::collections::HashSet<String> = input.named.iter().cloned().collect();
    let mut tin = orchestrate::cb_to_ht::convert_with_synthetic_individuals(
        &input.clauses,
        input.rbox.as_deref(),
        &named,
        &input.cardinalities,
        &input.definers,
        &input.source_axioms,
        std::env::var_os("KM_NO_HT_CARD").is_none(),
        &input.rules,
        // Default ON; cb_to_ht's `rules_active` makes it inert unless the ont
        // actually carries DL-safe rules (opt out with KM_NO_HT_RULES).
        std::env::var_os("KM_NO_HT_RULES").is_none(),
        &input.synthetic_individuals,
    );
    tin.source_axioms_complete = input.source_axioms_complete || !tin.source_axioms.is_empty();
    orchestrate::cb_to_ht::install_nominal_abox(&mut tin, &input.nominal_abox);
    let stdout = std::io::stdout();
    if let Err(e) = serde_json::to_writer(stdout.lock(), &tin) {
        eprintln!("serialise error: {e}");
        exit(1);
    }
}

fn classify_help() {
    println!("usage: km classify [--lines | --json-edges] [--realize[=all|direct]] [--properties] [--top] [--route ROUTE] [--format FORMAT] [--iris source|full] [--cbalg-checker CHECKER] [--time-limit SECONDS] [--memory-limit GB] [--large] <ontology>");
    println!();
    println!("  --lines             tab-separated line output (default: JSON)");
    println!("  --time-limit SECONDS");
    println!("                      anytime mode (docs/ANYTIME.md): stop after SECONDS of wall clock and publish");
    println!("                      every entailment found so far; each published row is entailed, the answer");
    println!("                      may be incomplete (env KM_TIME_LIMIT)");
    println!("  --memory-limit GB   anytime mode: stop when the process tree holds more than GB (10^9 bytes)");
    println!("                      of resident memory (env KM_MEMORY_LIMIT). With a limit the answer is marked");
    println!("                      \"complete\": true|false (JSON) or COMPLETE / INCOMPLETE<TAB>R (lines);");
    println!("                      class taxonomy only: no checker, certified or extended-row options");
    println!("  --certified       publish the Konclude-port answer (JSON, full IRIs) only if the Lean-proved");
    println!("                      checkers accept both halves (KM_CERT_NEG_CHECKER, KM_CERT_POS_CHECKER); exit 4 otherwise");
    println!("  --json-edges        JSON whose subsumptions are graph edges (take their transitive closure)");
    println!("  --realize[=all]     also report every entailed named type of each named individual");
    println!("  --realize=direct    also report only the most specific entailed named types");
    println!("  --properties        also report the inferred object property hierarchy, domains and ranges");
    println!("  --export-model FILE after the answer, write a model of the ontology to FILE (JSON lines, docs/MODEL-EXPORT.md)");
    println!("  --export-model-budget SECONDS");
    println!("                      wall-clock budget for post-classify model verification/witness probes");
    println!("                      (default: 1x classify_time + 2 s); writes status=\"partial\" when exceeded");
    println!("  --values            also report every entailed object property assertion between named individuals");
    println!("  --different         also report every entailed pair of different named individuals");
    println!("  --data-properties   also report the data property hierarchy, empty data properties,");
    println!("                      domains and disjoint data properties (docs/PROPERTIES.md)");
    println!("  --top               also report the named classes equivalent to owl:Thing");
    println!("  --route ROUTE       force a reasoning route (see `km routes --help`); a forced");
    println!("                      route that cannot represent the input exits 3 unless");
    println!("                      KM_ALLOW_APPROXIMATE=1, which publishes an APPROXIMATE answer");
    println!("                      routes that only KM's own hypertableau answers (ht_general, ht_qo,");
    println!("                      ht_shoq, ht_card, ht_features, ht_full, card_fn, nominal_ni_tbox)");
    println!("                      are switched off and exit 2 (docs/OWN-HT-OFF.md)");
    println!("  --format FORMAT     auto, functional, owlxml, rdfxml or turtle");
    println!("  --iris source|full  entity names in every output: source (default) as the input spells them");
    println!("                      (ex:A stays ex:A); full: every name as its full IRI, expanded with the");
    println!("                      input's Prefix declarations, for every input syntax (env KM_IRIS;");
    println!("                      docs/INPUT-FORMATS.md, \"Entity names in output\")");
    println!("  --unknown-datatypes=strict|free");
    println!("                      strict (default): reject a datatype outside the OWL 2 datatype map;");
    println!("                      free: read it as a fresh datatype and its literals as opaque values");
    println!("                      (see docs/DATATYPES.md, \"Unknown datatypes\")");
    println!("  --large             use the settings for very large ontologies with property chains and disjointness,");
    println!("                      such as Uberon, from the start (docs/LARGE-ONTOLOGIES.md; env KM_LARGE=1). Without");
    println!("                      the option KM starts again with them by itself when the default settings reach their");
    println!("                      memory ceiling on a machine with about 102 GiB or more, or give up on a class test");
    println!("                      (KM_LARGE=0: never).");
    println!("                      The answer is the same; KM_HT_SATURATION_RSS_GB, KM_HT_FREE_DISJUNCT and KM_SAT_W6");
    println!("                      set by the caller are kept");
    println!("  --lenient           accept inputs OWL API and HermiT load in Protege by a source-level");
    println!("                      rewrite to valid OWL 2 DL (see docs/V1.7.0-LENIENT-INPUT.md)");
    println!();
    println!("line output (--lines):");
    println!("  CONSISTENT 0|1      ontology consistency (with a limit: CONSISTENT ? when not yet established)");
    println!("  COMPLETE            (--time-limit/--memory-limit) the answer is the complete one");
    println!("  INCOMPLETE<TAB>R    (--time-limit/--memory-limit) stopped by R (time limit, memory limit);");
    println!("                      every row is entailed, entailed rows may be missing, and a class with");
    println!("                      SUB rows may still be unsatisfiable");
    println!("  DROPPED N           clauses outside the handled fragment (N > 0: incomplete answer)");
    println!("  APPROXIMATE<TAB>R   (forced route, KM_ALLOW_APPROXIMATE=1) the answer is approximate: R");
    println!("  LENIENT<TAB>W       (--lenient) source rewrite applied before the certified pipeline: W");
    println!("  SUB<TAB>C<TAB>D     C is subsumed by D (C satisfiable; on every route)");
    println!("  UNSAT<TAB>C         C is unsatisfiable (below every class; no SUB rows of its own)");
    println!("  TYPE<TAB>a<TAB>C    (--realize) O entails C(a); owl:Thing is never listed");
    println!("  SAME<TAB>a<TAB>b    (--realize) O entails a = b, once per pair with a < b");
    println!("  TOP<TAB>C           (--top) C is equivalent to owl:Thing");
    println!("  SUBPROP<TAB>r<TAB>f (--properties) O entails r SubPropertyOf f; r named and not empty,");
    println!("                      f named or ObjectInverseOf(s); owl:topObjectProperty is never listed");
    println!("  TOPPROP<TAB>r       (--properties) r is equivalent to owl:topObjectProperty");
    println!("  BOTPROP<TAB>r       (--properties) r is equivalent to owl:bottomObjectProperty;");
    println!("                      an empty property has no SUBPROP, DOMAIN or RANGE rows");
    println!("  DOMAIN<TAB>r<TAB>C  (--properties) O entails ObjectPropertyDomain(r C); owl:Thing is never listed");
    println!("  RANGE<TAB>r<TAB>C   (--properties) O entails ObjectPropertyRange(r C); owl:Thing is never listed");
    println!("  VALUE<TAB>r<TAB>a<TAB>b (--values) O entails r(a, b), r a named object property");
    println!("  DIFFERENT<TAB>a<TAB>b (--different) O entails a != b, once per pair with a < b");
    println!("  SUBDATAPROP<TAB>p<TAB>q (--data-properties) O entails p SubDataPropertyOf q; p not empty");
    println!("  BOTDATAPROP<TAB>p   (--data-properties) data property p is empty");
    println!("  DATADOMAIN<TAB>p<TAB>C (--data-properties) O entails DataPropertyDomain(p C)");
    println!("  DISJOINTDATAPROP<TAB>p<TAB>q (--data-properties) O entails DisjointDataProperties(p q)");
    println!("  NODATADISJOINT      (--data-properties) over 64 data properties: no DISJOINTDATAPROP rows computed");
    println!("With --realize the JSON object carries the same rows under \"types\" and \"same\";");
    println!("with --properties under \"subproperties\", \"topproperties\", \"bottomproperties\",");
    println!("\"domains\" and \"ranges\" (see docs/PROPERTIES.md); with --top under \"top\".");
    println!("An inconsistent ontology reports CONSISTENT 0 and no TOP, TYPE, SAME or property rows.");
}

/// `km classify --certified ONTOLOGY`: fail-closed certified mode of the
/// Konclude-port bridge (docs/KONCLUDE-RUST-REFINEMENT.md, section 6h). The
/// answer is computed by a child `km classify --route ht_bridge --iris full`
/// that writes its finished completion graphs (`KM_HT_CERT_GRAPH`); it is
/// published only when both Lean-proved checkers accept it: the negative half
/// (`KM_CERT_NEG_CHECKER`, km-ht-model-cert-check: consistency, satisfiable
/// classes, no missing subsumption) and the positive half
/// (`KM_CERT_POS_CHECKER`, km-ht-ref-cert-check: every published subsumption
/// and unsatisfiable class entailed). Otherwise nothing is printed on stdout
/// and the exit code is 4. Work files go under `KM_CERT_WORK_DIR` (default:
/// the system temporary directory, `TMPDIR`), removed unless `KM_CERT_KEEP`.
fn certified_classify(rest: &[String]) -> ! {
    use std::process::Command;
    use std::time::Instant;
    let others: Vec<&String> = rest.iter().filter(|a| a.as_str() != "--certified").collect();
    let ontology = match others.as_slice() {
        [o] if !o.starts_with('-') => o.to_string(),
        _ => {
            eprintln!("--certified takes no other option: the certified answer is the JSON classification with full IRIs");
            exit(2);
        }
    };
    let checker = |var: &str| match std::env::var(var) {
        Ok(path) if !path.is_empty() => path,
        _ => {
            eprintln!("--certified needs {var} (path of the Lean checker executable)");
            exit(2);
        }
    };
    let (neg, pos) = (checker("KM_CERT_NEG_CHECKER"), checker("KM_CERT_POS_CHECKER"));
    let base = std::env::var_os("KM_CERT_WORK_DIR").map(std::path::PathBuf::from).unwrap_or_else(std::env::temp_dir);
    let dir = base.join(format!("km-cert-{}", std::process::id()));
    let cert = dir.join("cert");
    if let Err(e) = std::fs::create_dir_all(&cert) {
        eprintln!("--certified: cannot create {}: {e}", cert.display());
        exit(2);
    }
    let cleanup = |code: i32| -> ! {
        if std::env::var_os("KM_CERT_KEEP").is_none() {
            let _ = std::fs::remove_dir_all(&dir);
        }
        exit(code)
    };
    let exe = std::env::current_exe().unwrap_or_else(|_| "km".into());
    let t0 = Instant::now();
    let child = Command::new(&exe)
        .args(["classify", "--route", "ht_bridge", "--iris", "full", &ontology])
        .env("KM_HT_NO_SATURATION", "1")
        .env("KM_HT_CERT_GRAPH", "1")
        .env("KM_HT_CERT_DIR", &cert)
        .output();
    let t_classify = t0.elapsed().as_secs_f64();
    let answer = match child {
        Ok(out) if out.status.success() => out.stdout,
        Ok(out) => {
            eprintln!("UNCERTIFIED: the bridge gave no answer (exit {:?})", out.status.code());
            std::io::Write::write_all(&mut std::io::stderr(), &out.stderr).ok();
            cleanup(4)
        }
        Err(e) => {
            eprintln!("UNCERTIFIED: cannot run {}: {e}", exe.display());
            cleanup(4)
        }
    };
    let cl = dir.join("classification.json");
    let none = dir.join("none.jsonl");
    let list = dir.join("files.txt");
    let mut files: Vec<String> = std::fs::read_dir(&cert)
        .map(|rd| {
            rd.filter_map(|e| e.ok())
                .map(|e| e.path())
                .filter(|p| {
                    p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("fix-") || n.starts_with("gfix-"))
                })
                .map(|p| p.display().to_string())
                .collect()
        })
        .unwrap_or_default();
    files.sort();
    let written = std::fs::write(&cl, &answer).is_ok()
        && std::fs::write(&none, "{\"kind\":\"model\",\"format\":\"km-model-v1\",\"status\":\"none\"}\n").is_ok()
        && std::fs::write(&list, files.join("\n") + "\n").is_ok();
    if !written {
        eprintln!("UNCERTIFIED: cannot write the work files in {}", dir.display());
        cleanup(4)
    }
    let run = |cmd: &str, args: Vec<String>| -> (bool, f64, String) {
        let t = Instant::now();
        match Command::new(cmd).args(&args).output() {
            Ok(out) => {
                let mut msg = String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("").to_string();
                if !out.status.success() {
                    msg = String::from_utf8_lossy(&out.stderr).lines().next().unwrap_or("").to_string();
                }
                (out.status.success(), t.elapsed().as_secs_f64(), msg)
            }
            Err(e) => (false, t.elapsed().as_secs_f64(), format!("cannot run {cmd}: {e}")),
        }
    };
    let s = |p: &std::path::Path| p.display().to_string();
    // the two checkers are independent: run them at the same time
    let neg_args = vec![ontology.clone(), s(&none), s(&cl), format!("@{}", s(&list))];
    let pos_args = vec![ontology.clone(), s(&cl)];
    let ((neg_ok, t_neg, neg_msg), (pos_ok, t_pos, pos_msg)) = std::thread::scope(|sc| {
        let hn = sc.spawn(|| run(&neg, neg_args));
        let hp = sc.spawn(|| run(&pos, pos_args));
        (hn.join().unwrap_or((false, 0.0, "negative checker thread failed".into())),
         hp.join().unwrap_or((false, 0.0, "positive checker thread failed".into())))
    });
    eprintln!(
        "CERTIFIED-MODE classify={t_classify:.2}s graphs={} negative={t_neg:.2}s ({}) positive={t_pos:.2}s ({})",
        files.len(),
        if neg_ok { "accepted" } else { "rejected" },
        if pos_ok { "accepted" } else { "rejected" }
    );
    if neg_ok && pos_ok {
        std::io::Write::write_all(&mut std::io::stdout(), &answer).ok();
        cleanup(0)
    }
    eprintln!("UNCERTIFIED: negative half: {neg_msg}");
    eprintln!("UNCERTIFIED: positive half: {pos_msg}");
    cleanup(4)
}

fn classify_cmd(rest: &[String]) {
    // `--time-limit` / `--memory-limit` (docs/ANYTIME.md): a supervisor runs
    // the unchanged classification below as a child process. Without either
    // option (or its KM_TIME_LIMIT / KM_MEMORY_LIMIT form) nothing changes.
    let started = std::time::Instant::now();
    // What this process was started with, for a hand-over (`orchestrate::handoff`).
    let caller_environment: Vec<_> = std::env::vars_os().collect();
    orchestrate::handoff::clean_up_after_replacement();
    // `--large` / `KM_LARGE=1` (docs/LARGE-ONTOLOGIES.md): three environment
    // variables, set here so that every later process inherits them.
    if kobayashi_marust::routing::large_ontology_requested(rest) {
        kobayashi_marust::routing::apply_large_ontology_settings();
    }
    if !rest.iter().any(|a| a == "-h" || a == "--help") {
        match orchestrate::anytime::take_limits(rest) {
            Err(message) => {
                eprintln!("{message}");
                exit(2);
            }
            Ok((limits, args)) if limits.any() => {
                orchestrate::anytime::classify_limited(args, limits, started)
            }
            Ok(_) => {}
        }
    }
    if rest.iter().any(|a| a == "--certified") {
        certified_classify(rest);
    }
    strip_worker_only_environment("classify");
    // Run the configuration the release benchmarks measured
    // (`routing::RELEASE_DEFAULTS`); set before any worker is spawned, so the
    // workers inherit it.
    kobayashi_marust::routing::apply_release_defaults();
    // Workers watch this pid and exit when the supervisor is gone
    // (`cli::die_with_supervisor`). Set before any thread is spawned.
    std::env::set_var(cli::SUPERVISOR_PID_ENV, std::process::id().to_string());
    // E11: one run directory for every temporary file, removed on exit.
    kobayashi_marust::orchestrate::tmpfile::install_supervisor_run_dir_for(rest);
    let mut lines = false;
    let mut graph_edges = std::env::var("KM_JSON_GRAPH_EDGES").is_ok_and(|v| v == "1");
    let mut route: Option<&str> = None;
    let mut ontology: Option<&str> = None;
    let mut realize: Option<orchestrate::realize::TypeMode> = None;
    let mut properties = false;
    let mut data_properties = false;
    let mut values = false;
    let mut different = false;
    let mut top = false;
    let mut export_model: Option<String> = None;
    let mut export_model_budget: Option<f64> = None;
    let mut el_front_checker: Option<String> = None;
    let mut cbalg_checker: Option<String> = None;
    let mut iris = match orchestrate::output_names::IriMode::from_env() {
        Ok(mode) => mode,
        Err(error) => {
            eprintln!("KM_IRIS: {error}");
            exit(2);
        }
    };
    let mut index = 0;
    while index < rest.len() {
        match rest[index].as_str() {
            "-h" | "--help" => {
                classify_help();
                exit(0);
            }
            "--iris" | "--iris=source" | "--iris=full" => {
                let value = if rest[index] == "--iris" {
                    index += 1;
                    rest.get(index).map(String::as_str).unwrap_or("")
                } else {
                    rest[index].strip_prefix("--iris=").unwrap_or("")
                };
                iris = match orchestrate::output_names::IriMode::parse(value) {
                    Ok(mode) => mode,
                    Err(error) => {
                        eprintln!("{error}");
                        exit(2);
                    }
                };
            }
            value if value.starts_with("--iris=") => {
                eprintln!("--iris takes source or full, got {:?}", value.strip_prefix("--iris=").unwrap_or(""));
                exit(2);
            }
            "--lines" => lines = true,
            "--cbalg-checker" => {
                index += 1;
                match rest.get(index) {
                    Some(path) => cbalg_checker = Some(path.clone()),
                    None => {
                        eprintln!("--cbalg-checker requires the path of cbalg-cert-check");
                        exit(2);
                    }
                }
            }
            value if value.starts_with("--cbalg-checker=") => {
                cbalg_checker = Some(value.strip_prefix("--cbalg-checker=").unwrap_or("").to_string());
            }
            "--realize" | "--realize=all" => realize = Some(orchestrate::realize::TypeMode::All),
            "--realize=direct" => realize = Some(orchestrate::realize::TypeMode::Direct),
            value if value.starts_with("--realize=") => {
                eprintln!("--realize takes all or direct, got {:?}", value.strip_prefix("--realize=").unwrap_or(""));
                exit(2);
            }
            "--properties" => properties = true,
            "--data-properties" => data_properties = true,
            "--values" => values = true,
            "--different" => different = true,
            "--top" => top = true,
            "--json-edges" => graph_edges = true,
            "--export-model" => {
                index += 1;
                export_model = rest.get(index).cloned();
                if export_model.is_none() {
                    eprintln!("--export-model requires a file name");
                    exit(2);
                }
            }
            value if value.starts_with("--export-model=") => {
                export_model = Some(value.strip_prefix("--export-model=").unwrap_or("").to_string());
            }
            "--export-model-budget" => {
                index += 1;
                let Some(val) = rest.get(index) else {
                    eprintln!("--export-model-budget requires a positive number of seconds");
                    exit(2);
                };
                match val.parse::<f64>() {
                    Ok(secs) if secs.is_finite() && secs > 0.0 => export_model_budget = Some(secs),
                    _ => {
                        eprintln!("--export-model-budget requires a positive number of seconds, got {val:?}");
                        exit(2);
                    }
                }
            }
            value if value.starts_with("--export-model-budget=") => {
                let raw = value.strip_prefix("--export-model-budget=").unwrap_or("");
                match raw.parse::<f64>() {
                    Ok(secs) if secs.is_finite() && secs > 0.0 => export_model_budget = Some(secs),
                    _ => {
                        eprintln!("--export-model-budget requires a positive number of seconds, got {raw:?}");
                        exit(2);
                    }
                }
            }
            "--el-front-checker" => {
                index += 1;
                el_front_checker = rest.get(index).cloned();
                if el_front_checker.is_none() {
                    eprintln!("--el-front-checker requires the path of el-front-check");
                    exit(2);
                }
            }
            value if value.starts_with("--el-front-checker=") => {
                el_front_checker = Some(value.strip_prefix("--el-front-checker=").unwrap_or("").to_string());
            }
            "--route" => {
                index += 1;
                route = rest.get(index).map(String::as_str);
                if route.is_none() {
                    eprintln!("--route requires a route name");
                    exit(2);
                }
            }
            value if value.starts_with("--route=") => {
                route = Some(value.strip_prefix("--route=").unwrap_or(""));
            }
            "--format" => {
                index += 1;
                let Some(format) = rest.get(index) else {
                    eprintln!("--format requires a format name");
                    exit(2);
                };
                std::env::set_var("KM_INPUT_FORMAT", format);
            }
            value if value.starts_with("--format=") => {
                std::env::set_var("KM_INPUT_FORMAT", value.strip_prefix("--format=").unwrap_or(""));
            }
            // W7: datatypes outside the OWL 2 datatype map (see
            // `frontend::conformance::unknown_datatypes_free`).
            "--unknown-datatypes=strict" => std::env::remove_var("KM_UNKNOWN_DATATYPES"),
            "--unknown-datatypes=free" => std::env::set_var("KM_UNKNOWN_DATATYPES", "free"),
            // Applied at the top of this function.
            "--large" => {}
            "--lenient" | "--lenient=true" | "--lenient=1" => std::env::set_var("KM_LENIENT", "1"),
            "--lenient=false" | "--lenient=0" => std::env::remove_var("KM_LENIENT"),
            value if value.starts_with("--lenient=") => {
                eprintln!("--lenient takes true or false, got {value:?}");
                exit(2);
            }
            value if value.starts_with("--unknown-datatypes") => {
                eprintln!("--unknown-datatypes takes strict or free, got {value:?}");
                exit(2);
            }
            value if value.starts_with('-') => {
                eprintln!("unknown classify option: {value}");
                exit(2);
            }
            value if ontology.is_none() => ontology = Some(value),
            value => {
                eprintln!("unexpected positional argument: {value}");
                exit(2);
            }
        }
        index += 1;
    }
    if lines && graph_edges {
        eprintln!("--lines cannot be combined with --json-edges or KM_JSON_GRAPH_EDGES=1");
        exit(2);
    }
    let Some(ontology) = ontology else {
        eprintln!("usage: km classify [--lines | --json-edges] [--realize[=all|direct]] [--properties] [--top] [--route ROUTE] [--format FORMAT] [--iris source|full] [--cbalg-checker CHECKER] <ontology>");
        exit(2);
    };
    let strict_classification = std::env::var("KM_FINITE_COVER_CHECK").as_deref() == Ok("1")
        || std::env::var("KM_CLASSIFICATION_CHECK").as_deref() == Ok("1");
    if strict_classification
        && (realize.is_some() || properties || top || data_properties || values || different
            || export_model.is_some())
    {
        eprintln!("Strict classification checking certifies class classification only; extended rows and model export are unsupported; no answer published");
        exit(3);
    }
    let abbreviate_source =
        iris == orchestrate::output_names::IriMode::Source && !strict_classification;
    if el_front_checker.is_some() && cbalg_checker.is_some() {
        eprintln!("--el-front-checker and --cbalg-checker select different routes; give one of them");
        exit(2);
    }
    // --el-front-checker PATH: the EL answer is published only when the
    // per-run frontend check (docs/EL-RUST-REFINEMENT.md section 17) proved
    // the worker clauses exact against the parsed source; the route is the
    // EL engine alone.
    let el_front_log = el_front_checker.as_ref().map(|checker| {
        let checker = match std::fs::canonicalize(checker) {
            Ok(path) => path,
            Err(error) => {
                eprintln!("--el-front-checker {checker}: {error}");
                exit(2);
            }
        };
        if realize.is_some() || properties || top || data_properties || values || different
            || export_model.is_some()
        {
            eprintln!("--el-front-checker certifies class classification only");
            exit(2);
        }
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let base = std::env::temp_dir();
        let src = base.join(format!("km-elfront-src-{}-{stamp}.json", std::process::id()));
        let log = base.join(format!("km-elfront-log-{}-{stamp}", std::process::id()));
        let _ = std::fs::remove_file(&log);
        std::env::set_var(kobayashi_marust::elfront::CHECKER_ENV, &checker);
        std::env::set_var(kobayashi_marust::elfront::LOG_ENV, &log);
        std::env::set_var(kobayashi_marust::frontend::el_front::ENV, &src);
        let requested = route
            .map(str::to_string)
            .or_else(|| std::env::var("KM_ROUTE").ok())
            .unwrap_or_default();
        if requested.is_empty() || requested == "auto" {
            route = Some("elc");
        } else if requested != "elc" {
            eprintln!("--el-front-checker takes the route elc only, got {requested:?}");
            exit(2);
        }
        (log, src)
    });
    let el_front_gate = |files: &Option<(std::path::PathBuf, std::path::PathBuf)>| {
        let Some((log, src)) = files else { return };
        let text = std::fs::read_to_string(log).unwrap_or_default();
        let _ = std::fs::remove_file(log);
        let _ = std::fs::remove_file(src);
        let accepted = text.lines().filter(|l| l.starts_with("ACCEPT")).count();
        if let Some(first) = text.lines().find(|l| !l.starts_with("ACCEPT")) {
            eprintln!("certified EL classification refused: {first}");
            exit(kobayashi_marust::lean_checkers::REJECTED_EXIT);
        }
        if accepted == 0 {
            eprintln!("certified EL classification refused: no EL answer was checked");
            exit(kobayashi_marust::lean_checkers::REJECTED_EXIT);
        }
        eprintln!("certified EL classification: {accepted} EL answer(s) accepted");
    };
    // --cbalg-checker PATH: certified CB classification
    // (docs/CB-RUST-REFINEMENT.md). Every CB worker runs under the
    // fail-closed gate (`KM_CB_CBALG_CHECKER`); the route defaults to the
    // CB engine alone (`cb_plain1`); the answer is published only when at
    // least one worker answer was accepted and none was refused.
    let cbalg_log = cbalg_checker.as_ref().map(|checker| {
        let checker = match std::fs::canonicalize(checker) {
            Ok(path) => path,
            Err(error) => {
                eprintln!("--cbalg-checker {checker}: {error}");
                exit(2);
            }
        };
        std::env::set_var("KM_CB_CBALG_CHECKER", &checker);
        // The frontend records its DL source for the checker's frontend half.
        std::env::set_var("KM_CBALG_FRONT", "1");
        // The bottom prepass adds entailed clauses (`A ⊑ ⊥`, forced
        // subclasses, incompatible pairs) that the frontend half cannot
        // justify one by one; the CB engine derives them itself, and the
        // published answer is the same (1618: byte-identical).
        std::env::set_var("KM_NO_BOTTOM_PREPASS", "1");
        // The worker's wall cap (235 s on the no-retry CB routes) also bounds
        // the checker it runs; a certified run gets an hour unless set.
        if std::env::var_os("KM_CENTRAL_TIME_CAP").is_none() {
            std::env::set_var("KM_CENTRAL_TIME_CAP", "3600");
        }
        let stamp = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let log = std::env::temp_dir().join(format!("km-cbalg-log-{}-{stamp}", std::process::id()));
        let _ = std::fs::remove_file(&log);
        std::env::set_var("KM_CB_CBALG_LOG", &log);
        // Only the plain CB routes: no EL, HT or tableau arm can answer.
        let requested = route
            .map(str::to_string)
            .or_else(|| std::env::var("KM_ROUTE").ok())
            .unwrap_or_default();
        if requested.is_empty() {
            route = Some("cb_plain1");
        } else if !requested.starts_with("cb_plain") {
            eprintln!("--cbalg-checker takes the routes cb_plain1, cb_plain8, cb_plain16 only, got {requested:?}");
            exit(2);
        }
        log
    });
    let cbalg_gate = |log: &Option<std::path::PathBuf>| {
        let Some(log) = log else { return };
        let text = std::fs::read_to_string(log).unwrap_or_default();
        let _ = std::fs::remove_file(log);
        let accepted = text.lines().filter(|l| l.starts_with("ACCEPT")).count();
        let refused: Vec<&str> = text.lines().filter(|l| !l.starts_with("ACCEPT")).collect();
        orchestrate::cbalg_audit::take_rows();
        if let Some(first) = refused.first() {
            eprintln!("certified CB classification refused: {first}");
            exit(kobayashi_marust::lean_checkers::REJECTED_EXIT);
        }
        if accepted == 0 {
            eprintln!("certified CB classification refused: no CB worker answer was checked");
            exit(kobayashi_marust::lean_checkers::REJECTED_EXIT);
        }
        eprintln!("certified CB classification: {accepted} worker answer(s) accepted");
    };
    // The last step before stdout: the answer about to be published must be
    // exactly the rows the checker accepted (`orchestrate::cbalg_audit`).
    // `published` is only built under `--cbalg-checker`: it copies every
    // published pair into a string set, which plain runs must not pay for.
    let cbalg_audit = |log: &Option<std::path::PathBuf>,
                       published: &dyn Fn() -> orchestrate::cbalg_audit::Published| {
        if log.is_none() {
            return;
        }
        if let Err(reason) = orchestrate::cbalg_audit::audit(&published()) {
            eprintln!("certified CB classification refused: publication audit: {reason}");
            exit(kobayashi_marust::lean_checkers::REJECTED_EXIT);
        }
        eprintln!("certified CB classification: publication audit passed");
    };
    // An explicit route that only KM's own hypertableau can answer is
    // refused (docs/OWN-HT-OFF.md).
    let refuse_own_ht = |route: kobayashi_marust::routing::Route| {
        if let Some(message) = route.own_hypertableau_refusal() {
            eprintln!("{message}");
            exit(2);
        }
    };
    if let Some(requested) = route {
        match requested.parse::<kobayashi_marust::routing::Route>() {
            Ok(parsed) => refuse_own_ht(parsed),
            Err(error) => {
                eprintln!("{error}");
                exit(2);
            }
        }
        std::env::set_var("KM_ROUTE", requested);
    } else if std::env::var_os("KM_ROUTE").is_none() {
        // Auto is the main reasoner's default. Standalone `km ofn` remains
        // manual unless explicitly asked, preserving its existing JSON option
        // contract and the absorption portfolio's second frontend pass.
        std::env::set_var("KM_ROUTE", "auto");
    } else {
        match std::env::var("KM_ROUTE")
            .unwrap_or_default()
            .parse::<kobayashi_marust::routing::Route>()
        {
            Ok(parsed) => refuse_own_ht(parsed),
            Err(error) => {
                eprintln!("{error}");
                exit(2);
            }
        }
    }
    // KM_LEAN_CHECKERS=<dir>: certificates are checked by the Lean checkers
    // in <dir>; a rejection publishes nothing (see `lean_checkers`).
    let lean_run = kobayashi_marust::lean_checkers::start_classify();
    let lean_gate = move |lean_run: Option<kobayashi_marust::lean_checkers::Run>| {
        if let Some(run) = lean_run {
            if let Err(message) = run.finish() {
                eprintln!("{message}");
                exit(kobayashi_marust::lean_checkers::REJECTED_EXIT);
            }
        }
    };
    // KM_FRONTEND_CHECK=1: the OWL reference procedure checks the final
    // answer; a disagreement publishes nothing, as a rejected Lean checker
    // does (see `orchestrate::frontend_check`).
    let frontend_gate = |checked: Result<(), String>| {
        if let Err(message) = checked {
            eprintln!("{message}");
            exit(kobayashi_marust::lean_checkers::REJECTED_EXIT);
        }
    };
    let cfg = Config::from_env();
    if export_model.is_some() {
        orchestrate::model_export::begin_session(export_model_budget);
    }
    // `--export-model FILE`: after the answer is written, the model of the
    // same clause stream (docs/MODEL-EXPORT.md). Never runs otherwise.
    let export = |cfg: &Config| {
        if let Some(file) = &export_model {
            match orchestrate::model_export::finish_and_write(
                cfg,
                Path::new(ontology),
                Path::new(file),
            ) {
                Ok(status) => eprintln!("{status}"),
                Err(error) => {
                    eprintln!("model export failed: {error}");
                    exit(1);
                }
            }
        }
    };
    if realize.is_some() || properties || top || data_properties || values || different {
        // The checker reads class rows only: role hierarchies, instances
        // and value tables would reach stdout unchecked.
        if cbalg_log.is_some() {
            eprintln!("--cbalg-checker certifies the class taxonomy only; it cannot be combined with --realize, --properties, --top, data properties, values or different individuals");
            exit(2);
        }
        if graph_edges {
            eprintln!("--realize, --properties and --top cannot be combined with --json-edges or KM_JSON_GRAPH_EDGES=1");
            exit(2);
        }
        orchestrate::request_missing_declarations();
        let realized = orchestrate::realize::classify_extended_with_abbrev(
            &cfg,
            Path::new(ontology),
            realize,
            properties,
            top,
            data_properties,
            values,
            different,
        );
        lean_gate(lean_run);
        cbalg_gate(&cbalg_log);
        match realized {
            Ok((mut res, source_abbrev)) => {
                if abbreviate_source {
                    source_abbrev.extended(&mut res);
                }
                use std::io::{BufWriter, Write};
                let stdout = std::io::stdout();
                let mut w = BufWriter::new(stdout.lock());
                if lines {
                    let _ = writeln!(w, "{}", res.to_lines());
                } else {
                    if let Err(error) = res.write_json(&mut w, realize.is_some()) {
                        eprintln!("classification serialise error: {error}");
                        exit(1);
                    }
                    let _ = w.write_all(b"\n");
                }
                let _ = w.flush();
                drop(w);
                export(&cfg);
                return;
            }
            Err(OrchestrateError::OutOfFragment(e)) => {
                eprintln!("unsupported: {e}");
                exit(3);
            }
            Err(e) => {
                eprintln!("{e}");
                lenient_hint(e.exit_code());
                exit(e.exit_code());
            }
        }
    }
    // A plain classification may be handed to the method for very large
    // ontologies when the default settings cannot do the input
    // (`orchestrate::handoff`, docs/LARGE-ONTOLOGIES.md).
    if route.is_none()
        && export_model.is_none()
        && el_front_log.is_none()
        && cbalg_log.is_none()
        && lean_run.is_none()
        && !strict_classification
        && !rest.iter().any(|a| a == "--large")
        && orchestrate::handoff::allowed(&caller_environment)
    {
        orchestrate::handoff::arm(caller_environment, std::env::args_os().collect());
    }
    orchestrate::request_full_repair();
    let classified = orchestrate::classify_json_with_abbrev(&cfg, Path::new(ontology));
    orchestrate::handoff::finished();
    lean_gate(lean_run);
    el_front_gate(&el_front_log);
    cbalg_gate(&cbalg_log);
    match classified {
        Ok((mut res, source_abbrev)) => {
            frontend_gate(res.frontend_check_gate(Path::new(ontology)));
            cbalg_audit(&cbalg_log, &|| res.cbalg_published());
            if !lines && std::env::var_os("KM_TIMING").is_some() {
                eprintln!("KM_TIMING mark: classify_json returned");
            }
            if abbreviate_source {
                source_abbrev.json(&mut res);
            }
            use std::io::{BufWriter, Write};
            let stdout = std::io::stdout();
            let mut w = BufWriter::new(stdout.lock());
            if lines {
                if let Err(error) = res.write_lines(&mut w).and_then(|()| w.flush()) {
                    if error.kind() != std::io::ErrorKind::BrokenPipe {
                        eprintln!("classification serialise error: {error}");
                        exit(1);
                    }
                }
            } else {
                let written = if graph_edges {
                    res.write_graph_json(&mut w)
                } else {
                    res.write_json(&mut w)
                };
                if let Err(error) = written {
                    eprintln!("classification serialise error: {error}");
                    exit(1);
                }
                let _ = w.write_all(b"\n");
                let _ = w.flush();
            }
            if !lines && std::env::var_os("KM_TIMING").is_some() {
                eprintln!("KM_TIMING mark: output written");
            }
            drop(w);
            export(&cfg);
        }
        // honest decline: outside the supported fragment (datatypes)
        Err(OrchestrateError::OutOfFragment(e)) => {
            eprintln!("unsupported: {e}");
            exit(3);
        }
        Err(e) => {
            eprintln!("{e}");
            lenient_hint(e.exit_code());
            exit(e.exit_code());
        }
    }
}

/// Strip worker-only protocol variables from the user's environment
/// (`routing::WORKER_ONLY_KEYS`), so no published answer depends on them.
fn strip_worker_only_environment(command: &str) {
    let removed = kobayashi_marust::routing::strip_worker_only_environment();
    if !removed.is_empty() {
        eprintln!(
            "km {command}: ignoring worker-only environment variable(s) {}",
            removed.join(", ")
        );
    }
}

/// After an input was rejected as invalid OWL 2 DL in strict mode: say that
/// tolerant mode classifies it without the offending parts.
fn lenient_hint(exit_code: i32) {
    if exit_code == 2 && !kobayashi_marust::frontend::lenient::enabled() {
        eprintln!("hint: --lenient ignores the parts of the input that are not OWL 2 DL, with a warning, and classifies the rest");
    }
}
