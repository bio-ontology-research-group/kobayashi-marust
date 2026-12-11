//! The data-range corners of docs/DATATYPES.md ("Boolean data ranges and
//! ordered cells", "Open corners"): every probe is either answered exactly
//! as HermiT answers it, or published as not represented (`DROPPED`) or
//! refused, never answered wrongly.
//!
//! Each fixture in `fixtures/data_range_corners/` has its HermiT answer next
//! to it (`<name>.json`). `exact` fixtures must be answered with that answer
//! and `DROPPED 0` on the automatic route and on the two nominal routes;
//! `declined` fixtures must be published with `DROPPED > 0` or refused
//! (exit 3) on every route, unless the answer is an inconsistency, which the
//! sound abstraction may publish next to `DROPPED`.
use std::collections::BTreeSet;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

const BOUND: Duration = Duration::from_secs(120);
static NEXT: AtomicUsize = AtomicUsize::new(0);
const ROUTES: [Option<&str>; 3] = [None, Some("certified_nominals"), Some("nominals")];

#[derive(Debug, PartialEq, Eq, Clone)]
struct Answer {
    consistent: bool,
    unsat: BTreeSet<String>,
    subs: BTreeSet<(String, String)>,
}

#[derive(Debug, PartialEq, Eq)]
enum Outcome {
    Answer(Answer),
    Dropped(Answer),
    Refused,
}

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/data_range_corners")
}

fn strip(name: &str) -> String {
    name.trim_start_matches(':').rsplit('#').next().unwrap().to_string()
}

fn normal(mut answer: Answer) -> Answer {
    if !answer.consistent {
        answer.unsat.clear();
        answer.subs.clear();
    }
    let unsat = answer.unsat.clone();
    answer.subs.retain(|(a, b)| a != b && !unsat.contains(a) && !unsat.contains(b));
    answer
}

fn expected(name: &str) -> Answer {
    let text = std::fs::read_to_string(fixtures().join(format!("{name}.json"))).unwrap();
    let value: serde_json::Value = serde_json::from_str(&text).unwrap();
    normal(Answer {
        consistent: value["consistent"].as_bool().unwrap(),
        unsat: value["unsatisfiable"].as_array().unwrap().iter().map(|v| strip(v.as_str().unwrap())).collect(),
        subs: value["subsumptions"].as_array().unwrap().iter()
            .map(|p| (strip(p[0].as_str().unwrap()), strip(p[1].as_str().unwrap()))).collect(),
    })
}

fn classify(name: &str, route: Option<&str>) -> Outcome {
    classify_with(name, route, &[])
}

fn classify_with(name: &str, route: Option<&str>, extra_args: &[&str]) -> Outcome {
    let path = fixtures().join(format!("{name}.ofn"));
    let mut command = Command::new(env!("CARGO_BIN_EXE_km"));
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("KM_") {
            command.env_remove(key);
        }
    }
    if let Some(route) = route {
        command.env("KM_ROUTE", route);
    }
    let scratch = std::env::temp_dir().join(format!("km-dr-corners-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
    std::fs::create_dir_all(&scratch).unwrap();
    command.env("KM_THREADS", "1").env("TMPDIR", &scratch);
    command.args(["classify", "--lines"]).args(extra_args).arg(&path).stdout(Stdio::piped()).stderr(Stdio::piped());
    let started = Instant::now();
    let mut child = command.spawn().unwrap();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if started.elapsed() > BOUND {
            let _ = child.kill();
            let _ = child.wait();
            let _ = std::fs::remove_dir_all(&scratch);
            panic!("{name} on {route:?}: timeout");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let _ = std::fs::remove_dir_all(&scratch);
    let mut stdout = String::new();
    child.stdout.take().unwrap().read_to_string(&mut stdout).unwrap();
    if matches!(status.code(), Some(2 | 3)) {
        return Outcome::Refused;
    }
    assert!(status.success(), "{name} on {route:?}: exit {:?}", status.code());
    let mut answer = Answer { consistent: true, unsat: BTreeSet::new(), subs: BTreeSet::new() };
    let mut dropped = 0u64;
    for line in stdout.lines() {
        let fields: Vec<&str> = line.split('\t').collect();
        match fields.as_slice() {
            [first] if first.starts_with("CONSISTENT") => answer.consistent = first.ends_with('1'),
            [first] if first.starts_with("DROPPED") => dropped = first.split_whitespace().last().unwrap().parse().unwrap(),
            ["SUB", a, b] => { answer.subs.insert((strip(a), strip(b))); }
            ["UNSAT", a] => { answer.unsat.insert(strip(a)); }
            _ => {}
        }
    }
    let answer = normal(answer);
    if dropped > 0 { Outcome::Dropped(answer) } else { Outcome::Answer(answer) }
}

fn exact(name: &str) {
    let want = expected(name);
    for route in ROUTES {
        assert_eq!(classify(name, route), Outcome::Answer(want.clone()), "{name} on {route:?}");
    }
}

fn declined(name: &str) {
    let want = expected(name);
    for route in ROUTES {
        match classify(name, route) {
            Outcome::Refused => {}
            // A published inconsistency is sound under the abstraction; it
            // must agree with HermiT.
            Outcome::Dropped(answer) | Outcome::Answer(answer) if !answer.consistent =>
                assert!(!want.consistent, "{name} on {route:?}: inconsistency against HermiT"),
            Outcome::Dropped(_) => {}
            Outcome::Answer(answer) => panic!("{name} on {route:?}: answered without DROPPED: {answer:?}"),
        }
    }
}

macro_rules! exact { ($($test:ident),* $(,)?) => { $( #[test] fn $test() { exact(stringify!($test)); } )* }; }
macro_rules! declined { ($($test:ident),* $(,)?) => { $( #[test] fn $test() { declined(stringify!($test)); } )* }; }

// Boolean structure and ordered cells.
exact!(cell_exhaust_tbox, bool_cell_equiv, bool_union_exhaust, bool_complement_dense,
    bool_complement_top, bool_intersection_abox, bool_intersection_empty, atomic_helly,
    dense_point, float_cells, float_complement, int_cell_exhaust, union_complex, count_complex,
    decimal_mixed_ok, dense_count, real_interval_overlap, decimal_tower_strata,
    rational_endpoint_cut);
// Adversarial review regressions: exact 256-bit facet comparison on large
// cross-products, full DatatypeDefinition expansion in complex/nested/card
// positions, and user IRIs containing `/__`, `/Nothing`, `/def_`, `/aux_`.
exact!(facet_overflow_real_min, facet_overflow_real_max, facet_overflow_real_subsumption,
    facet_overflow_decimal_only, facet_overflow_decimal_max, dtdef_real_complement,
    dtdef_real_intersection, dtdef_int_complex, dtdef_nested_card_union,
    iri_slash_double_underscore_cb, iri_slash_nothing_def_aux);
// Named datatypes of the map: decimal/IEEE separation, the string chain,
// rdf:PlainLiteral, dateTimeStamp, the binary types, dateTime identity.
exact!(float_decimal, float_value_decimal, integer_double_sub, plain_literal, datetime_stamp,
    binary_disjoint, datetime_offset);
// HermiT answers `xsd:language ⊓ ¬xsd:NCName` satisfiable; under XSD 1.1
// every language tag is an NCName. The fixture records the datatype-map
// answer (`A` unsatisfiable).
exact!(string_chain);
// dateTime bounds as ordered cells (XSD 1.1 order with the fourteen-hour
// rule, timezoned point cells of 1681 values) and rdf:XMLLiteral identity
// (docs/DATATYPES.md, "dateTime bounds and XMLLiteral values"). The point
// probes avoid midnight: HermiT counts `T24:00:00` as a value of its own,
// XSD 1.1 maps it to the next day's `T00:00:00`.
exact!(datetime_empty, datetime_value, datetime_subsumption, datetime_zone_mix_out,
    datetime_zone_mix_in, datetime_zone_subsumption, datetime_zone_empty, datetime_point_cells,
    datetime_cells_helly, datetime_untimezoned, xml_literal_identity, xml_literal_distinct,
    xml_literal_string);
// Pattern and length facets over `xsd:string`: regular languages, with the
// cells of overlapping languages (docs/DATATYPES.md, "Pattern and length
// facets").
exact!(length_empty, length_exhaust, length_value, pattern_value, pattern_subsumption,
    pattern_helly, pattern_disjoint, pattern_inclusion, pattern_count, pattern_complement,
    pattern_length_exhaust, pattern_oneof, pattern_partition, pattern_escapes, pattern_abox);
// HasKey over data properties: refused (lowered to rules whose data atoms
// fail closed).
declined!(haskey_data);

/// A data key on named individuals with distinct values. The default route
/// grounds the key over the named individuals (the ground-rule source; since
/// the finite data-rule gate also reads prefixed sources, W3C OWL 2 tests
/// New-Feature-Keys-*) and must give HermiT's answer; the forced nominal
/// routes still decline or agree.
#[test]
fn haskey_data_ok() {
    let want = expected("haskey_data_ok");
    assert_eq!(classify("haskey_data_ok", None), Outcome::Answer(want.clone()), "haskey_data_ok on the default route");
    for route in &ROUTES[1..] {
        match classify("haskey_data_ok", *route) {
            Outcome::Refused | Outcome::Dropped(_) => {}
            Outcome::Answer(answer) => assert_eq!(answer, want, "haskey_data_ok on {route:?}"),
        }
    }
}

/// Single decimal facet on `xsd:unsignedLong` whose comparison against
/// `2^64 - 1` overflows `i128` cross-multiplication: strict conformance
/// rejects the non-integer bound value on `xsd:unsignedLong` (so KM refuses
/// with exit 2 rather than answering wrongly; the `tighter_max` comparison
/// itself is verified exact in `datatypes::tests` and in
/// `facet_overflow_decimal_max`).
#[test]
fn facet_overflow_ulong_single_facet() {
    for route in ROUTES {
        assert_eq!(classify("facet_overflow_ulong_single_facet", route), Outcome::Refused);
    }
}

/// Cyclic `DatatypeDefinition` through complex data ranges must be refused in
/// both strict and `--lenient` modes, never dropped or weakened.
#[test]
fn dtdef_cyclic_refused() {
    for route in ROUTES {
        assert_eq!(classify("dtdef_cyclic_refused", route), Outcome::Refused);
        assert_eq!(
            classify_with("dtdef_cyclic_refused", route, &["--lenient", "--unknown-datatypes=free"]),
            Outcome::Refused
        );
    }
}
