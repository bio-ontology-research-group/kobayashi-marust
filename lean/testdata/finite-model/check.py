#!/usr/bin/env python3
"""Production SAT witnesses checked against original OWL by native Lean.

Artifacts stay in --work-dir. No positive entailment is certified by this test.
"""
import argparse
import copy
import json
import os
from pathlib import Path
import resource
import subprocess

P = "http://example.org/"
COVER = "SubClassOf(owl:Thing ObjectOneOf(:a :b))"
TWO = COVER + " DifferentIndividuals(:a :b)"


def source(body):
    return "Prefix(:=<" + P + ">)\nOntology(\n" + body + "\n)\n"


CASES = [
    ("one-element-merge", COVER + " SameIndividual(:a :b)", []),
    ("two-elements", TWO, []),
    ("boolean-nominal", TWO + """
      EquivalentClasses(:A ObjectOneOf(:a)) EquivalentClasses(:B ObjectOneOf(:b))
      DisjointClasses(:A :B) DisjointUnion(:X :A :B)
      EquivalentClasses(:Y ObjectIntersectionOf(:X ObjectComplementOf(:B)))
      SubClassOf(:Y :A) ClassAssertion(:A :a)
    """, ["nonsub", P + "X", P + "B"]),
    ("cardinality-and-inverse", TWO + """
      ObjectPropertyAssertion(:r :a :b) NegativeObjectPropertyAssertion(:r :b :a)
      ClassAssertion(ObjectSomeValuesFrom(:r ObjectOneOf(:b)) :a)
      ClassAssertion(ObjectAllValuesFrom(:r ObjectOneOf(:b)) :a)
      ClassAssertion(ObjectHasValue(ObjectInverseOf(:r) :a) :b)
      ClassAssertion(ObjectMinCardinality(1 :r owl:Thing) :a)
      ClassAssertion(ObjectMaxCardinality(1 :r owl:Thing) :a)
      ClassAssertion(ObjectExactCardinality(1 :r ObjectOneOf(:b)) :a)
      ClassAssertion(ObjectMaxCardinality(0 :r owl:Thing) :b)
    """, []),
    ("role-axioms", TWO + """
      ObjectPropertyAssertion(:r :a :b) InverseObjectProperties(:r :ri)
      SubObjectPropertyOf(:r :s) EquivalentObjectProperties(:s :t)
      ObjectPropertyDomain(:r ObjectOneOf(:a)) ObjectPropertyRange(:r ObjectOneOf(:b))
      DisjointObjectProperties(:r :ri) FunctionalObjectProperty(:r)
      InverseFunctionalObjectProperty(:r) IrreflexiveObjectProperty(:r)
      AsymmetricObjectProperty(:r) TransitiveObjectProperty(:t)
      SubObjectPropertyOf(ObjectPropertyChain(:r :ri) :loop)
      ReflexiveObjectProperty(:loop) SymmetricObjectProperty(:loop)
      ClassAssertion(ObjectHasSelf(:loop) :a)
    """, []),
    ("equal-names-count-once", COVER + """
      SameIndividual(:a :b) ObjectPropertyAssertion(:r :a :a)
      ClassAssertion(ObjectExactCardinality(1 :r ObjectOneOf(:a :b)) :a)
    """, []),
    ("fresh-class-query", COVER, ["nonsub", P + "Fresh", P + "Other"]),
    ("fresh-individual-query", TWO + " ClassAssertion(:A :a)", ["nontype", P + "A", P + "fresh"]),
    ("builtin-top-subject", COVER, ["nonsub", "owl:Thing", "owl:Nothing"]),
    ("builtin-bottom-type", COVER, ["nontype", "owl:Nothing", P + "a"]),
    ("builtin-full-bottom", COVER, ["nontype", "http://www.w3.org/2002/07/owl#Nothing", P + "a"]),
    ("ordinary-owl-spellings", TWO + """
      ClassAssertion(<owl:Nothing> :a)
      ClassAssertion(ObjectComplementOf(<owl:Thing>) :a)
    """, ["nonsub", "<owl:Nothing>", "<owl:Thing>"]),
    ("prefix-versus-full-iri", TWO + """
      ClassAssertion(:A :a) ClassAssertion(ObjectComplementOf(<:A>) :a)
    """, ["nonsub", P + "A", ":A"]),
    ("full-iri-collisions", TWO + """
      ClassAssertion(<http://one.example/A> :a)
      ClassAssertion(ObjectComplementOf(<http://two.example/A>) :a)
      ObjectPropertyAssertion(<http://one.example/r> :a :b)
      NegativeObjectPropertyAssertion(<http://two.example/r> :a :b)
    """, ["nonsub", "http://one.example/A", "http://two.example/A"]),
]


def limits():
    # Native Lean reserves just over 2 GiB of address space at startup.
    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--km", type=Path, required=True)
    ap.add_argument("--checker", type=Path, required=True)
    ap.add_argument("--work-dir", type=Path, required=True)
    args = ap.parse_args()
    args.work_dir.mkdir(parents=True, exist_ok=True)
    records = []

    def run(label, cmd, code=0):
        p = subprocess.run([str(x) for x in cmd], capture_output=True, text=True,
                           timeout=45, preexec_fn=limits,
                           env={**os.environ, "LEAN_NUM_THREADS": "1", "LEAN_STACK_SIZE_KB": "65536",
                                "MALLOC_ARENA_MAX": "2"})
        records.append(dict(test=label, expected=code, exit_code=p.returncode,
                            stdout=p.stdout, stderr=p.stderr))
        (args.work_dir / "results.json").write_text(json.dumps(records, indent=2) + "\n")
        assert p.returncode == code, f"{label}: exit {p.returncode}; {p.stdout} {p.stderr}"
        return p.stdout

    models = {}
    for label, body, query in CASES:
        ofn = args.work_dir / (label + ".ofn")
        model = args.work_dir / (label + ".json")
        ofn.write_text(source(body))
        model.write_text(run(label + "/produce", [args.km, "finite-cover-model", ofn, *query]))
        models[label] = (ofn, model, json.loads(model.read_text()))
        run(label + "/check", [args.checker, ofn, model, *query])
        # The checker is bound to the original source, not its SAT translation.
        false_source = args.work_dir / (label + "-contradiction.ofn")
        false_source.write_text(source(body + " SubClassOf(owl:Thing owl:Nothing)"))
        run(label + "/changed-source", [args.checker, false_source, model, *query], 1)

    assert models["one-element-merge"][2]["domain_size"] == 1
    assert models["two-elements"][2]["domain_size"] == 2
    ofn, model, raw = models["boolean-nominal"]
    run("different-query", [args.checker, ofn, model, "nonsub", P + "A", P + "X"], 1)
    src, cert, _ = models["ordinary-owl-spellings"]
    run("literal-builtin-looking-name", [args.checker, src, cert, "nontype", "<owl:Nothing>", P + "a"], 1)
    mutations = {}
    for kind in ("classes", "roles", "individuals"):
        mutations["omit-" + kind] = ("role-axioms" if kind == "roles" else "boolean-nominal", kind)
    for label, (origin, kind) in mutations.items():
        src, _, raw = models[origin]
        bad = copy.deepcopy(raw)
        bad[kind] = []
        path = args.work_dir / (label + ".json")
        path.write_text(json.dumps(bad))
        run(label, [args.checker, src, path], 1)

    _, _, raw = models["boolean-nominal"]
    malformed = []
    for field, value in [("domain_size", 0), ("domain_size", 65), ("format", "wrong")]:
        bad = copy.deepcopy(raw)
        bad[field] = value
        malformed.append((field + "-" + str(value), bad))
    for kind in ("classes", "individuals"):
        bad = copy.deepcopy(raw)
        bad[kind].append(copy.deepcopy(bad[kind][0]))
        malformed.append(("duplicate-" + kind, bad))
    bad = copy.deepcopy(raw)
    bad["roles"] = [{"iri": P + "r", "edges": []}] * 2
    malformed.append(("duplicate-roles", bad))
    bad = copy.deepcopy(raw)
    bad["individuals"][0]["element"] = raw["domain_size"]
    malformed.append(("out-of-range-individual", bad))
    bad = copy.deepcopy(raw)
    bad["classes"][0]["elements"] = [raw["domain_size"]]
    malformed.append(("out-of-range-class", bad))
    for label, edges in [("short-edge", [[0]]), ("long-edge", [[0, 0, 0]]),
                         ("out-of-range-role", [[0, raw["domain_size"]]])]:
        bad = copy.deepcopy(raw)
        bad["roles"] = [{"iri": P + "r", "edges": edges}]
        malformed.append((label, bad))
    for label, bad in malformed:
        path = args.work_dir / (label + ".json")
        path.write_text(json.dumps(bad))
        run(label, [args.checker, ofn, path], 1)

    # Unsupported or false original axioms must not disappear during checking.
    _, model, _ = models["one-element-merge"]
    for label, body in [
        ("duplicate-different", "DifferentIndividuals(:a :a)"),
        ("duplicate-disjoint", "ClassAssertion(:A :a) DisjointClasses(:A :A)"),
        ("data-refused", 'DataPropertyAssertion(:p :a "x")'),
        ("key-refused", "HasKey(owl:Thing (:r) ())"),
        ("data-restriction-refused", "SubClassOf(owl:Thing DataSomeValuesFrom(:p rdfs:Literal))"),
        ("import-refused", "Import(<http://example.org/elsewhere>)"),
        ("unknown-axiom-refused", "UnknownAxiom(:A :B)"),
        ("rule-refused", "DLSafeRule(Body(ClassAtom(:A Variable(:x))) Head(ClassAtom(:B Variable(:x))))"),
    ]:
        path = args.work_dir / (label + ".ofn")
        path.write_text(source(body))
        run(label, [args.checker, path, model], 1)
    for label, query in [
        ("top-type-no-countermodel", ["nontype", "owl:Thing", P + "a"]),
        ("bottom-subject-no-countermodel", ["nonsub", "owl:Nothing", P + "A"]),
        ("full-bottom-subject-no-countermodel", ["nonsub", "http://www.w3.org/2002/07/owl#Nothing", P + "A"]),
    ]:
        src, model, _ = models["one-element-merge"]
        run(label + "/producer", [args.km, "finite-cover-model", src, *query], 3)
        run(label + "/checker", [args.checker, src, model, *query], 1)
    print(f"{len(records)} production/check/rejection checks passed; {len(CASES)} SAT models accepted")


if __name__ == "__main__":
    main()
