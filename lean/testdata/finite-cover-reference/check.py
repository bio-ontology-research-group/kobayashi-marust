#!/usr/bin/env python3
"""Native exhaustive-reference regressions, with bounded test resources.

The reference search itself has no arbitrary limit. A test timeout or resource
failure is a failure, never interpreted as a negative logical answer.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess
import time

P = "urn:finite-test#"
ONE = "SubClassOf(owl:Thing ObjectOneOf(:a))"
COVER = "SubClassOf(owl:Thing ObjectOneOf(:a :b))"
TWO = COVER + " DifferentIndividuals(:a :b)"
ANON = "SubClassOf(owl:Thing ObjectOneOf(_:x _:y)) DifferentIndividuals(_:x _:y)"


def source(body):
    return f"Prefix(:=<{P}>)\nOntology(\n{body}\n)\n"


# Each source has at most two objects. Cases with several properties use only
# one object, keeping exhaustive enumeration small enough for a regression.
DECISIONS = [
    ("one-consistent", ONE, [], True),
    ("two-consistent", TWO, [], True),
    ("merge-consistent", COVER + " SameIndividual(:a :b)", [], True),
    ("contradictory-equality", TWO + " SameIndividual(:a :b)", [], False),
    ("contradictory-cover", ONE + " SubClassOf(owl:Thing owl:Nothing)", [], False),
    ("duplicate-different", ONE + " DifferentIndividuals(:a :a)", [], False),
    ("duplicate-disjoint", ONE + " ClassAssertion(:A :a) DisjointClasses(:A :A)", [], False),
    ("source-inclusion", ONE + " SubClassOf(:A :B)", ["--sub", P + "A", P + "B"], True),
    ("fresh-inclusion-counterexample", ONE, ["--sub", P + "A", P + "B"], False),
    ("fresh-class-reflexive", ONE, ["--sub", P + "Fresh", P + "Fresh"], True),
    ("asserted-type", ONE + " ClassAssertion(:A :a)", ["--type", P + "A", P + "a"], True),
    ("fresh-type-counterexample", TWO, ["--type", P + "Fresh", P + "fresh"], False),
    ("bracketed-type", ONE + " ClassAssertion(:A :a)", ["--type", f"<{P}A>", f"<{P}a>"], True),
    ("query-binding", TWO + " ClassAssertion(:A :a) ClassAssertion(ObjectComplementOf(:A) :b)",
     ["--type", P + "A", P + "b"], False),
    ("full-iri-collision", ONE + " ClassAssertion(<urn:one#A> :a) ClassAssertion(ObjectComplementOf(<urn:two#A>) :a)",
     ["--sub", "urn:one#A", "urn:two#A"], False),
    ("prefix-versus-full-iri", ONE + " ClassAssertion(:A :a) ClassAssertion(ObjectComplementOf(<:A>) :a)",
     ["--sub", P + "A", ":A"], False),
    ("builtin-top-type", ONE, ["--type", "owl:Thing", P + "a"], True),
    ("builtin-bottom-type", ONE, ["--type", "owl:Nothing", P + "a"], False),
    ("builtin-full-top-type", ONE, ["--type", "http://www.w3.org/2002/07/owl#Thing", P + "a"], True),
    ("builtin-full-bottom-type", ONE, ["--type", "http://www.w3.org/2002/07/owl#Nothing", P + "a"], False),
    ("builtin-bracketed-top", ONE, ["--sub", "<http://www.w3.org/2002/07/owl#Thing>", "owl:Thing"], True),
    ("builtin-bracketed-bottom", ONE, ["--sub", "owl:Thing", "<http://www.w3.org/2002/07/owl#Nothing>"], False),
    ("explicit-owl-nothing-is-named", ONE + " ClassAssertion(<owl:Nothing> :a)",
     ["--type", "<owl:Nothing>", P + "a"], True),
    ("explicit-owl-thing-is-named", ONE + " ClassAssertion(ObjectComplementOf(<owl:Thing>) :a)",
     ["--type", "<owl:Thing>", P + "a"], False),
    ("builtin-top-independent-of-named-alias", ONE + " ClassAssertion(ObjectComplementOf(<owl:Thing>) :a)",
     ["--type", "owl:Thing", P + "a"], True),
    ("builtin-bottom-independent-of-named-alias", ONE + " ClassAssertion(<owl:Nothing> :a)",
     ["--type", "owl:Nothing", P + "a"], False),
    ("anonymous-consistent", ANON, [], True),
    ("anonymous-asserted-type", ANON + " ClassAssertion(:A _:x)", ["--type", P + "A", "_:x"], True),
    ("anonymous-negative-type", ANON + " ClassAssertion(ObjectComplementOf(:A) _:y)",
     ["--type", P + "A", "_:y"], False),
    ("fresh-anonymous-query", TWO + " ClassAssertion(:A :a) ClassAssertion(ObjectComplementOf(:A) :b)",
     ["--type", P + "A", "_:fresh"], False),
    ("inconsistent-entails-fresh-inclusion", ONE + " SubClassOf(owl:Thing owl:Nothing)",
     ["--sub", P + "Fresh", "owl:Nothing"], True),
    ("inconsistent-entails-bottom-type", ONE + " DifferentIndividuals(:a :a)",
     ["--type", "owl:Nothing", P + "a"], True),
    ("aliases-count-once", COVER + " SameIndividual(:a :b) ObjectPropertyAssertion(:r :a :b)"
     " ClassAssertion(ObjectExactCardinality(1 :r ObjectOneOf(:a :b)) :a)", [], True),
    ("impossible-cardinality", ONE + " ClassAssertion(ObjectMinCardinality(2 :r owl:Thing) :a)", [], False),
]

AXIOM_QUERIES = [
    ("equality-positive", COVER + " SameIndividual(:a :b)", "SameIndividual(:a :b)", True),
    ("equality-negative", TWO, "SameIndividual(:a :b)", False),
    ("anonymous-equality-negative", ANON, "SameIndividual(_:x _:y)", False),
    ("fresh-anonymous-equality-negative", TWO, "SameIndividual(:a _:fresh)", False),
    ("fresh-named-equality-negative", TWO, "SameIndividual(:a :fresh)", False),
    ("different-positive", TWO, "DifferentIndividuals(:a :b)", True),
    ("inverse-property", ONE + " ObjectPropertyAssertion(:r :a :a)",
     "ObjectPropertyAssertion(ObjectInverseOf(:r) :a :a)", True),
    ("negative-property", ONE + " NegativeObjectPropertyAssertion(:r :a :a)",
     "NegativeObjectPropertyAssertion(:r :a :a)", True),
    ("fresh-property-positive-assertion-false", ONE, "ObjectPropertyAssertion(:fresh :a :a)", False),
    ("fresh-property-negative-assertion-false", ONE, "NegativeObjectPropertyAssertion(:fresh :a :a)", False),
    ("one-object-transitive", ONE, "TransitiveObjectProperty(:r)", True),
    ("two-object-transitive-counterexample", TWO, "TransitiveObjectProperty(:r)", False),
    ("source-transitive", TWO + " TransitiveObjectProperty(:r)", "TransitiveObjectProperty(:r)", True),
    ("one-object-functional", ONE, "FunctionalObjectProperty(:r)", True),
    ("two-object-functional-counterexample", TWO, "FunctionalObjectProperty(:r)", False),
    ("source-reflexive", ONE + " ReflexiveObjectProperty(:r)", "ClassAssertion(ObjectHasSelf(:r) :a)", True),
    ("chain-consequence", ONE + " ObjectPropertyAssertion(:r :a :a) ObjectPropertyAssertion(:s :a :a)"
     " SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)", "ObjectPropertyAssertion(:t :a :a)", True),
    ("chain-not-assumed", ONE + " ObjectPropertyAssertion(:r :a :a) ObjectPropertyAssertion(:s :a :a)",
     "SubObjectPropertyOf(ObjectPropertyChain(:r :s) :t)", False),
    ("builtin-top-role", ONE, "ReflexiveObjectProperty(owl:topObjectProperty)", True),
    ("builtin-bottom-role", ONE, "NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a :a)", True),
    ("builtin-top-role-negative-false", ONE, "NegativeObjectPropertyAssertion(owl:topObjectProperty :a :a)", False),
    ("cardinality-one-object-upper", ONE, "ClassAssertion(ObjectMaxCardinality(1 :r owl:Thing) :a)", True),
    ("cardinality-two-objects-upper-false", TWO, "ClassAssertion(ObjectMaxCardinality(1 :r owl:Thing) :a)", False),
    ("cardinality-asserted-role-exact", ONE + " ObjectPropertyAssertion(:r :a :a)",
     "ClassAssertion(ObjectExactCardinality(1 :r owl:Thing) :a)", True),
    ("boolean-class-query", ONE + " ClassAssertion(:A :a)",
     "ClassAssertion(ObjectIntersectionOf(:A ObjectComplementOf(owl:Nothing)) :a)", True),
]


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--work-dir", type=Path, required=True)
    args = ap.parse_args()
    args.work_dir.mkdir(parents=True, exist_ok=True)
    reference = args.reference.resolve()
    records = []

    def save():
        (args.work_dir / "results.json").write_text(json.dumps(records, indent=2) + "\n")

    def run(label, argv, expected=None, code=0, query=None):
        start = time.monotonic()
        try:
            p = subprocess.run([str(reference), *map(str, argv)], capture_output=True, text=True,
                               timeout=45, preexec_fn=limits,
                               env={**os.environ, "LEAN_NUM_THREADS": "1",
                                    "LEAN_STACK_SIZE_KB": "65536", "MALLOC_ARENA_MAX": "2"})
        except subprocess.TimeoutExpired:
            records.append(dict(test=label, expected_exit=code, error="timeout after 45 seconds"))
            save()
            raise
        record = dict(test=label, expected_exit=code, exit_code=p.returncode,
                      seconds=round(time.monotonic() - start, 4), stdout=p.stdout, stderr=p.stderr)
        records.append(record)
        save()
        assert p.returncode == code, f"{label}: expected exit {code}, got {p.returncode}; {p.stderr}"
        if code:
            assert not p.stdout.strip(), f"{label}: declined request published an answer: {p.stdout}"
            assert p.stderr.strip(), f"{label}: missing diagnostic"
            return
        result = json.loads(p.stdout)
        assert set(result) == {"format", "query", "result"}, f"{label}: unexpected fields {result}"
        assert result["format"] == "owl-finite-cover-v1", f"{label}: wrong format"
        assert type(result["result"]) is bool and result["result"] is expected, f"{label}: {result}"
        assert result["query"] == query, f"{label}: result bound to wrong query {result}"

    def write(label, body):
        path = args.work_dir / (label + ".ofn")
        path.write_text(source(body))
        return path

    for label, body, query, expected in DECISIONS:
        metadata = {"kind": "consistent"}
        if query and query[0] == "--sub":
            metadata = {"kind": "sub", "sub": query[1], "super": query[2]}
        elif query:
            metadata = {"kind": "type", "class": query[1], "individual": query[2]}
        run(label, [write(label, body), *query], expected, query=metadata)

    for label, body, query, expected in AXIOM_QUERIES:
        run(label, [write(label, body), "--entails", write(label + "-query", query)],
            expected, query={"kind": "axiom", "source": source(query)})

    for label, body in [
        ("missing-cover", "ClassAssertion(:A :a)"),
        ("data-source", ONE + ' DataPropertyAssertion(:d :a "x")'),
        ("key-source", ONE + " HasKey(owl:Thing (:r) ())"),
        ("unknown-source", ONE + " UnknownAxiom(:A)"),
        ("malformed-source", ONE + " SubClassOf(:A)"),
        ("import-source", "Import(<urn:missing>) " + ONE),
    ]:
        run(label, [write(label, body)], code=3)

    one = write("decline-base", ONE)
    for label, query in [
        ("data-query", "FunctionalDataProperty(:d)"),
        ("key-query", "HasKey(owl:Thing (:r) ())"),
        ("unknown-query", "UnknownAxiom(:A)"),
        ("malformed-query", "SubClassOf(:A)"),
        ("import-query", "Import(<urn:missing>) SubClassOf(:A :B)"),
    ]:
        run(label, [one, "--entails", write(label, query)], code=3)
    for label, query in [("two-query-axioms", "SubClassOf(:A :B) SubClassOf(:B :A)"),
                         ("empty-query", "")]:
        run(label, [one, "--entails", write(label, query)], code=2)
    for label, argv in [
        ("missing-source", [args.work_dir / "absent-source.ofn"]),
        ("missing-query", [one, "--entails", args.work_dir / "absent-query.ofn"]),
        ("missing-arguments", []),
        ("incomplete-sub-query", [one, "--sub", P + "A"]),
        ("unknown-option", [one, "--unknown"]),
    ]:
        run(label, argv, code=2)
    answers = sum(r["expected_exit"] == 0 for r in records)
    print(f"{len(records)} native checks passed: {answers} exact decisions, {len(records) - answers} refusals/errors")


if __name__ == "__main__":
    main()
