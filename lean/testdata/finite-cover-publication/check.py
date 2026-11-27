#!/usr/bin/env python3
"""Original-source finite-cover publication checks and production fail-closed tests."""
import argparse
import copy
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

P = "urn:publication#"
OWL = "http://www.w3.org/2002/07/owl#"
COVER = "SubClassOf(owl:Thing ObjectOneOf(:a))"
BASE = COVER + """
Declaration(NamedIndividual(:a))
Declaration(Class(:A)) Declaration(Class(:B)) Declaration(Class(:U))
SubClassOf(:A :B) SubClassOf(:U owl:Nothing)
"""


def source(body, prefixes=""):
    return f"Prefix(:=<{P}>)\n{prefixes}\nOntology(\n{body}\n)\n"


def candidate(rows, consistent=True):
    return dict(format="km-finite-cover-classification-v1", consistent=consistent,
                rows=[dict(iri=a, supers=ss) for a, ss in rows])


BASE_CANDIDATE = candidate([(P + "A", [P + "B"]), (P + "B", []), (P + "U", None)])


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--checker", type=Path, required=True)
    ap.add_argument("--km", type=Path, help="Also test the production opt-in route")
    ap.add_argument("--work-dir", type=Path, required=True)
    args = ap.parse_args()
    work = args.work_dir.resolve()
    work.mkdir(parents=True, exist_ok=True)
    scratch = work / "tmp"
    scratch.mkdir(exist_ok=True)
    checker = args.checker.resolve()
    km = args.km.resolve() if args.km else None
    records = []
    env = {k: v for k, v in os.environ.items() if not k.startswith("KM_")}
    env.update(TMPDIR=str(scratch), LEAN_NUM_THREADS="1", LEAN_STACK_SIZE_KB="65536", MALLOC_ARENA_MAX="2")

    def save():
        (work / "results.json").write_text(json.dumps(records, indent=2) + "\n")

    def run(label, command, code=0, overrides=None):
        started = time.monotonic()
        try:
            p = subprocess.run([str(x) for x in command], capture_output=True, text=True,
                               timeout=45, preexec_fn=limits, env={**env, **(overrides or {})})
        except subprocess.TimeoutExpired:
            records.append(dict(test=label, error="test timeout after 45 seconds"))
            save()
            raise
        records.append(dict(test=label, command=list(map(str, command)), expected_exit=code,
                            exit_code=p.returncode, seconds=round(time.monotonic() - started, 4),
                            stdout=p.stdout, stderr=p.stderr))
        save()
        assert p.returncode == code, f"{label}: expected {code}, got {p.returncode}; {p.stdout} {p.stderr}"
        if code:
            assert not p.stdout.strip(), f"{label}: refusal published an answer: {p.stdout}"
            assert p.stderr.strip(), f"{label}: missing diagnostic"
        return p

    def write_source(label, text):
        path = work / (label + ".ofn")
        path.write_text(text)
        return path

    def check(label, text, payload, code=0):
        src = write_source(label, text)
        path = work / (label + ".json")
        path.write_text(json.dumps(payload))
        p = run(label, [checker, src, path], code)
        if code == 0:
            assert json.loads(p.stdout) == {"format": "owl-finite-cover-publication-v1", "accepted": True}
        return src, path

    src, cert = check("complete-positive-and-negative-rows", source(BASE), BASE_CANDIDATE)
    mutants = {}
    for label, action in [
        ("wrong-consistency", lambda x: x.update(consistent=False)),
        ("missing-positive-inclusion", lambda x: x["rows"][0].update(supers=[])),
        ("false-positive-absent-inclusion", lambda x: x["rows"][1].update(supers=[P + "A"])),
        ("false-unsatisfiable-class", lambda x: x["rows"][0].update(supers=None)),
        ("false-satisfiable-class", lambda x: x["rows"][2].update(supers=[])),
        ("missing-source-class-row", lambda x: x["rows"].pop(1)),
        ("extra-class-row", lambda x: x["rows"].append(dict(iri=P + "Foreign", supers=[]))),
        ("duplicate-class-row", lambda x: x["rows"].append(copy.deepcopy(x["rows"][0]))),
        ("foreign-superclass", lambda x: x["rows"][0]["supers"].append(P + "Foreign")),
        ("self-superclass", lambda x: x["rows"][0]["supers"].append(P + "A")),
        ("local-name-misbinding", lambda x: x["rows"][0].update(iri=":A")),
    ]:
        payload = copy.deepcopy(BASE_CANDIDATE)
        action(payload)
        mutants[label] = payload
        check(label, source(BASE), payload, 1)
    reordered = copy.deepcopy(BASE_CANDIDATE)
    reordered["rows"].reverse()
    check("signature-order-independent", source(BASE), reordered)
    check("changed-source-inclusion", source(BASE + " SubClassOf(:B :A)"), BASE_CANDIDATE, 1)
    check("changed-source-signature", source(BASE + " Declaration(Class(:Fresh))"), BASE_CANDIDATE, 1)
    check("changed-source-inconsistency", source(BASE + " SubClassOf(owl:Thing owl:Nothing)"), BASE_CANDIDATE, 1)

    signatures = [
        ("declaration-only-satisfiable", source(COVER + " Declaration(Class(:A))"), candidate([(P + "A", [])])),
        ("declaration-unsatisfiable", source(COVER + " Declaration(Class(:A)) SubClassOf(:A owl:Nothing)"),
         candidate([(P + "A", None)])),
        ("standard-full-builtin-declarations", source(COVER +
          f" Declaration(Class(<{OWL}Thing>)) Declaration(Class(<{OWL}Nothing>))"), candidate([])),
        ("standard-aliased-builtin-declarations", source(COVER +
          " Declaration(Class(o:Thing)) Declaration(Class(o:Nothing))", f"Prefix(o:=<{OWL}>)"), candidate([])),
        ("ordinary-builtin-looking-declaration", source(COVER + " Declaration(Class(<owl:Nothing>))"),
         candidate([("owl:Nothing", [])])),
        ("ordinary-builtin-looking-unsatisfiable", source(COVER +
          " Declaration(Class(<owl:Nothing>)) SubClassOf(<owl:Nothing> owl:Nothing)"),
         candidate([("owl:Nothing", None)])),
        ("declaration-aliases", source(COVER + " Declaration(Class(:A)) Declaration(Class(q:A))",
          f"Prefix(q:=<{P}>)"), candidate([(P + "A", [])])),
        ("declaration-whitespace", source(COVER + " Declaration ( Class ( :A ) )"), candidate([(P + "A", [])])),
        ("annotated-declaration", source(COVER +
          ' Declaration(AnnotationProperty(:note)) Declaration(Annotation(:note "ignored") Class(:A))'),
         candidate([(P + "A", [])])),
        ("annotation-does-not-add-class", source(COVER +
          ' Declaration(AnnotationProperty(:note)) AnnotationAssertion(:note :a :Ghost)'), candidate([])),
        ("tautology-retains-source-class", source(COVER + " SubClassOf(:A :A)"), candidate([(P + "A", [])])),
    ]
    for label, text, payload in signatures:
        check(label, text, payload)
    inconsistent = source(COVER + " Declaration(Class(:A)) SubClassOf(owl:Thing owl:Nothing)")
    check("inconsistent-complete-signature", inconsistent, candidate([(P + "A", None)], False))
    check("inconsistent-missing-signature-rejected", inconsistent, candidate([], False), 1)
    check("inconsistent-source-with-no-classes", source(COVER + " SubClassOf(owl:Thing owl:Nothing)"), candidate([], False))
    check("wrong-format", source(BASE), {**BASE_CANDIDATE, "format": "wrong"}, 3)
    check("unsupported-source", source(BASE + ' DataPropertyAssertion(:d :a "x")'), BASE_CANDIDATE, 3)
    check("missing-cover", source("Declaration(Class(:A))"), candidate([(P + "A", [])]), 3)
    run("missing-source-file", [checker, work / "missing.ofn", cert], 2)
    run("missing-candidate-file", [checker, src, work / "missing.json"], 2)
    bad_json = work / "malformed.json"
    bad_json.write_text("{")
    run("malformed-candidate", [checker, src, bad_json], 3)
    run("wrong-argument-count", [checker, src], 2)

    direct_count = len(records)
    if km:
        mode = dict(KM_FINITE_COVER_CHECK="1", KM_FINITE_COVER_CHECKER=str(checker),
                    KM_FINITE_COVER_CHECK_BUDGET_S="30")

        def production(label, source_path, code=0, overrides=None, options=None):
            return run(label, [km, "classify", *(options or []), source_path], code,
                       {**mode, **(overrides or {})})

        def classification(payload):
            consistent = payload["consistent"]
            pairs = []
            unsat = []
            if consistent:
                for row in payload["rows"]:
                    if row["supers"] is None:
                        unsat.append(row["iri"])
                    else:
                        pairs.extend([[row["iri"], b] for b in row["supers"]])
            else:
                unsat = [row["iri"] for row in payload["rows"]]
            return dict(consistent=consistent, subsumptions=sorted(pairs), unsatisfiable=sorted(unsat), dropped=0)

        def assert_classification(p, payload):
            result = json.loads(p.stdout)
            result["subsumptions"].sort()
            result["unsatisfiable"].sort()
            assert result == classification(payload), result
            assert "accepted original-source classification" in p.stderr

        assert_classification(production("production-complete", src), BASE_CANDIDATE)
        legacy = production("production-opt-in-off-preserves-default", src,
                            overrides={"KM_FINITE_COVER_CHECK": "0", "KM_FINITE_COVER_CHECKER": str(work / "missing-checker")})
        legacy_json = json.loads(legacy.stdout)
        expand = lambda iri: P + iri[1:] if iri.startswith(":") else iri
        legacy_json["subsumptions"] = sorted([[expand(a), expand(b)] for a, b in legacy_json["subsumptions"]])
        legacy_json["unsatisfiable"] = sorted(map(expand, legacy_json["unsatisfiable"]))
        assert legacy_json == classification(BASE_CANDIDATE)
        assert "accepted original-source classification" not in legacy.stderr
        for label, text, payload in signatures:
            if label == "tautology-retains-source-class":
                # Production conformance additionally requires declarations;
                # the independent direct-semantics parser does not.
                text = source(COVER + " Declaration(Class(:A)) SubClassOf(:A :A)")
            assert_classification(production("production-" + label, write_source("production-" + label, text)), payload)
            if label == "ordinary-builtin-looking-unsatisfiable":
                assert_classification(production("production-full-iri-output-preserves-ordinary-builtin-name",
                    write_source("production-full-iri-output", text), options=["--iris", "full"]), payload)
        assert_classification(production("production-inconsistent", write_source("production-inconsistent", inconsistent)),
                              candidate([(P + "A", None)], False))
        production("production-no-cover", write_source("production-no-cover", source("Declaration(Class(:A))")), 3)
        production("production-unsupported", write_source("production-unsupported", source(BASE +
                   ' Declaration(DataProperty(:d)) DataPropertyAssertion(:d :a "x")')), 3)
        production("production-missing-checker", src, 3, {"KM_FINITE_COVER_CHECKER": str(work / "missing-checker")})
        production("production-forced-route-refused", src, 3, {"KM_ROUTE": "cb"})
        production("production-invalid-time-budget-refused", src, 3, {"KM_FINITE_COVER_CHECK_BUDGET_S": "invalid"})
        production("production-lenient-refused", src, 3, {"KM_LENIENT": "1"})

        def script(label, body):
            path = work / (label + ".py")
            path.write_text(f"#!{sys.executable}\n" + body + "\n")
            path.chmod(0o755)
            return str(path)

        fake_checks = [
            ("malformed-checker-output", "print('not-json')", 3),
            ("checker-declined", "raise SystemExit(3)", 3),
            ("checker-rejected", "raise SystemExit(1)", 3),
            ("checker-negative-acceptance", "print('{\"format\":\"owl-finite-cover-publication-v1\",\"accepted\":false}')", 3),
            ("checker-wrong-format", "print('{\"format\":\"other\",\"accepted\":true}')", 3),
            ("checker-extra-field", "print('{\"format\":\"owl-finite-cover-publication-v1\",\"accepted\":true,\"extra\":1}')", 3),
        ]
        for label, body, code in fake_checks:
            production("production-" + label, src, code, {"KM_FINITE_COVER_CHECKER": script(label, body)})
        production("production-checker-timeout", src, 124,
                   {"KM_FINITE_COVER_CHECKER": script("timeout", "import time\ntime.sleep(10)"),
                    "KM_FINITE_COVER_CHECK_BUDGET_S": "0.02"})

        # A wrapper changes the actual private candidate/source consumed by
        # the real Lean checker; the Rust publication must then be withheld.
        for label, mutation in [
            ("candidate-missing-row", "p['rows'].pop()"),
            ("candidate-missing-inclusion", "p['rows'][0]['supers']=[]"),
            ("candidate-false-inclusion", "p['rows'][1]['supers']=[p['rows'][0]['iri']]"),
            ("candidate-extra-row", "p['rows'].append({'iri':'urn:Foreign','supers':[]})"),
        ]:
            body = ("import json, os, sys\nsrc, path = sys.argv[1:]\np=json.load(open(path))\n" + mutation +
                    f"\njson.dump(p,open(path,'w'))\nos.execv({str(checker)!r}, [{str(checker)!r}, src, path])")
            production("production-" + label, src, 3, {"KM_FINITE_COVER_CHECKER": script(label, body)})
        original = src.read_text()
        body = ("import os, sys\nsrc, path = sys.argv[1:]\ns=open(src).read()\n" +
                "s=s.rsplit(')',1)[0]+' SubClassOf(owl:Thing owl:Nothing))'\nopen(src,'w').write(s)\n" +
                f"os.execv({str(checker)!r}, [{str(checker)!r}, src, path])")
        production("production-source-snapshot-tampered", src, 3, {"KM_FINITE_COVER_CHECKER": script("source-tamper", body)})
        assert src.read_text() == original, "checker was given the user's mutable source instead of a private snapshot"
        for option in ["--realize", "--properties", "--top", "--data-properties", "--values", "--different"]:
            production("production-refuses-" + option[2:], src, 3, options=[option])
        production("production-refuses-model-export", src, 3, options=["--export-model", str(work / "model.json")])
        xml = work / "converted-input.owl"
        xml.write_text('<?xml version="1.0"?><Ontology xmlns="http://www.w3.org/2002/07/owl#">'
                       '<SubClassOf><Class IRI="http://www.w3.org/2002/07/owl#Thing"/>'
                       '<ObjectOneOf><NamedIndividual IRI="urn:a"/></ObjectOneOf></SubClassOf></Ontology>')
        # Source conversion is outside this new certification boundary.
        p = subprocess.run([str(km), "classify", str(xml)], capture_output=True, text=True, timeout=45,
                           preexec_fn=limits, env={**env, **mode})
        records.append(dict(test="production-refuses-converted-input", exit_code=p.returncode,
                            stdout=p.stdout, stderr=p.stderr))
        save()
        assert p.returncode != 0 and not p.stdout.strip(), p.stdout

    print(f"{len(records)} checks passed: {direct_count} native candidate checks, {len(records)-direct_count} production checks")


if __name__ == "__main__":
    main()
