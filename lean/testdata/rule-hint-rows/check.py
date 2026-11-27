#!/usr/bin/env python3
"""Regression checks of ordinary DL-safe rule rows, against the real Lean checker.

Hints are fixed test inputs, never trusted expected answers. In particular,
the rule A(x) -> B(x) holds only on the source's named individuals, so an
anonymous A outside B is a valid countermodel even when A(a) entails B(a).
"""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
IRI = "http://example.org/rule-rows/"
THING = "http://www.w3.org/2002/07/owl#Thing"
NOTHING = "http://www.w3.org/2002/07/owl#Nothing"
CASES = [
    ("consistent", "consistent"),
    ("nontype", f"nontype {IRI}C {IRI}a"),
    ("nonsame", f"nonsame {IRI}a {IRI}b"),
    ("nonsub", f"nonsub {IRI}A {IRI}B"),
    ("nondiff", f"nondiff {IRI}a {IRI}a"),
    ("nonrole", f"nonrole {IRI}r {IRI}a {IRI}b"),
    ("nonnrole", f"nonnrole {IRI}s {IRI}a {IRI}b"),
    ("nonsubs", f"nonsubs {IRI}A {IRI}B {IRI}C"),
    ("nontypes", f"nontypes {IRI}a {IRI}C {IRI}D"),
    ("thing-subject", f"nonsub {THING} {IRI}B"),
    ("nothing-target", f"nonsub {IRI}A {NOTHING}"),
    ("nothing-type", f"nontype {NOTHING} {IRI}a"),
    ("nothing-types", f"nontypes {IRI}a {NOTHING} {IRI}C"),
    ("builtin-subs", f"nonsubs {THING} {IRI}B {NOTHING}"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    parser.add_argument("--work-dir", type=Path, default=HERE.parents[2] / ".work" / "rule-row-tests")
    args = parser.parse_args()
    checker = args.checker.resolve()
    args.work_dir.mkdir(parents=True, exist_ok=True)

    def run(source, *options, code=0):
        result = subprocess.run(
            [str(checker), "--procedure", "sroiq-hint", *map(str, options), str(source)],
            text=True, capture_output=True, timeout=30,
        )
        assert result.returncode == code, (options, result.returncode, result.stdout, result.stderr)
        return result

    def certified(source, row, hint):
        result = run(source, "--row", row, "--hint", hint)
        assert json.loads(result.stdout) == {"format": "owl-hint-v1", "row": row, "certified": True}

    with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
        work = Path(work)
        source = HERE / "named.ofn"
        for name, row in CASES:
            assert run(source, "--row", row, "--check").stdout.strip() == "accepted"
            certified(source, row, HERE / f"{name}.hint")

        # The query's fresh witness must not enter the DL-safe rule domain.
        row = f"nonsub {IRI}A {IRI}B"
        certified(HERE / "empty-named-domain.ofn", row, HERE / "empty-named-domain.hint")

        # Keys enter through the ordinary OWL parser rather than parseRules.
        key_source = HERE.parent / "sroiq-hint/key-one.ofn"
        certified(key_source, "nontype http://ex/Q http://ex/a", HERE / "key-nontype.hint")
        run(key_source, "--row", "nontype http://ex/P http://ex/a",
            "--hint", HERE / "key-nontype.hint", code=3)
        run(HERE / "data-key.ofn", "--row", "consistent", "--check", code=3)
        certified(HERE / "edge.ofn", f"nontype {IRI}C {IRI}a", HERE / "edge-nontype.hint")

        # The rule does fire for a source individual. Reusing a valid hint
        # cannot certify that a lacks its entailed B type.
        false_row = f"nontype {IRI}B {IRI}a"
        run(source, "--row", false_row, "--hint", HERE / "nontype.hint", code=3)

        # File requests have the same binding as inline rows and take
        # precedence over --row, as in the ordinary non-rule checker.
        row_file = work / "request.row"
        row_file.write_text(f"nontype\n{IRI}C\n{IRI}a\n")
        answer = json.loads(run(source, "--row-file", row_file, "--row", "consistent",
                                "--hint", HERE / "nontype.hint").stdout)
        assert answer["row"] == f"nontype {IRI}C {IRI}a" and answer["certified"] is True
        row_file.write_text(false_row)
        run(source, "--row-file", row_file, "--hint", HERE / "consistent.hint", code=3)

        # Arbitrary payloads and built-in names must not bypass the checker.
        forged = work / "forged.hint"
        forged.write_text("blocks 1\nty 0 999999\n")
        run(source, "--row", row, "--hint", forged, code=3)
        builtin = "nonsub " + IRI + "A http://www.w3.org/2002/07/owl#Thing"
        run(source, "--row", builtin, "--hint", HERE / "nonsub.hint", code=2)

        # Mixed batches preserve order, accept each valid row, reject a
        # forged model, and report malformed rows without certifying them.
        rows = [(row, (HERE / f"{name}.hint").read_text()) for name, row in CASES]
        rows += [(false_row, (HERE / "nontype.hint").read_text()),
                 (row, forged.read_text()), ("nonsub malformed", forged.read_text()),
                 (builtin, (HERE / "nonsub.hint").read_text())]
        batch = work / "mixed.batch"
        batch.write_text("".join(f"row {r}\n{h}\nend\n" for r, h in rows))
        answers = [json.loads(line) for line in run(source, "--batch", batch).stdout.splitlines()]
        assert len(answers) == len(rows), answers
        for i, answer in enumerate(answers):
            assert answer["pair"] == i and answer["row"] == rows[i][0], answer
            expected = "certified" if i < len(CASES) else "rejected" if i < len(CASES) + 2 else "declined"
            assert answer["result"] == expected, answer

    print(f"Rule query certification: {len(CASES) + 3} valid rows; row files, keys and edge axioms checked; false, forged and unsupported rows refused; mixed batch passed.")


if __name__ == "__main__":
    main()
