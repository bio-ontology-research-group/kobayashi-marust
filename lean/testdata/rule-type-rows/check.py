#!/usr/bin/env python3
"""Type-query transport through the real Lean executable.

Every native process has a 3 GiB address-space limit and a 15 second timeout.
The runtime reserves over 2 GiB before reading an ontology, so a 2 GiB limit
cannot initialize it. No unconstrained model enumeration is used here.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import subprocess

HERE = Path(__file__).resolve().parent
IRI = "http://example.org/rule-types/"
THING = "http://www.w3.org/2002/07/owl#Thing"
NOTHING = "http://www.w3.org/2002/07/owl#Nothing"


def child_limits():
    resource.setrlimit(resource.RLIMIT_AS, (3 * 1024**3, 3 * 1024**3))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path)
    args = parser.parse_args()
    checker = args.checker.resolve()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_STACK_SIZE_KB="65536", MALLOC_ARENA_MAX="2")

    def run(source, C, a, *options, code=0):
        result = subprocess.run(
            [str(checker), "--procedure", "sroiq-c2a", "--type", C, a,
             *map(str, options), str(source)],
            text=True, capture_output=True, timeout=15, env=env, preexec_fn=child_limits,
        )
        assert result.returncode == code, (source, C, a, options, result.returncode,
                                          result.stdout, result.stderr)
        return result.stdout

    def verdict(source, C, a, expected, *options):
        assert json.loads(run(source, C, a, *options)) == {
            "format": "owl-type-v1", "class": C, "individual": a, "entailed": expected,
        }
        print(f"passed {source.name}: {C}({a}) = {expected}", flush=True)

    empty = HERE / "empty-domain.ofn"
    fresh = IRI + "fresh"
    # The source rule Thing(x) -> B(x) ranges over an empty named domain.
    # A query-only individual must not make the rule fire.
    verdict(empty, IRI + "B", fresh, False)
    verdict(empty, THING, fresh, True)
    verdict(empty, NOTHING, fresh, False)
    assert run(empty, IRI + "B", fresh, "--check").strip() == "accepted"
    ix = run(empty, IRI + "B", fresh, "--print-index")
    assert any(line.startswith("nominal ") and line.endswith(" " + fresh) for line in ix.splitlines())

    # False answers use fixed model hints. Reusing these files also tests
    # exact query/source binding against the previously certified hint route.
    prior = HERE.parent / "rule-hint-rows"
    base = "http://example.org/rule-rows/"
    verdict(prior / "named.ofn", base + "C", base + "a", False,
            "--hint", prior / "nontype.hint")
    key = HERE.parent / "sroiq-hint" / "key-one.ofn"
    verdict(key, "http://ex/Q", "http://ex/a", False,
            "--hint", prior / "key-nontype.hint")

    # Positive result for an inconsistent source, including actual Nothing.
    verdict(HERE / "clash.ofn", NOTHING, IRI + "a", True)
    # Thing on ordinary sources also takes the semantic built-in transport.
    verdict(HERE / "ordinary.ofn", THING, fresh, True)
    run(prior / "data-key.ofn", IRI + "B", fresh, code=3)
    print("passed query inspection and unsupported data-key refusal", flush=True)


if __name__ == "__main__":
    main()
