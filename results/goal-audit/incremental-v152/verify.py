#!/usr/bin/env python3
"""Recompute the published v1.5.2 incremental metrics; do not rerun benchmarks."""
import argparse
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import urllib.request

TAG = "v1.5.2"
REPOSITORY = "bio-ontology-research-group/kobayashi-marust"
RELEASE_COMMIT = "860d2a41861554c4ec2966d961781b87c6c732ee"
IMPLEMENTATION_COMMIT = "1f4fb91e61ae072aa64ad6d8ca58732a77e90a59"
EXPECTED = {
    "BENCHMARKS.md": "192f818d64c6922229bd27a01a55533439494f763a1866262fde86751ed684ec",
    "build-completion.json": "63fb6097b453f8a6500b3dc3eae4dba83b39af3f0a8a3b1b7d5672f548483aa1",
}


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path,
                        default=Path(".work/goal-audit/incremental-v152"))
    args = parser.parse_args()
    directory = args.evidence_dir
    directory.mkdir(parents=True, exist_ok=True)
    for name in (*EXPECTED, "SHA256SUMS"):
        if not (directory / name).exists():
            subprocess.run(["gh", "release", "download", TAG, "--repo", REPOSITORY,
                            "--pattern", name, "--dir", str(directory)], check=True)
    tag = git("cat-file", "-p", TAG)
    url = next(line.split(": ", 1)[1] for line in tag.splitlines()
               if line.startswith("KM-Release-Manifest:"))
    manifest_path = directory / "manifest.json"
    if not manifest_path.exists():
        with urllib.request.urlopen(url, timeout=30) as response:
            manifest_path.write_bytes(response.read())
    manifest_bytes = manifest_path.read_bytes()
    assert hashlib.sha256(manifest_bytes).hexdigest() == url.split("/")[-2]
    manifest = json.loads(manifest_bytes)
    assert manifest["tag"] == TAG
    assert git("rev-parse", TAG + "^{}") == manifest["commit"] == RELEASE_COMMIT
    assert not git("diff", "--name-only", IMPLEMENTATION_COMMIT, RELEASE_COMMIT,
                   "--", "engine", "lean", "protege")
    manifest_hashes = {a["name"]: a["sha256"] for a in manifest["assets"]}
    sums = dict((line.split()[1], line.split()[0])
                for line in (directory / "SHA256SUMS").read_text().splitlines())
    for name, expected in EXPECTED.items():
        assert hashlib.sha256((directory / name).read_bytes()).hexdigest() == expected
        assert manifest_hashes[name] == sums[name] == expected
    data = json.loads((directory / "build-completion.json").read_text())
    assert data["release_commit"] == RELEASE_COMMIT
    assert data["native_implementation_commit"] == IMPLEMENTATION_COMMIT
    assert data["java_implementation_commit"] == IMPLEMENTATION_COMMIT
    result = {"release_commit": RELEASE_COMMIT, "evidence_sha256": EXPECTED, "paths": {}}
    for name, path in data["benchmark"]["paths"].items():
        ratios, sessions, baseline_ratios = [], [], []
        checks = 0
        for case in path["cases"]:
            assert not case["binding_errors"]
            assert not case["semantics"]["differences"]
            checks += case["semantics"]["available_arm_revisions_checked"]
            if not case["candidate_complete"]:
                continue
            times = case["whole_session_times"]
            ratio = (statistics.median(times["candidate_retained"]["seconds"])
                     / statistics.median(times["candidate_fresh"]["seconds"]))
            assert ratio < 1
            sessions.append(ratio)
            for cell in case["cells"]:
                if cell["revision"] == 0:
                    continue
                times = cell["wall"] if name == "cli" else cell["reasoner_work"]
                retained = times["candidate_retained"]["seconds"]
                fresh = times["candidate_fresh"]["seconds"]
                assert len(retained) == len(fresh) == 5
                ratio = statistics.median(a / b for a, b in zip(retained, fresh))
                assert ratio < 1
                ratios.append(ratio)
                if case["four_arm_complete"]:
                    baseline = times["released_baseline_retained"]["seconds"]
                    assert len(baseline) == 5
                    baseline_ratios.append(statistics.median(
                        a / b for a, b in zip(retained, baseline)))
        strategies = {}
        for row in data["observed_incremental_receipts"]["paths"][name]:
            if row["revision"] == 0:
                continue
            for strategy, count in row["arms"].get("candidate_retained", {}).get("strategies", {}).items():
                strategies[strategy] = strategies.get(strategy, 0) + count
        assert strategies.get("full_classify", 0) == 0
        assert len(path["cases"]) == 80 and len(ratios) == 632 and len(sessions) == 79
        assert sum(strategies.values()) == 3160 and checks == 3555
        result["paths"][name] = {
            "scheduled_cases": 80,
            "successful_update_cells": len(ratios),
            "median_paired_update_ratio": statistics.median(ratios),
            "max_paired_update_ratio": max(ratios),
            "successful_sessions": len(sessions),
            "median_session_median_ratio": statistics.median(sessions),
            "max_session_median_ratio": max(sessions),
            "available_answer_checks": checks,
            "observed_update_strategy_counts": strategies,
            "uncompleted_cases": path["missing_or_failed_cases"],
            "baseline_retained_update_cells": len(baseline_ratios),
            "baseline_retained_cells_faster": sum(r < 1 for r in baseline_ratios),
            "median_ratio_against_baseline_retained": statistics.median(baseline_ratios),
        }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
