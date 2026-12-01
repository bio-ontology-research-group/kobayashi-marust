#!/usr/bin/env python3
"""Check (or, with --write, regenerate) lean/ContextCalculus/ELCommonSourceRecognizerCopy.lean.

The copy is the original recogniser after the header with exactly these
changes: the namespace, the `open` of the copied source semantics, and the
two `@[csimp]` proof steps that Lean 4.36 rejects (marked `-- 4.36:`).
docs/EL-RUST-REFINEMENT.md section 12.
"""
import pathlib, sys

root = pathlib.Path(__file__).resolve().parent.parent
orig = (root / "lean/ContextCalculus/ELCommonSourceRecognizer.lean").read_text()
header = (root / "tools/recognizer_copy_header.lean.txt").read_text()
dest = root / "lean/ContextCalculus/ELCommonSourceRecognizerCopy.lean"

body = orig[orig.index("namespace ContextCalculus.ELCommonSourceRecognizer\n"):]
subs = [
    ("namespace ContextCalculus.ELCommonSourceRecognizer\n",
     "namespace ContextCalculus.ELCommonSourceRecognizerCopy\n"),
    ("end ContextCalculus.ELCommonSourceRecognizer\n",
     "end ContextCalculus.ELCommonSourceRecognizerCopy\n"),
    ("open ContextCalculus.KMCommonRoutingSource\n",
     "open ContextCalculus.ELCommonSourceRecognizerCopy.Source\n"),
]
for f, h in (("collectRoleHalves", "roleHalfOf"), ("collectFillerHalves", "fillerHalfOf")):
    subs.append((
        f"      cases item <;> simp [{f}, {f}TR, {h}, ih]\n",
        f"      -- 4.36: `simp` no longer unfolds the `filterMap` step here\n"
        f"      rw [{f}TR, List.filterMap_cons, ← {f}TR, ← ih]\n"
        f"      cases item <;> rfl\n"))
for old, new in subs:
    if body.count(old) != 1:
        sys.exit(f"original changed: {old!r} occurs {body.count(old)} times")
    body = body.replace(old, new)
want = header + body
if "--write" in sys.argv:
    dest.write_text(want)
    print("written", dest)
elif dest.read_text() == want:
    print("OK: the copy is the original with the recorded changes")
else:
    sys.exit("MISMATCH: regenerate with --write and rebuild under both toolchains")
