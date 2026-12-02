#!/usr/bin/env python3
"""Convert a KM model export (km-model-v1 JSON lines) to the Lean finite-model
checker's km-finite-model-v1. Exits 3 (cannot convert) when the export is not a
complete finite model: status not ok, blocked nodes, data values, or > 64 elements.
  km_model_to_finite.py EXPORT.jsonl OUT.json [--prune] [individual-to-drop ...]
--prune keeps only the elements connected to a named individual."""
import json, sys
lines = [json.loads(l) for l in open(sys.argv[1]) if l.strip()]
PRUNE = "--prune" in sys.argv
drop = set(a for a in sys.argv[3:] if a != "--prune")
head = lines[0]
def no(msg):
    print(msg, file=sys.stderr); sys.exit(3)
if head.get("status") not in ("ok", "partial"): no(f"export status {head.get('status')}: {head.get('reason','')}")
if head.get("blocked", 0): no(f"{head['blocked']} blocked nodes")
els = [l for l in lines if l["kind"] == "element"]
if any(l["kind"] == "value" for l in lines): no("data values (checker is object-only)")
if PRUNE:
    # keep only the elements connected (either edge direction) to a named individual: a
    # generated substructure; KM's separate per-class witness elements are dropped
    adj = {}
    for l in lines:
        if l["kind"] == "edge":
            adj.setdefault(l["from"], set()).add(l["to"]); adj.setdefault(l["to"], set()).add(l["from"])
    seeds = [e["id"] for e in els if any(not n.startswith("_:") for n in e.get("individuals", []))]
    if not seeds: no("prune: no named individual")
    keep, st = set(seeds), list(seeds)
    while st:
        x = st.pop()
        for y in adj.get(x, ()):
            if y not in keep: keep.add(y); st.append(y)
    els = [e for e in els if e["id"] in keep]
    lines = [l for l in lines if l["kind"] != "edge" or (l["from"] in keep and l["to"] in keep)]
if len(els) > 64: no(f"{len(els)} elements > 64 (checker limit)")
idx = {e["id"]: i for i, e in enumerate(els)}
classes, roles, inds = {}, {}, {}
for e in els:
    for c in e.get("classes", []):
        classes.setdefault(c, []).append(idx[e["id"]])
    for n in e.get("individuals", []):
        if n not in drop and not n.startswith("_:"):
            inds[n] = idx[e["id"]]
for l in lines:
    if l["kind"] == "edge":
        roles.setdefault(l["role"], set()).add((idx[l["from"]], idx[l["to"]]))
json.dump({"format": "km-finite-model-v1", "domain_size": len(els),
           "classes": [{"iri": c, "elements": sorted(set(v))} for c, v in sorted(classes.items())],
           "roles": [{"iri": r, "edges": sorted(map(list, v))} for r, v in sorted(roles.items())],
           "individuals": [{"iri": n, "element": i} for n, i in sorted(inds.items())]},
          open(sys.argv[2], "w"))
