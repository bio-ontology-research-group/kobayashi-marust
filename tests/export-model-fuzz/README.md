# Exports of random ontologies, judged outside KM

`km classify --export-model` writes a model of the ontology. KM checks each
structure before it writes it (`docs/MODEL-EXPORT.md`, "Checked before
publication"). This directory tests that statement with a checker that shares
no code with KM.

| file | what it is |
|---|---|
| `gen.py` | random small ontologies: unions, existentials, inverses, cardinalities, role chains, individuals, self-restrictions, and data properties (mode `data`) |
| `model_check.py` | reads an ontology in functional syntax and an export file with its own parser and says `MODEL`, `WRONG`, `UNVERIFIED`, `REFUSED`, `INCONSISTENT` or `UNSUPPORTED` |
| `fuzz.py` | runs one or two `km` binaries on N generated ontologies, on the default route and with `KM_ROUTE=ht_bridge`, and judges every export |
| `sum.py` | adds up the counters of several runs |

    python3 fuzz.py target/release/km 500 1 WORKDIR            # one binary
    python3 fuzz.py NEW/km 500 1 WORKDIR OLD/km                # also: classification output of NEW against OLD
    python3 sum.py LOG...

A correct KM gives no `WRONG`, no `UNVERIFIED`, no `CRASH`, no `NOFILE`
outside the `data` mode with `KM_ROUTE=ht_bridge` (where KM refuses some
datatype combinations as a whole), and the same classification output on
both routes. `MODEL` means: `"status"` is `ok` or `partial`, `"checked"` is
true, no element is blocked, and every axiom of the ontology holds on the
written elements and edges. `model_check.py` reads no data values: for an
ontology with data axioms it accepts only a refusal.

Release 2.1.3 fails this test: of 1,200 exports (600 ontologies, two routes)
354 were written unchecked, 6 runs stopped with "index out of bounds" and 12
did not end in 40 s.
