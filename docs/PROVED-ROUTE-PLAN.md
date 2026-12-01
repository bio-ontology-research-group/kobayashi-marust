# Plan: a proved sound and complete route for `km classify` and the Protégé plugin

Request (Robert, 2026-11-28): the `km classify` route and the plugin route
must be proved sound and complete.

## Measurements of the proved Lean procedure (2026-11-28)

`km-owl-reference --procedure sroiq-general` (the procedure with the
completeness proof), one consistency test each, 120 s limit:

| Input | Size | Result |
|---|---|---|
| reference fixtures, `gap.ofn` | < 1 KB | answers in 0.1 s |
| `bench-corpus/pizza.ofn` | 39 KB | refused at admission (syntax, role, Self or datatype check) |
| `bench-corpus/paper5.ofn` | 22 KB | killed after 81 s at 71 GB memory |
| `bench-corpus/mie.ofn` | 124 KB | failed after 76 s at 67 GB memory |
| `protege/scratch/negrepro/a30.ofn` | 5.5 MB | no answer in 120 s |

Classification needs one such test per class and per class pair.

## Design

1. The Rust engine computes the classification as now.
2. Every published bit is checked by a Lean checker against the original
   input (existing `GeneralPublication.checkPublication`, proved exact).
3. When the check declines or rejects, the proved Lean decider computes that
   bit. On admitted inputs it always answers (completeness), so the route
   publishes the exact classification or nothing.
4. Inputs outside the proved domain are refused with a message, not answered
   by the unproved engine.

Soundness of the route follows from the checker; completeness from the total
decider. Speed depends on how often step 3 is needed.

## Lean work

1. State SROIQ regularity on OWL syntax (property axioms, inverses,
   equivalences, transitivity, symmetry, reflexivity) and prove it implies the
   clause-level `HKSRegular` of every translation (chain provenance and
   coverage through `anonOff`, `duOff`, `roleOff`, `nomOntD`, `objOntK`,
   `kbTBox`, `SRIQT.run`, `roleCls`).
2. The same for simple roles in number restrictions and for supported data
   ranges.
3. Invariance: the class-assertion extensions used for unsatisfiability and
   subsumption tests stay admitted.
4. `decidePublication`: total and exact classification on the admitted
   domain; executable mode in `km-owl-general-publication`.

## Coverage gaps inside OWL 2 DL / SROIQ(D) still refused by the proved procedure

- disjoint, irreflexive and asymmetric object properties; `ObjectHasSelf`
  only through the separate Self route
- `HasKey` (queries require `noKey`)
- `xsd:pattern` and other facets outside `drSupported`
- number restrictions on roles with a reflexive sub-role (`countingSimpleB`
  counts an empty chain as complex; SROIQ does not)
- whatever makes `pizza.ofn` fail admission (not yet diagnosed)

## Rust and Java work

- `km classify` proved mode (flag first; default once speed allows), refusing
  outside the domain.
- The plugin passes the proved mode and shows refusals; other `OWLReasoner`
  methods are refused in proved mode until each has its own proof.
