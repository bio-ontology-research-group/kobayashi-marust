# Protégé plugin speed (branch goal/plugin-speed, after 1.9.0)

Through the Protégé plugin KM 1.9.0 took about 35 times as long as `km classify`
at the median of the ORE pool. Most of the median is the JVM and the OWL API
loading the file, which Protégé has already done before the reasoner starts.
This note covers what the plugin itself costs, what changed, and what is left.
Measurements: `results/benchmarks/2026-12-02-plugin-speed/`.

## Where the time went (1.9.0)

`KM_PLUGIN_TIMING=1` splits one classification into the plugin writing the
ontology as text for km (`serialize`), km's incremental session
(`native-session`) and building the Java hierarchy (`rebuild-hierarchy`). On
ore_ont_1886, one core, first reasoner in the JVM: 5.7 s writing, 10.1 s in
the session, 0.7 s building, against 2.0 s for `km classify` on the file.
Profiles (JFR) of the three parts:

1. **Writing.** The OWL API's functional-syntax renderer groups its output by
   entity: it sorts the signature, looks up and sorts every entity's axioms,
   finds a label for each comment line, and keeps a set of axioms already
   written. That grouping, not the text, was about two thirds of the writing
   time (on 1886 the writing fell from 5.8 to 2.1 s without it). The text was
   also a third comments and banners (92 MB against 62 MB for 1886).
2. **The session request.** Gson writes the source with HTML-safe escaping
   (every `<`, `>` and `=` as a six-byte escape sequence, 7 % more bytes on
   1886), and on a cold JVM its encoder takes 0.6 s for the 62 MB source of
   1886.
3. **km in lenient mode** (the plugin's default). `--lenient` ran the source
   rewrite three times on the same text and validated the rewritten text
   twice, because the conformance cache was switched off whenever unknown
   datatypes are free (lenient implies free). On 1886: 6.0 s lenient against
   2.9 s strict for the same text.
4. **The answer.** The session sent complete answers as a list of IRI pairs,
   each pair repeating both full IRIs (16.8 million pairs on ore_ont_10689),
   which Java read as one line and parsed string by string.
5. **Inconsistent ontologies.** After classifying an inconsistent revision in
   under 3 s, the session searched for a small inconsistency witness (to
   answer later edits without classifying) with a budget of ten times the
   classification plus 15 s, before publishing the answer. Through the plugin
   that is 15-60 s of waiting on inputs km answers in about 2 s.

## What changed

| change | where | what it saves |
|---|---|---|
| `FastFunctionalRenderer`: the OWL API's text for every axiom, in one pass, no grouping, comments or banners; canonical order by axiom hash code | plugin | writing: 5.7 to 3.0 s on 1886 (cold JVM), 28 to 14 s on 8486; also every file the plugin hands to km (realisation, properties, reductions) |
| request JSON written by hand (plain escaping) | plugin | about 0.3 s on 1886 (cold JVM); the request is 7 % smaller |
| conformance caches keyed by datatype mode, so they also work in lenient/free mode; lenient rewrite memoised (last two documents, byte-equal hits) | km | `km classify --lenient` on the 1886 text: 5.6 to 3.7 s; session init: 7.6 to 4.6 s |
| complete answers as an IRI list plus numeric rows (`KM_SESSION_RESULT=indexed`, set by the plugin; the pair list stays the default and is still read) | km + plugin | tens of times smaller answers on large taxonomies; most of the Java-side session time on 8486 and 10689 |
| `KM_INCR_WITNESS=off`, set by the plugin: no witness search before the first answer | km + plugin | ore_ont_1123 session 37.8 to 2.4 s; on IBEX inconsistent inputs lost 15-60 s |

None of this changes an answer. The plugin's classification snapshots
(`FullIriClassifier` output) are byte-identical to 1.9.0's on the eight
measured inputs, and on IBEX the plugin's answer equals `km classify`'s on
every one of the 1,686 ORE inputs both solve. The new text has the same lines
as the OWL API's minus comments; checked as multisets on 1886 and 8486. The
OWL API 4 build (Protégé 5) uses the same code; OWL API 5 streams axioms
without a copy through `axioms(Imports)`, found by reflection.

Defaults are unchanged for every other client: the session's answer format and
the witness search change only when the environment variables are set, and an
older `km` ignores them (the plugin reads both answer forms).

## What a user waits for

In Protégé the ontology is loaded already and the JVM is warm. The "warm" run
below is a second reasoner created in the same JVM, which is the closest the
benchmark runner gets to that; "edit" adds one `SubClassOf` and reclassifies
through the incremental session. Seconds, office workstation, one core:

| input | 1.9.0 warm | branch warm | 1.9.0 edit | branch edit |
|---|---:|---:|---:|---:|
| ore_ont_3978 (small) | 0.24 | 0.15 | 0.07 | 0.07 |
| ore_ont_8792 (medium) | 2.1 | 1.0 | 0.9 | 0.6 |
| ore_ont_1886 | 13.2 | 6.9 | 10.1 | 4.8 |
| ore_ont_8486 | 76 | 30 | 19 | 21 |
| ore_ont_10689 | 91 | 45 | 22 | 17 |

## The benchmark view (ORE pool, IBEX)

Same protocol as the 1.9.0 competitor run (one core, 240 s, 20 GiB, the
`FullIriClassifier` runner, which loads the file and reads every pair back).
The branch and 1.9.0 final, run in the same hours: 1,644 against 1,642
correctly solved inputs, none wrong; on the 1,642 both solve correctly, 15,230 s
against 18,250 s in total (−17 %) and a median of 4.27 s against 4.94 s.
Against the 1.9.0 row of the release notes (run the morning before, 4.04 s
median), the median is 0.2 s higher and the total 8 % lower: between runs the
JVM and OWL API share of the median moves by more than the plugin's own part.
Details: `results/benchmarks/2026-12-02-plugin-speed/README.md`.

## Not done, and why

- **Pipe instead of a temporary file, writing while km reads.** The session
  already reads its request from a pipe. With one core (the benchmark
  protocol) overlapping gains nothing.
- **A compact binary or interned input format.** After the changes above the
  text costs less than km's own parsing on the inputs measured; a second input
  format for km is a large surface for a small gain.
- **Lazy queries instead of reading the whole hierarchy.** Protégé asks for
  nodes lazily already; the benchmark runner reads every pair itself (its own
  sorting of 16.8 million pairs is most of the "read" column on 10689), and the
  plugin's part of it is under a third.
- **Strict instead of lenient by default, and the session's index for later
  edits.** Both cost time on the first answer (lenient still about 1.3 s more
  than strict on 1886; the session's preparation for later edits 1.7 s on
  1886, 10 s on 8486) and both are product decisions, not left-over waste.
- **The JVM and the OWL API loading the file** stay the floor of the
  benchmark: about 3.7 s at the ORE median on IBEX, as for ELK.
