# W3C OWL 2 test cases

The OWL Working Group's test cases, as archived by W3C on 2009-11-18
(`all.rdf`, from https://www.w3.org/2009/11/owl-test/all.rdf; the original
wiki at owl.semanticweb.org is gone). `extract.py all.rdf cases` unpacks each
of the 489 tests into `cases/<test>/` (premise, conclusion or non-conclusion
ontology in each syntax the test gives, imported ontologies, `test.json`) and
writes `cases/index.json` and `cases/index.tsv`.

KM is checked on the tests of species DL with the direct semantics:

| test kind | approved | how |
|---|---:|---|
| consistency | 169 | `km classify --lines` and the plugin's `isConsistent` |
| inconsistency | 97 | the same |
| positive entailment | 75 | the plugin's `isEntailed(conclusion)` |
| negative entailment | 9 | the plugin's `isEntailed(non-conclusion)` is false |

An answer that contradicts a test is wrong. A refusal, a timeout, or a
"consistent" answer with dropped axioms (`DROPPED > 0`, which KM publishes as
an answer for a weaker ontology, not as a claim) counts as declined.

## Results (2026-12-03)

Approved tests, species DL, direct semantics.

**Command line** (`run_cli.py`, one run per premise syntax, 60 s each):

| km | functional syntax: right / declined | RDF/XML: right / declined | wrong |
|---|---|---|---:|
| 1.9.1 | 50 / 10 | 11 / 235 | 0 |
| 1.9.2 | 52 / 8 | 210 / 36 | 0 |
| main after 1.9.2 | 58 / 2 | 235 / 11 | 0 |

**Through the OWL API** (`Owl2Conformance.java`, the plugin's OWLReasoner;
the OWL API reads the files, 60 s per test):

| reasoner | pass | wrong | declined | timeout |
|---|---:|---:|---:|---:|
| KM 1.9.1 plugin | 339 | 0 | 11 | 0 |
| KM 1.9.2 plugin | 344 | 0 | 5 | 1 |
| KM main after 1.9.2 | 345 | 0 | 5 | 0 |
| HermiT 1.4.5 | 345 | 0 | 1 | 4 |

of 350 approved test runs (169 + 97 + 75 + 9). HermiT is run as a check of the
harness and the expected answers; it agrees with every test it answers.

What changed after 1.9.2:

- Keys with data properties in functional syntax with the document's own
  prefixes (New-Feature-Keys-001 to 006): the finite data-rule gate read only
  full IRIs and refused; it now reads a full-IRI copy.
- RDF/XML: the OWL 1 compatibility rules of the mapping (`owl:DataRange`,
  symmetric/transitive/inverse-functional properties as object properties),
  one blank-node class expression used in several places, one-member
  intersections and unions, untyped `owl:oneOf` lists, the built-in top and
  bottom properties, `owl:NamedIndividual` on a blank node, and unreferenced
  class expressions and annotation reifications (no logical content).

What changed in 1.9.2:

- RDF/XML and Turtle input: an anonymous ontology header (`<owl:Ontology/>`,
  in 190 of the test files) made km refuse the whole file. Also read now:
  anonymous individuals, `owl:AllDisjointClasses`, `owl:AllDisjointProperties`,
  boolean and enumeration definitions on a named class
  (`:C owl:intersectionOf ( ... )`), unqualified min/max cardinality on a data
  property (it was read as an object restriction, and km then rejected the
  input for a property used as both kinds). Patches in
  `engine/vendor/horned-owl-1.4.0/src/io/rdf/reader.rs`, marked `KM patch`.
- `owl:rational` literals (`"1/2"^^owl:rational`) are values: equal to
  `"0.5"^^xsd:decimal` (New-Feature-Rational-002). Before, km left them opaque
  and published a "consistent" answer with dropped axioms.
- The plugin answers entailment of axioms with anonymous individuals (rolled
  up into class expressions, `AnonymousQueryRollup`).

Still declined (approved tests): New-Feature-Keys-007 (a key value of an
anonymous individual; the key gate refuses value-generating class
expressions), `rdf:XMLLiteral` values that are not in canonical form
(WebOnt-miscellaneous-202 to 204; KM follows the OWL 2 datatype map, whose
XMLLiteral lexical space is canonical XML), an unresolved `owl:imports` on the
command line (WebOnt-imports-011), the RDF/XML file of New-Feature-Rational-002
and -003 (its list ends in `rdf:` instead of `rdf:nil`), undeclared properties
in WebOnt-miscellaneous-001/002 and WebOnt-I5.3-011, an anonymous ontology
annotated with `owl:backwardCompatibleWith` (WebOnt-backwardCompatibleWith-002),
and a functional-syntax file that rebinds the standard `xsd:` prefix
(FS2RDF-no-builtin-prefixes-ar; KM rejects this). The command line takes over
60 s on WebOnt-description-logic-661 (HermiT 0.05 s).

## Tests

- `engine/tests/owl2_conformance.rs`: every consistency and inconsistency test
  (approved, proposed, unlabelled) on the command line, each syntax. Fails on a
  wrong answer, or when a test in `expected-cli.txt` is no longer answered.
- `protege/src/test/java/.../Owl2ConformanceTest.java`: the same tests and the
  entailment tests through the plugin. Fails on a wrong answer, or when a test
  in `expected-plugin.txt` no longer passes.

Reproduce the tables: `python3 run_cli.py KM cases out.tsv 60`, and
`java -cp <test classpath> org.bioontology.kobayashimarust.protege.Owl2Conformance cases out.tsv km|hermit 60`.

The test cases are W3C material (W3C Software and Document License).
