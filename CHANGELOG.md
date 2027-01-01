# Changelog

## [2.1.7] - 2027-01-02

The method for very large ontologies, which 2.1.5 brought to Linux, now
also runs on macOS and Windows: on all three systems the plain
`km classify` starts again with the method when its usual settings will not
do. macOS does it the Linux way. Windows, which can neither replace a
process nor copy one, uses a waiting process and keeps the proved state in
a checked file during trial models. Uberon was timed on Linux only: the
Linux way in 45 minutes with 51 GB of memory, and with the Windows ways
switched on in 49 minutes with 40 GB of memory and a file of 16.6 GB; both
give the answer of 2.1.6, byte for byte. On macOS and Windows themselves the
method was run on small and medium ontologies in the build workflow, not on
Uberon. No answer changes against 2.1.6: on the regression sets (158 and 43
real ontologies, 4,492 small ones with known answers, also with the Windows
ways switched on), on OBO (205 of 213), BioPortal (1,226 of 1,239) and the
ORE pool (1,696 of 1,708) the same ontologies are solved with the same
answers.

### Added

- **The method for very large ontologies on macOS and Windows.** In 2.1.5
  only Linux started again with the method when the usual settings of
  `km classify` would not do; macOS went on the older way, and on Windows
  the method was not available. Now all three do the same
  (docs/LARGE-ONTOLOGIES.md, "Linux, macOS and Windows").
  - macOS replaces its process as Linux does, and now knows how much memory
    the machine has and how much the process holds, so the memory ceilings of
    `km classify` work there as on Linux.
  - Windows cannot replace a process: the `km classify` that is started
    starts a second `km` and waits, and starts a third when the second hands
    over. Input, output and exit code pass through.
  - Windows cannot copy a process for a trial model: the proved state is
    written to a file in the temporary directory, the trial runs in place,
    and the state is read back afterwards. Measured on Linux with this way
    switched on (`KM_HC_TRIAL=file`): Uberon in 48 minutes instead of 44,
    the same answer, 39 GB of memory instead of 51 GB, and a file of
    16.6 GB.
  - That file is not taken on trust: every megabyte of it is compared with
    a keyed check sum that KM keeps in memory, before it is used. A file
    that changed on the disk ends the method without an answer, and the
    older way gives it. The file is private, and Windows deletes it when the
    process ends, however it ends.
  - A run that was killed on Windows leaves its small temporary files; the
    next `km classify` removes them.
  - Windows reads the memory of the machine, of the process and of its job.
    A memory limit on an outer job (a container, a build runner) is passed
    on to the jobs KM makes for its own child processes, so they see it too.
  - Not measured on macOS or Windows hardware: there the tests of the method
    run on small ontologies in the build workflow only.

### Changed

- On macOS and Windows `km classify` now stops its first phase at a memory
  ceiling as on Linux (56 % of the memory it may use). Before, these systems
  reported no memory size, so the phase had no ceiling there.

### Known limits

- **Not timed on macOS or Windows hardware.** Every time and memory figure
  is from Linux. A Windows machine has another memory allocator and another
  file system, so its times will differ.
- **Windows: the state file.** It is as large as what KM has proved
  (16.6 GB for Uberon) and lies in the temporary directory (`%TMP%`, then
  `%TEMP%`). Set `%TMP%` to a local disk with that much room. If the file
  cannot be written or read back in full, the method gives no answer and KM
  goes on the older way.
- **Windows: memory limit of an outer job.** The code that passes the limit
  of an outer job on to KM's own jobs is compiled and type-checked for
  Windows but was not run inside such a job.
- **Windows: a hand-over that nobody takes costs 20 seconds.** The second
  process waits that long for the waiting process before it goes on with
  the usual settings. This happens when the waiting process was killed, or
  when a caller sets KM's internal hand-over variable by hand.
- **Windows: one case ends without an answer.** If the waiting process took
  the hand-over and then does nothing for ten minutes (it was suspended at
  that moment), the second process ends with exit code 1 and no answer,
  never with a partial one. Run the command again.

## [2.1.6] - 2027-01-01

Ontologies that use `rdf:langString` are answered under `--lenient` and
`--unknown-datatypes=free` (issue #15), with one reading of that datatype in
the engine and in the Protégé plugin. One wrong answer of 2.1.5 and earlier
is repaired: OWL/XML literals of `rdf:PlainLiteral` written as `text@tag`.
A large ABox is answered whatever the order of the axioms in the file
(issue #16: ITO from no answer within an hour to 4 s). In the plugin, a
class-level query no longer ignores the assertions when the ontology uses a
datatype outside the OWL 2 map (wrong answers, a few of them also in 2.1.5).
A query that is not OWL 2 DL is declined by the plugin instead of being
answered without the query, and so is a query on an ontology in which a
name is used as two kinds of property, where answers contradicted each
other (wrong answers, also in 2.1.5).
The plugin now refuses a `km` of another version.
On the regression sets (158 and 43 real ontologies, 4,492 small ones with
known answers), on OBO (205 of 213), BioPortal (1,226 of 1,239) and the ORE
pool (1,696 of 1,708) every answer that 2.1.5 gives is unchanged, and the
same ontologies are solved; Uberon takes 40 minutes and 52 GB, as before.

### Fixed

- **No answer for an ontology with `rdf:langString` under `--lenient` or
  `--unknown-datatypes=free` (issue #15).** `rdf:langString` is a datatype of
  RDF 1.1 and not of the OWL 2 datatype map (OWL 2 has `rdf:PlainLiteral`).
  The validator and the clause compiler treated it as unknown, but the step
  that reads unknown datatypes as `rdfs:Literal` where that is exact had it
  on its list of OWL 2 datatypes and left it in place. No engine could then
  read it: the hypertableau declined, and the consequence-based engine,
  left alone, did not finish once the ontology also had an enumeration of
  seven or more individuals. Example: `Form ⊑ ≥1 writtenRep.rdf:langString`
  (OntoLex-Lemon) beside `Modifier ⊑ {i1, ..., i7}`: 1,075 s, now 0.02 s; with
  eleven individuals no answer, now 0.02 s. LexInfo 3.0 and the PreMOn NomBank, PropBank and VerbNet ontologies
  with their imports: no answer in 120 s, now under 0.3 s each. The list is
  now the validator's own, so the two cannot differ again.
- **`rdf:langString` has one reading.** A third place, the check of data
  property assertions, read `rdf:langString` with its RDF 1.1 value space
  (the language-tagged strings) while the rest of KM read it as a free
  datatype. So `DataPropertyRange(p rdf:langString)` with
  `DataPropertyAssertion(p a "x")` was reported inconsistent under
  `--lenient`, but `A ⊑ ∃p.rdf:langString ⊓ ∀p.xsd:string` left `A`
  satisfiable. Now `rdf:langString` is in every place what any other datatype
  outside the OWL 2 map is: rejected without a flag (exit 2), and under
  `--lenient` or `--unknown-datatypes=free` an arbitrary set of data values,
  so only what holds under every reading is reported (both examples:
  consistent, `A` satisfiable). The same holds for `rdf:HTML`, `rdf:JSON` and
  the XSD names OWL 2 does not have (`xsd:date`, `xsd:duration`,
  `xsd:dayTimeDuration`, `xsd:QName`, ...), which were already read this way.
  To get the consequences of the RDF 1.1 value space, write it in OWL 2:
  `DataIntersectionOf(rdf:PlainLiteral DataComplementOf(xsd:string))`.
- **Protégé plugin: the same single reading of `rdf:langString`.** Two query
  shortcuts of the plugin took every integer to lie outside
  `rdf:langString`, and its check of stated ranges took it to be disjoint
  from every other datatype. With `DataPropertyRange(p rdf:langString)` the
  plugin reported `NegativeDataPropertyAssertion(p a "1"^^xsd:integer)` as
  entailed, and it timed out after 600 s on the ontology of issue #15. Now
  the plugin assumes nothing about the members of `rdf:langString`.

- **OWL/XML: a literal of `rdf:PlainLiteral` written as `text@tag` was read
  as the string `text@tag`.** Wrong answer, also in 2.1.5 and earlier. The
  lexical form of `rdf:PlainLiteral` is the string, `@`, and a language tag
  that may be empty, so `<Literal datatypeIRI="...#PlainLiteral">x@en</Literal>`
  is `"x"@en` and `...>x@</Literal>` is `"x"`. The OWL/XML reader kept the
  whole text as a plain string, so an ontology could be consistent in
  OWL/XML and inconsistent in functional syntax, or the reverse (four of
  eight small pairs in the review of this release). Now all syntaxes agree;
  functional syntax, Turtle and RDF/XML already followed the rule. Two
  spellings keep their reading: a text with `xml:lang` is the string itself,
  and a text without `@`, or without a well-formed language tag after the
  last `@`, is the plain string: version 3 of the OWL API wrote plain
  strings that way and many published files have it. The OWL API reads
  `x@en` as a plain string, so HermiT and Protégé differ from KM on such a
  file; in Protégé the plugin sees what the OWL API has read. See
  `docs/DATATYPES.md`.
- **Protégé plugin: a class-level query answered without the assertions
  although a datatype outside the OWL 2 map made them matter.** Wrong
  answer, in a narrower form also in 2.1.5 and earlier. For a query about
  classes (subsumption, satisfiability or the sub- and superclasses of a
  class expression, DL Query) the plugin leaves the assertions about
  individuals out when they cannot change the answer. A datatype outside the
  OWL 2 map (`rdf:langString`, `xsd:date`, a declared datatype without a
  definition) is read as an arbitrary set of values, one for the whole
  ontology, and an assertion can put a value into it: with
  `DataPropertyRange(p D)` and `DataPropertyAssertion(p a "x"@en)` the value
  `"x"@en` is in `D`, so `DataHasValue(q "x"@en) ⊑ DataSomeValuesFrom(q D)`
  holds. The plugin answered "not entailed" (90 of 201 checks of the review
  of this release; 15 in 2.1.5, where most of these ontologies were
  declined). Now the assertions stay in whenever an axiom of the ontology
  names such a datatype, as a data range or as the datatype of a literal (a
  language-tagged literal names none). `km` then answers, or declines where
  the statement is outside what it decides, and the plugin passes the refusal
  on ("declined a complete answer"). In the 201 checks: 0 wrong, 177
  declined. Class-level queries on such an ontology can take longer, because
  the assertions are part of each run, and a query that was answered from
  the axioms alone can now be declined (seen once: the disjoint data
  properties of a property with the range `rdf:langString`).
- **Protégé plugin: a query that is not OWL 2 DL was answered without the
  query.** Wrong answer, also in 2.1.5 and earlier. The plugin runs `km` in
  its lenient mode, which leaves out axioms that are not OWL 2 DL and says so
  in a note. That is meant for the ontology; when it happened to an axiom the
  plugin had added for a query, the plugin read the answer of the ontology
  alone. With `DataPropertyAssertion(p a "x"@en)`, the entailed
  `SubClassOf(ObjectOneOf(a) DataSomeValuesFrom(owl:topDataProperty
  DataOneOf("x"@en)))` was reported as not entailed; the same for a
  cardinality on a transitive property in a query. Now every run that
  carries query axioms is checked: each note of `km` must be one it also
  writes for the ontology alone, or one that only says that something was
  accepted; otherwise the query is declined ("km did not use the whole
  query"). An ontology that itself has such axioms is answered as before.
  The check also stops the entailment test of `HasKey` with data
  properties, whose probe `km` reads without the shared value it relies on:
  declined now, where "not entailed" was not safe.
- **Protégé plugin: answers that contradicted each other on an ontology
  with a name used as two kinds of property.** Wrong answer, also in 2.1.5
  and earlier. A name used both as object and as data property (or as
  class and datatype) is not OWL 2 DL; the lenient mode keeps the kind that
  more axioms use and leaves the axioms of the other kind out. That choice
  was made again in every run of `km`, on the text of that run: the axioms of
  a query could turn it, and so could the text without the assertions that
  the plugin uses for class-level queries. The note of `km` and its count
  stayed the same, so nothing showed it. The plugin then said "`A` is
  satisfiable" and "`A ⊓ (≥0 p)` is unsatisfiable" in one session. Now the
  plugin declines every query that needs a run with query axioms when `km`
  reports this repair, or the one repair that works the same way (an
  irregular hierarchy of property chains, where chains are tried in the
  order of the text), and it keeps the assertions in the text when the
  ontology has a name of two such kinds. The classification of the ontology
  itself, with its warning, and the answers read from it are unchanged.
- **Protégé plugin, Protégé 5: a literal `"x"^^rdf:langString` without a
  language tag was not seen as using a datatype outside the OWL 2 map.** Wrong
  answer, also in 2.1.5. The check that keeps the assertions in the query
  (entry above on class-level queries) looked at `rdf:langString` only as a
  data range, because a literal with a language tag has that datatype in the
  OWL API without naming it. A literal without a tag does name it (one
  unknown value for `km`); it is now counted wherever a literal can stand.
  The OWL API of Protégé 6 reads such a literal as a string, so only
  Protégé 5 was affected.
- **Protégé plugin and `km` of different versions gave old or wrong
  answers.** The plugin takes `km` from the Java property `km.bin`, the
  environment variable `KM_BIN`, the bundled executable, or `PATH`, in that
  order, and did not look at its version. The plugin of 2.1.5 with the
  executable of this release reported an entailed property range as not
  entailed; the plugin of this release with the executable of 2.1.5 gave
  2.1.5's answers. Now the plugin asks the executable for its version before
  the first use and refuses another one with a message that names both.
  `km --version` is new for this. `-Dkm.bin.anyVersion=true` switches the
  check off, for development.
- **Neither the order of the axioms nor the spelling of the IRIs decides
  any more whether a large ABox is answered (issue #16).** An ontology with
  many assertions is answered through a much smaller ontology in which
  individuals of the same kind are merged. Whether that was tried depended on
  the text: it had to be 4 MB long, and three windows of it (start, middle,
  end) had to contain 1,000 assertion keywords. With the assertions written
  elsewhere in the file, or with prefix names that make the file short, the
  shortcut was skipped; where the ontology also describes a class by a named
  individual (`ObjectHasValue`), every class test then set up all individuals
  again. In 2.1.5 the Intelligence Task Ontology (ITO 1.12, 37,269 class
  assertions) with the `SubClassOf` axioms first and the `ClassAssertion`
  axioms last got no answer within an hour, and 5 s with the assertions
  first; 2.1.3 and 2.1.4 had the same
  weakness on a subset of the file and on the file written with prefix names.
  The test in front of the shortcut is now the shortcut's own requirement,
  10,000 assertion axioms, counted over the whole text: the same decision
  for every order and every spelling of the same axioms. The corresponding
  test of the shortcut for positive EL ABoxes (sources of 30 MB and more),
  which looked at one window in the middle, counts over the whole text too.
  Answers are unchanged. On an ontology that now takes this shortcut,
  `--json-edges` may list fewer edges than before; their transitive closure
  is the same (that option promises the closure, not a particular list: on
  23 files of the ORE pool the list went from the whole closure to close to
  the direct edges, no edge of the closure lost). The count reads the whole
  file: about 3 s more on a file of 400 MB that has few assertions.

### Changed

- **A range of an unknown datatype beside an asserted value is answered in
  every mode under `--lenient`.** `DataPropertyRange(p D)` with
  `DataPropertyAssertion(p a "x")`, `D` outside the OWL 2 map (`xsd:date`,
  `rdf:langString`, ...): `classify` and `explain` answered, but
  `--realize`, `--values`, `--different`, `--data-properties`,
  `--properties`, the sessions and with them the Protégé plugin declined
  (exit 3). They now read `D` as `rdfs:Literal` where every occurrence is in
  a position in which that is exact, as the classification does. Under
  `--unknown-datatypes=free` without `--lenient` the same holds for the
  `classify` command, but not for `--export-model` and not for a session:
  these two still decline.
- **Answers that differ from 2.1.5 because `rdf:langString` is now a free
  datatype** (beyond the cases under Fixed):
  - `DatatypeDefinition(rdf:langString ...)` is dropped under `--lenient`
    with a warning, as a definition of any name the ontology may not define.
    With `DataPropertyRange(p rdf:langString)` and
    `DataPropertyAssertion(p a "x")` 2.1.5 said inconsistent, now consistent.
    Without `--lenient` it is rejected, as before.
  - A facet on `rdf:langString`
    (`DatatypeRestriction(rdf:langString xsd:length ...)`) is read as some
    subset of the free datatype. 2.1.5 declined one such input; now answered.
  - Declined now, answered by 2.1.5 with its old reading: outside the plain
    classification, a literal typed `rdf:langString` in an assertion
    (`"x"^^rdf:langString`), and `rdf:langString` on both sides of the
    axioms (a range and a class definition, or a range and a negated
    filler) beside asserted values. In a random family of 6,000 small
    ontologies the fix answers about 500 that 2.1.5 declined and declines
    about 170 that 2.1.5 answered.

### Known limits

- A datatype outside the OWL 2 map that is used on both sides of the axioms
  (for example in a range and in the definition of a class) is not widened,
  because widening is not exact there. The hypertableau does not take such a
  datatype, so the consequence-based engine answers alone or declines, and
  with an enumeration of seven or more individuals it may not finish; use
  `--time-limit`. Unchanged from 2.1.5.

## [2.1.5] - 2026-12-31

`km classify` now classifies Uberon, with no option, in about 45 minutes
and 52 GB, and four more large ontologies that 2.1.4 does not finish. Four
kinds of wrong answers found by review are repaired (three about
disjointness axioms, one about input through a pipe), and `km classify`
without `--lenient` now answers the ontologies of issue #14. On the
regression sets (158 and 43 real ontologies, 4,492 small ones with known
answers), on OBO (201 of 213), BioPortal (1,221 of 1,239) and the ORE pool
(1,696 of 1,708) every answer that 2.1.4 gives is unchanged. OBO: 205 of 213
solved within 30 minutes (2.1.4: 201; new AISM, CL, ECAO, PATO), in 46 % of
the time on the 201; BioPortal: 1,226 of 1,239 (2.1.4: 1,221; new CL, ECAO,
GO-PLUS, NPHO, PATO).

### Added

- **`km classify` classifies Uberon.** The plain command, with no option,
  now gives the answer for Uberon with all imports merged (release
  2026-11-05, 26,739 classes): consistent, 327,750 direct subsumptions, 495
  unsatisfiable classes. One thread: 41 to 44 minutes in jobs with 64, 128
  and 200 GB, peak 52 GB. KM 2.1.4 gave no answer. When the usual settings
  will not do (the first phase stops at its memory ceiling, or a class test
  of the first round ends without a result), KM says so in one line on
  standard error and starts again, once, with a method for very large
  ontologies: it computes what follows for each class in a compact form,
  and for everything it reports as not following it writes down a structure
  that a separate checker confirms against the ontology file. The part of
  the ontology an EL reasoner would read is classified a second time by the
  ordinary route, and the method's answer must contain that result. If the
  method cannot take the ontology (nominals, `ObjectHasValue`, data property
  axioms) or ends without a complete checked answer, KM goes on with the
  settings for large ontologies: the same three settings as `--large` (or
  `KM_LARGE=1`), which give the same answer for Uberon in 2 h 32 min and
  100 GB. `KM_HORN_CONTEXTS=0` never uses the method, `KM_HORN_CONTEXTS=1`
  tries it first on every input, `KM_LARGE=0` never switches to the large
  settings. Time, memory, messages and checks:
  [docs/LARGE-ONTOLOGIES.md](docs/LARGE-ONTOLOGIES.md).
- Further ontologies of the Uberon family that 2.1.4 does not classify
  within three hours are now classified by the plain command in a 64 GB job:
  CL (4 min, inconsistent), ECAO (15 min), PATO (16 min), AISM (29 min) and
  FLOPO (32 min). AISM and PATO are answered by the new method.

### Changed

- Large ontologies with property chains are classified faster. On the 43
  larger ontologies of the regression set the total time went from 5,464 to
  3,011 s on the same machine, with the same answers (Mondo 1,085 to 102 s).
  Nothing got slower.

### Fixed

- **An inconsistent ontology could be reported consistent when the caller
  keeps the assertions.** Example: an individual `b` asserted to be in
  `∃r.E`, `E` unsatisfiable, beside an axiom with the domain of an inverse
  property. Plain `km classify` was right. The wrong answer came when the
  assertions are kept instead of being replaced by their fillers: retained
  sessions, model export on a selected route, realization, or a forced
  route. The frontend then still marked the input as "assertions replaced",
  and consistency was decided from an empty record. The mark is now set only
  when the replacement really runs.
- **A class could be reported satisfiable, or an ontology consistent, when a
  disjointness axiom lists the same class in two different ways.** The
  operands of `DisjointClasses` and `DisjointUnion` form a set, so an operand
  written twice counts once. KM decided "twice" after simplifying the operands,
  so `A` and `ObjectIntersectionOf(A owl:Thing)` (or `ObjectUnionOf(A
  owl:Nothing)`, or `ObjectIntersectionOf(A A)`) counted as one operand and
  their disjointness was lost. They are different expressions with the same
  members; being disjoint, they have none. Example: `DisjointClasses(A
  ObjectIntersectionOf(A owl:Thing) B)` makes `A` unsatisfiable and KM said
  satisfiable; with `ClassAssertion(A i)` the ontology is inconsistent and KM
  said consistent. Now only operands that are the same expression in the
  source count once (same names in any spelling; the operands of an
  intersection, a union or an enumeration in any order). All routes and every
  release up to 2.1.4 had the defect, and the check of written structures
  (`--export-model`, the method for very large ontologies) could not see it
  because it read the source through the same parser; it now reads these
  operands itself, as written. Found by review; no ontology of the benchmark
  sets is known to contain the pattern.
- **An inconsistent ontology could be reported consistent when a disjointness
  axiom with three or more operands lists the same class in two ways that an
  earlier step of KM writes as one.** Example: `DisjointClasses(B
  DataSomeValuesFrom(p rdfs:Literal) DataMinCardinality(1 p))` says that
  nothing has a `p` value (both operands are "has a `p` value", and they are
  disjoint); with `DataPropertyAssertion(p i "x")` the ontology is
  inconsistent and KM said consistent. The repair above compares the operands
  on the text the parser gets, but several rewrites run before the parser and
  can write two different operands as the same text: data properties used
  only for existence, defined datatypes replaced by their definition,
  restrictions over `owl:topObjectProperty` and the bottom properties, and
  (with `--lenient` or `--unknown-datatypes=free`) unions of datatypes. Now
  the input is prepared first: every operand of a `DisjointClasses` or
  `DisjointUnion` that is not a class name gets a binary disjointness axiom
  with each other operand (the definition of the n-ary axiom), and a binary
  axiom keeps its meaning when its two operands become the same text. All
  commands read their input through this step; `km explain` still reports the
  axioms as written. Every release up to 2.1.4 had the defect. Found by
  review (22 hand-written cases and 7 of 4,000 generated ones).
- **A consistent ontology could be reported inconsistent when a disjointness
  axiom lists one literal in its short and its full spelling.** `"a"` is an
  abbreviation of `"a"^^xsd:string`, and `"a"@en` of
  `"a@en"^^rdf:PlainLiteral`, so `DisjointClasses(B DataHasValue(p "a")
  DataHasValue(p "a"^^xsd:string))` has two operands, not three. KM counted
  three and made "`p` has value a" empty. The two spellings now count as one
  operand. Literals that differ in any other way stay different operands
  (`"a"@en` and `"a"@EN`, `"1"` and `"01"` as integers), as the structural
  specification says. Every release up to 2.1.4 had the defect. Found by
  review.
- **An ontology given through a pipe was answered as an empty or cut-off
  ontology, with exit code 0.** `cat x.ttl | km classify /dev/stdin` and `km
  classify <(zcat x.ttl.gz)` printed "consistent, no subsumptions" for a
  small Turtle file and a part of the answer for a large one, because KM
  opens its input several times and a pipe gives its bytes only once. An
  input that is not a regular file is now refused with a message and exit
  code 2, in every syntax and for every command; a FIFO is refused at once
  instead of blocking. `km classify /dev/stdin < x.ttl` reads the file and
  works as before. Every release up to 2.1.4 had the defect. Found by review.
- **`km classify` without `--lenient` declined or did not end on ontologies
  that `--lenient` answers in seconds** (issue #14). Two exact rewrites of the
  input ran only under `--lenient`; `km classify` and `km explain` now apply
  them in every mode. Neither changes an answer.
  - A data property assertion whose value no axiom can see (for example
    `skos:definition` texts stated on the IRIs of properties, as SULO has
    them) is read as "has some value". Before, a few hundred such assertions
    sent the ontology to the schedule for individuals, where the hypertableau
    declined and the consequence-based engine ran alone: the SPHN slice with
    500 probe classes declined after 70 s at 12 GB and now answers in about
    5 s below 0.3 GB.
  - With `--unknown-datatypes=free`, a datatype outside the OWL 2 map
    (`xsd:gDay`, `xsd:date`, `xsd:duration`, a custom IRI, ...) in a position
    where widening it only weakens the axiom is read as `rdfs:Literal`.
    Before, the flag only stopped the rejection and the datatype stayed an
    opaque name that the hypertableau does not take: SPHN with one
    `DataPropertyRange(hasDay xsd:gDay)` gave no answer in 600 s and now
    answers in under a second. Without the flag such a datatype is rejected
    as not OWL 2 DL, as before.

### Known limits

- OBA and FOVT are still not classified in a 64 GB job. KM starts again with
  the method for very large ontologies, the method ends without a complete
  answer after one to two hours, and the older way then stops (OBA: exit
  code 3, rules and nominals; FOVT: out of memory). RBO and OVAE do not end
  within three hours; PREFER and ECOCORE stop with exit code 3.
- A benchmark harness that adds up the resident memory of all processes of a
  run reports Uberon above 64 GiB ("memout" after 18 minutes in our
  30-minute benchmark). The method runs part of its work in a second
  process that shares most of its memory with the first, and such a sum
  counts the shared part twice. The memory the job really holds peaks at
  52 GB, and the run needs about 45 minutes.
- `--realize`, `--values` and `--export-model` on the full ontology of
  issue #14 with the `xsd:gDay` range still give no answer within two
  minutes, also with `--lenient --unknown-datatypes=free`. The repair of
  issue #14 covers plain classification and `km explain`.
- Uberon and the other very large ontologies are classified on Linux only.
  On macOS and Windows `km classify` does not start again with the method;
  it goes on with its larger settings as before and stops without an answer
  on such inputs. On Windows the method is not available at all (it runs its
  trial models in copies of its own process, which needs `fork`):
  `KM_HORN_CONTEXTS=1` prints one line saying so and the ordinary route
  answers. Under WSL the Linux binary works as on Linux.
- The method for very large ontologies does not take ontologies with
  nominals, `ObjectHasValue`, data property axioms or
  `DifferentIndividuals`, and it runs on one thread.

## [2.1.4] - 2026-12-28

Three defects of 2.1.3 are repaired; no new features. On the 158 and 43
real ontologies of the regression sets and on the OBO (201 of 213) and
BioPortal (1,221 of 1,239) benchmarks every answer is the same as in 2.1.3,
in the same time (+0.3 % and +0.5 %).

### Fixed

- **An unsatisfiable class or a subclass relation could be missing** when a
  class expression `∃s.A` on the left of an axiom (also in an equivalence or a
  disjointness) uses a property `s` that contains a transitive property only
  through an inverse. Example: `r` transitive, `k ⊑ r`, `r ⊑ u`, `u` inverse
  of `w`, `w ⊑ s`, `∃s.A ⊑ B`, `A ⊑ ∃k.∃r.∃k.C`, `B` and `C` disjoint: `A` is
  unsatisfiable and was reported satisfiable. The default route answered such
  inputs with the consequence-based engine, whose input replaces transitivity
  by marker clauses for each reader of a property; a reader on the far side of
  an inverse got none and saw single edges only. It now gets the same
  automaton markers as readers of properties with chains. The hypertableau
  route (`--route ht_bridge`) was not affected. All releases since 1.9.0 have
  the defect (earlier ones were not tried).
- **The domain of a transitive property could miss a property chain below
  it.** Example: `t` transitive, `u ⊑ t` (or `u ≡ t`), `p ∘ q ⊑ u`, domain of
  `t` is `B`: `∃p.∃q.⊤ ⊑ B` was not derived on the default route.
- **`km classify --export-model` could write a structure that is not a model**
  of the ontology, with `"status": "ok"` and `"checked": false` in its first
  line. The check before writing was skipped for every structure with a
  blocked node and for every ontology with data properties, and the
  structures of the hypertableau route are not models by construction (parts
  of several searches are joined, and classes and edges are added afterwards
  without a new search). Example: an individual written as a member of C2
  and of neither F4 nor F2, with `C2 ⊑ F4 ⊔ F2` in the ontology. Now every
  structure is checked before it is written. A structure with blocked nodes
  is checked, and written, as the finite structure in which each blocked
  node is identified with its blocker (`"folded"` in the first line). A
  structure that fails the check is replaced by a searched finite model or
  refused, as before. A structure that cannot be checked (data values, keys,
  rules, the universal role) is no longer written: the file says
  `"status": "declined"`. This takes the export away from every ontology
  with a data property assertion, until the check reads data values. So `"status": "ok"` and `"partial"` now always
  come with `"checked": true`, and files have no `blocked` lines any more.
  The classification is not affected. In all releases (the check exists
  since 1.9.1).
- **`km classify --different` could print a `DIFFERENT` row that is not
  entailed.** `--values` and `--different` read the consistency structure of
  the hypertableau route and take what is absent from it as not entailed,
  and what it separates by a data value as different. The structure was
  used without a check whenever it had a blocked node or a data value, and
  the check that did run looked at another part of the export than the one
  read. On three of 20,000 random ontologies with data properties the
  structure has a literal and an individual on one element, and KM printed
  `DIFFERENT :o0 :o1` for two individuals that one element can interpret
  (four axioms, `tests/fixtures/values_bound/data-edge-into-individual-1.ofn`;
  the Protégé plugin uses the same command). Now the structure that is read
  is checked against the ontology first and used only when it is a model;
  otherwise every row comes from the exact tests, as with
  `KM_ABOX_PROBES_ONLY=1`. No missing row was found. In 2.1.3; earlier
  releases were not tested.
- **`--export-model` could lose the classification.** After a class test on
  a retained search state, the export's own searches used an index of that
  state on the smaller base state. With `KM_ROUTE=ht_bridge` KM stopped with
  "index out of bounds" and printed nothing; on the default route it did not
  answer within 100 s on an ontology that it classifies in 20 ms without the
  option. In 2.1.3; 1 % to 2 % of small random ontologies with unions and
  number restrictions.

## [2.1.3] - 2026-12-27

A repair release. It corrects wrong answers that random tests against HermiT
found in 2.1.2, most of them also in earlier releases; each entry below names
the releases. On the OBO, BioPortal and ORE benchmark ontologies the answers
are the same as in 2.1.2, except that one ORE ontology is refused again (see
"Known slower cases and refusals"). It also has the files that are missing from 2.1.2,
whose release stopped at a failing test.

### Fixed

- **An inconsistent ontology could be called consistent** when all its
  assertions have the form `ClassAssertion(ObjectSomeValuesFrom(:r :C) :a)`
  for one property `r`, and `r` has a named class as its domain or range. For
  example, with the range `D` and `C ⊑ ¬D` the assertion is impossible. Such
  assertions were left out after a check of `C` alone. All releases since 1.4.0
  have the defect.
- **An axiom after a comment could be ignored** in a functional-syntax file of
  any size, if the comment ends with a carriage return alone (the line end of
  old Macintosh files): the next axiom was taken for a part of the comment.
  Files with the usual line ends (LF or CRLF) are not affected.
- In files of more than 24 MB, the second of two axioms on one line could be
  ignored, for example in `SubClassOf(<owl:Nothing> <C>) SubClassOf(<A> <B>)`.
  Files with one axiom per line, as KM and the OWL API write them, are not
  affected.
- **A subclass relation could be missing from the answer.** The hypertableau
  engine keeps a cache of labels already shown satisfiable. A node could mark
  an entry although its own label held more concepts than the entry; a later
  node with the smaller label was then accepted without a check of the
  surplus concepts against its neighbour. A mark is now accepted only for
  exactly the label it was shown for. The defect is present in earlier
  releases; it was found with small generated ontologies that combine
  complements, inverse roles and universal restrictions.
- `km incremental-source` with `KM_SOURCE_SESSION=legacy` (not the default)
  could report satisfiable classes as unsatisfiable. It prepared the input
  under the switches of the selected route and classified without them.
- **An unsatisfiable class, an inconsistency or a subclass relation could be
  missing** in ontologies that combine nominals (or individuals) with
  disjoint, asymmetric or irreflexive object properties. The hypertableau
  engine stops expanding a node when an earlier node can stand for it; that
  test did not check whether the exchange puts two disjoint properties on
  one pair of elements, or a self link on an irreflexive property. The
  defect is present in earlier releases.
- **The same kinds of answers could be missing for five more reasons**, all
  with nominals (or individuals) and all present in earlier releases: a
  second disjointness axiom on one pair of elements erased the record of the
  first; an exchange as above was not tested again after a nominal gained a
  number restriction or a merge had changed a neighbour; it was accepted
  although a number restriction on a nominal left no room for the copies it
  needs, in two different situations; and a nominal whose only witness for an
  existential restriction was removed in a merge did not get a new one. The
  condition under which the engine may exchange nodes next to a nominal is now
  tested in one place.
- **A subclass relation could be missing** when a number restriction identifies
  the witness that an element needs with an individual, for example `F ⊑ A`
  from `F ⊑ {a} ⊓ ∃s.G`, `G ⊑ ∃s⁻.({a} ⊓ A)` and `G ⊑ ≤1 s⁻.A`. The cache of
  satisfiable labels kept a result that holds only together with the
  individual. The defect is present in earlier releases.
- **A subclass relation or an unsatisfiable class could be missing** in
  ontologies with nominals and property assertions, in three cases.
  - KM did not take a property assertion of an individual into account when
    the test of a class made it relevant. Example: `r(y, p)`, `r(y, x)`, `y`
    in `≤1 r.A`, `x` in `A` and `C`, `q` in `A` and `B`, `B` and `C` disjoint,
    and `D ⊑ {p} ⊓ {q}`. `D` is unsatisfiable, but was not reported. Releases
    2.0.0 to 2.1.2 have this defect.
  - When a functional property made two individuals equal, the assertions of
    the second one could be left out. Releases 2.0.0 to 2.1.2 have this
    defect.
  - The work on an individual could be dropped when the search paused, which
    it does at regular intervals. The known inputs are wrong in 2.1.0 to
    2.1.2.
- **A subclass relation could be missing** in ontologies with nominals and a
  number restriction. When KM tried out that two individuals are equal, it
  could remove an element that a third element still needed for an existential
  restriction, and it did not notice the gap. The known input has nine axioms
  and one individual that is a member of a class; it is wrong in 2.1.2 and
  right in 2.0.0 to 2.1.1.
- **A subclass relation could be reported that does not hold**, also with
  nominals and property assertions. When KM tried out that two individuals are
  equal and gave this up, an assertion of the one could stay with the other.
  Releases 2.0.0 to 2.1.2 have this defect. Releases before 2.0.0 were not
  tested for the defects in this entry and the one before.
- **A subclass relation could be reported that does not hold, or be missing.**
  The hypertableau engine records what follows from a class expression and
  adds it to later nodes of the same kind. A node that serves two
  existential restrictions over a functional role could record a consequence
  of its parent as well, which gave extra subclass relations; and recorded
  conjunctions and rule triggers were added without their parts, which lost
  some. Both are repaired. The defects are present in earlier releases; the
  known inputs combine complements with inverse or functional roles.
- **The edit session (`km incremental-source`) could answer "consistent" after
  an added assertion made the ontology inconsistent.** It asked only for the
  classes that the edit affects, and left out the class of the individual, on
  which the answer depended. An example is `ClassAssertion(:A :a)` added to
  `A ⊑ ⊥` and `Z ⊑ ∃r.Self ⊔ ∀r⁻.A`. `km classify` was not affected. Release
  2.1.2 has the defect.
- An edit session on an ontology of more than 30 MB with many assertions could
  report an error for a later edit, because an internal switch stayed set.
- **`km incremental` could give a wrong answer after an edit**, and so could
  the former edit session (`KM_SOURCE_SESSION=legacy`, not the default). Both
  reuse earlier results where an edit shares no name with a class. That is not
  exact if an axiom holds for every element or names an individual. With
  `⊤ ⊑ G`, the replacement of `P ⊑ Q` by `P ⊑ R` lost `P ⊑ G`; with
  `⊤ ⊑ {o}` an unsatisfiable class could be reported as satisfiable; and an
  added `⊤ ⊑ A` could leave an inconsistent ontology "consistent". In the EL
  fragment, any removal could lose `A ⊑ B` from `A ⊑ ∃r.⊤` and `∃r.⊤ ⊑ B`.
  With such axioms, and after a removal in the EL fragment, everything is now
  classified anew, which takes longer. The default session does not use this
  code. Releases up to 2.1.2 have the defect.
- The former edit session could also keep an outdated answer for a class that
  shares no class name with the edit, for example when a property range
  connects the two. It answered "consistent" for some ontologies that are
  inconsistent because of an individual, for example with
  `ClassAssertion(owl:Nothing :a)`: it did not pass the individuals on. Such
  revisions are now classified anew.
- **A subsumption between two classes could be reported although it does not
  hold**, read from an inner element of a model that depended on a choice.
  Three axioms suffice; 2.1.2 has the defect.
- **A superclass defined by a universal restriction could be missing**, for
  example `Q ⊑ E` from `E ≡ ∀f.A`, `¬E ⊑ ∀f.D` and `Q ⊑ ∀f.¬D`. A shortcut
  ruled out the superclass from an incomplete model. Releases 2.1.0 to 2.1.2
  have the defect.
- The completion engine could call a satisfiable class unsatisfiable when it
  worked from clauses instead of the source axioms. No route of `km classify`
  does so; the earlier incremental session (`KM_SOURCE_SESSION=legacy`) did.
- A class that occurs only in a declaration with an annotation, such as
  `Declaration(Annotation(rdfs:label "x") Class(:C))`, was left out of the
  answer without `--lenient`. Its superclasses, when every individual
  belongs to some named class, were then missing.
- After an edit, the same earlier incremental session could answer
  "consistent" with every class unsatisfiable for an inconsistent ontology.
- **Some small ontologies ran for minutes or got no answer.** The search for
  a node that can stand for a new one left out some candidates, and the
  model then grew without need. The search is complete now.
- Some ontologies with individuals were refused ("positive EL ABox consistency
  certificate declined"), for example `∃r⁻.B ⊑ A` with disjoint `A` and `B` and
  the assertion `r(a, a)`. They are now classified by the general method.
  Releases 2.0.0 to 2.1.2 refuse them.
- An ontology whose DL-safe rules compare data values could end with the
  error "concrete values would identify distinct finite-model nodes" where
  2.1.1 answered. 2.1.2 dropped the clauses that make equal data values one
  element also when such rules had been turned into clauses or ground
  rules; they are kept again in that case. No wrong answer resulted: the
  run stopped with an error.
- Runs on different machines that share one temporary directory (a cluster
  file system) could delete each other's working files, and the affected
  run stopped with "No such file or directory". A run directory now records
  the machine that created it, and only that machine's leftovers are
  removed by process id.
- The plugin tests that check that no `km` process survives an interrupted
  or timed-out query used an input that 2.1.2 decides in 0.1 s, so there was
  nothing to interrupt. They use a larger input now.
- A search with many branches was given up on an estimate of its memory, which
  can be two to three times too high for `ObjectMaxCardinality` on the left of
  a subclass axiom. On Linux the memory really used now decides. A class whose
  search is stopped for its memory in the first phase is tried again after the
  others, as after a time limit.

### Known slower cases and refusals

- The repairs of the hypertableau engine cost time on some ontologies. In our
  benchmark CHEAR takes 88 s instead of 55 s with 2.1.2, and PSO and PsDO
  about 1 s instead of 0.6 to 0.7 s. No other OBO or BioPortal ontology that
  takes 1 s or more is over 25% slower, and the total time of both sets is
  lower than with 2.1.2. Some small ontologies that combine nominals or
  inverse roles with large cardinalities take much longer: one generated input
  that 2.1.2 classified in 0.1 s has no answer after 45 s, and one with 13
  axioms that 2.1.2 classified within a minute has none after 36 minutes.
- `ore_ont_15753`, which has DL-safe rules over data values, is refused with
  exit code 3, as in 2.1.1. 2.1.2 answered it without the clauses that make
  equal data values one element. These clauses are kept now (see above), and
  the selected engine cannot use all of them. We have not shown that the
  answer without them is complete.
- In RDF/XML and Turtle files, a cardinality restriction on an inverse
  property is refused with exit code 3 ("OWL/RDF mapping was incomplete"), as
  in 2.1.2. The same ontology in functional syntax or OWL/XML is accepted.

## [2.1.2] - 2026-12-24

This release classifies every OBO and BioPortal ontology that Konclude
classifies, and no longer runs out of memory on the large inputs where
2.1.1 did. All runs use `km classify --lenient --unknown-datatypes=free`,
30 minutes, 64 GB and one thread.

| | OBO (213) | BioPortal (1,239) |
|---|---|---|
| Classified by KM 2.1.2 | 201 | 1,221 |
| Classified by KM 2.1.1 | 200 | 1,213 |
| Classified by Konclude 0.7.0 | 194 | 1,201 |
| Classified by Sabrina 1.4.11 | 139 | 1,078 |
| KM at least as fast as Konclude, of those both classify | 114 of 194 | 784 of 1,201 |
| Same answer as Konclude, of those both classify | 192 of 194 | 1,148 of 1,201 |

No ontology that 2.1.1 classifies is lost, and no answer of 2.1.1 on the
1,452 OBO and BioPortal ontologies changed. Newly classified: upheno
(OBO) and BIPON, GEO, GS1GDSN, OF, ONSTR, SEDI, SITBAC and UPHENO
(BioPortal). The six that only Konclude classified in 2.1.1 (BIPON, GEO,
GS1GDSN, OF, ONSTR, SITBAC) are among them; KM now classifies 7 OBO and
20 BioPortal ontologies that Konclude does not, and Konclude none that
KM does not. On GEO, GS1GDSN, OF, ONSTR and SITBAC the answer equals
Konclude's. On BIPON, Konclude's run gave no result that can be
compared; KM's answer passed 1,247 of 1,247 entailment checks with
HermiT. The other differences from Konclude's answers are those of
2.1.1. On the 1,708 ontologies of the ORE pool KM classifies 1,697
(2.1.1: 1,696; `ore_ont_15753` is new), and all 480 random ontologies,
with identical answers.

The count "at least as fast as Konclude" moves with the load of the
cluster (2.1.1: 120 of 194 and 870 of 1,195). Timed side by side on one
node, 158 OBO ontologies take 303 s with 2.1.2 and 316 s with 2.1.1,
with a median ratio of 1.00, and seven large ontologies that looked
slower in the full run take at most 1.04 times the time of the previous
build.

**Sabrina 1.4.11** classifies 139 OBO and 1,078 BioPortal ontologies; KM
classifies every one of them, is at least as fast on 120 of the 139 and
on 798 of the 1,078 (same remark on cluster load), and the answers
compare as in 2.1.1.

### Added

- **DL-safe rules in the tableau procedure.** SWRL rules that are DL-safe
  are executed natively during model construction, including rules with
  valid built-ins (BIPON, OF).
- **String length facets** (`xsd:length`, `xsd:minLength`,
  `xsd:maxLength`) are decided arithmetically (GS1GDSN).
- **Floating-point thresholds.** Bounds on `xsd:float` and `xsd:double`
  are encoded by their IEEE 754 order (ONSTR).
- **Tautologies and value abstraction.** Axioms that are true in every
  model are removed before reasoning, data values that no axiom
  distinguishes are treated as one, and datatype restrictions without
  rules are rewritten once (SITBAC, GEO).
- **Memory limit.** When two procedures run side by side and memory use
  reaches 72% of the limit (the control group of the process, or
  `KM_MAX_MEMORY_GB`), the secondary procedure is stopped and, if the
  other one does not finish, started again alone (SEDI, upheno).
- **`--lines` writes its output as a stream** and stops quietly when the
  reader closes the pipe.

### Changed

- **Large axioms use linear instead of quadratic space:**
  `EquivalentObjectProperties` and `EquivalentDataProperties` with many
  operands, `DisjointObjectProperties` with more than 16 operands,
  `DifferentIndividuals`, enumerations of data values, and the removal
  of duplicate axioms while reading.
- **Number restrictions with very large bounds** are either handled by
  compact groups of distinct individuals or refused with a message,
  instead of exhausting memory.

### Known limits

- 12 of the 213 OBO ontologies are not classified (aism, cl, ecao,
  ecocore, flopo, fovt, oba, ovae, pato, prefer, rbo, uberon), and 18 of
  the 1,239 BioPortal ontologies. Uberon is not classified within 30
  minutes.
- A `DisjointClasses` or `DisjointUnion` axiom with several thousand
  operands can still use a large amount of memory. No wrong answer
  results.
- The other known limits of 2.1.1 still apply.

## [2.1.1] - 2026-12-22

This release classifies more BioPortal ontologies than Konclude, corrects
two kinds of wrong answer of 2.1.0, and compares KM with Sabrina 1.4.11.
All runs use `km classify --lenient --unknown-datatypes=free`, 30 minutes,
64 GB and one thread.

| | OBO (213) | BioPortal (1,239) |
|---|---|---|
| Classified by KM 2.1.1 | 200 | 1,213 |
| Classified by KM 2.1.0 | 200 | 1,196 |
| Classified by Konclude 0.7.0 | 194 | 1,201 |
| Classified by Sabrina 1.4.11 | 139 | 1,078 |
| KM at least as fast as Konclude, of those both classify | 120 of 194 | 870 of 1,195 |
| Same answer as Konclude, of those both classify | 192 of 194 | 1,143 of 1,195 |

No ontology that 2.1.0 classifies is lost, and no answer of 2.1.0 on the
1,452 OBO and BioPortal ontologies changed. Newly classified on
BioPortal: ADHER_INTCARE_EN, ADHER_INTCARE_SP, AIDENTIFYAGE, BCGO, BERO,
BHO, CDMONTO, CRENO, DRMO, HDMPONTO, INBANCIDO, NIO, OCE, OM, PGHDPROV,
SSBD and TAON. Konclude classifies six that KM does not (BIPON, GEO,
GS1GDSN, OF, ONSTR, SITBAC); KM classifies 18 that Konclude does not. On
the 1,708 ontologies of the ORE pool KM classifies 1,696 (2.1.0: 1,694;
`ore_ont_1123` and `ore_ont_3794` are back), and all 480 random
ontologies, with identical answers.

Most ontologies take less than 0.1 s, so the count "at least as fast as
Konclude" moves with the load of the cluster: two runs of the last
release candidate, which has the same source code, gave 113 and 116 of
194 and 832 and 858 of 1,195 (2.1.0: 120 of 194 and 856 of 1,180). Timed side by side on a reserved node, 31 large ontologies take
between 0.69 and 1.03 times the time of 2.1.0.

The differences from Konclude's answers come from input outside OWL 2 DL,
which tolerant input ignores with a warning (OBO: AGRO, LABO; BioPortal:
49 ontologies, BERO new among them: one `ObjectMinCardinality` on a
non-simple property), from one class of CHEMROF (see Known limits of
2.1.0), and from BCGO and SSBD, where Konclude's answer does not follow from
the OWL 2 semantics (on BCGO, KM agrees with FaCT++ and JFact; for SSBD
a five-axiom example shows the difference).

**Sabrina 1.4.11**, run with one worker under the same limits (it is
designed for 16), classifies 139 OBO and 1,078 BioPortal ontologies; KM
classifies every one of them. KM is at least as fast on 124 of the 139
and on 926 of the 1,078. The answers are equal
on all 139 OBO ontologies and on 1,041 of the 1,078 BioPortal ontologies.
All 37 differences were traced to axioms outside OWL 2 DL that KM ignores
with a warning and Sabrina uses.

### Added

- **Datatype restrictions that partly overlap.** Universal restrictions
  over data ranges that share some but not all values (for example an
  integer interval and an enumeration) are decided exactly
  (ADHER_INTCARE_EN, ADHER_INTCARE_SP, BHO).
- **Number restrictions on data properties.** Large `DataMinCardinality`
  and `DataMaxCardinality` bounds are checked against the exact number of
  values of the data range instead of being expanded, isolated data
  cardinalities are rewritten to threshold classes, and integer bounds
  and `DataOneOf` enumerations are tightened exactly (CRENO, TAON,
  CDMONTO, NIO, OCE).
- **Unknown datatypes as free values** (`--unknown-datatypes=free`):
  literals typed `rdfs:Literal`, Boolean combinations of unknown
  datatypes that occur nowhere else, and fillers already implied by the
  range of the property are handled (PGHDPROV, HDMPONTO, AIDENTIFYAGE).
- **Nominals in large ontologies.** Classes below a named individual that
  have no subclasses are classified in one run, and saturation continues
  when a general axiom on `owl:Thing` is present (BERO, 5.9 million
  axioms, about 13 to 18 minutes; OM, DRMO, INBANCIDO).
- **Property that is both reflexive and asymmetric, irreflexive or
  empty.** Such an ontology has no model; KM reports the inconsistency
  directly.

### Fixed

- **False inconsistency and false unsatisfiable classes** (2.1.0): a
  strict OWL 2 DL ontology that combines a datatype restriction on a
  data property (`DataMaxCardinality`, `DataAllValuesFrom`, also through
  a sub-property), a class limited to named individuals and a second
  data property could be reported inconsistent, or a satisfiable class
  reported unsatisfiable. The same check now also covers reflexive
  properties.
- **Missing subsumptions after two classes were merged** (2.1.0): in the
  EL procedure, a class whose existential restriction pointed to a node
  that was merged later could lose subclass relations that follow from
  it.
- **Two ORE ontologies that 2.0.2 classified and 2.1.0 did not**
  (`ore_ont_1123`, `ore_ont_3794`) are classified again; `ore_ont_1123`
  is inconsistent, as HermiT, JFact and Konclude confirm.
- **Named individual with internal number 0** could be confused with an
  anonymous node in checks that run a second, separate model search.
- **Integer bounds near the limits of 128-bit arithmetic** are parsed
  over the full range or refused, instead of failing on the smallest
  value.

### Known limits

- The same 13 of the 213 OBO ontologies as in 2.1.0 are not classified,
  and 26 of the 1,239 BioPortal ontologies.
- A number restriction with a bound above about 10,000 that KM has to
  expand, or a `DifferentIndividuals`, `DisjointClasses`, `DisjointUnion`
  or `DataOneOf` axiom with several thousand operands, can use all
  available memory and abort. No wrong answer results. This is unchanged
  from 2.1.0.
- The other known limits of 2.1.0 still apply.

## [2.1.0] - 2026-12-19

This release corrects wrong answers of 2.0.2 and earlier, answers two
reported issues, and classifies more ontologies, faster. All runs use
`km classify --lenient --unknown-datatypes=free`, 30 minutes, 64 GB and
one thread.

| | OBO (213) | BioPortal (1,239) |
|---|---|---|
| Classified by KM 2.1.0 | 200 | 1,196 |
| Classified by KM 2.0.2 | 181 | 1,170 |
| Classified by Konclude 0.7.0 | 194 | 1,201 |
| KM at least as fast as Konclude, of those both classify | 120 of 194 | 856 of 1,180 |
| Same answer as Konclude, of those both classify | 192 of 194 | 1,131 of 1,180 |

The differences in answers come from input outside OWL 2 DL, which
tolerant input ignores with a warning (OBO: AGRO, LABO; BioPortal: 48
ontologies), and from one class of CHEMROF (see Known limits). In 2.0.2
KM was at least as fast as Konclude on 51 of 178 OBO ontologies.

Sabrina 1.4.9, run with one worker under the same limits (it is designed
for 16), classifies 137 OBO and 1,074 BioPortal ontologies. KM is at
least as fast on 124 of the 137 and on 946 of the 1,064 that both
classify. The answers are equal on all 137 OBO ontologies; on BioPortal
they differ on the same ontologies with input outside OWL 2 DL. Sabrina
ran out of memory on 8 ontologies.

### Added


- **Text patterns and length limits.** `xsd:pattern`, `xsd:length`,
  `xsd:minLength` and `xsd:maxLength` over `xsd:string` are reasoned with
  exactly: KM decides whether such restrictions are empty, overlap or
  include each other, which literals they hold, and how many values they
  allow. 2.0.2 refused ontologies that use them (GENEPIO, 8 restrictions);
  GENEPIO now classifies in about 25 s. Facets over other string types
  are still refused.
- **Property chains that end in the property they define.** Chains of
  three or more properties such as `S∘T∘R ⊑ R` are handled in every axiom
  that uses `R`. 2.0.2 refused ontologies with such chains (HSO, 59 axioms).
- **Data ranges in strict mode.** Unions, intersections and complements of
  OWL 2 datatypes and enumerations of literals are simplified exactly
  before reasoning, in strict mode as well as with `--lenient`.
  `owl:real`, `owl:rational`, `xsd:decimal` and the integer types are
  compared exactly, and a `DatatypeDefinition` is expanded wherever its
  name is used. Data ranges that KM cannot decide exactly (pattern facets
  on types other than `xsd:string`, facet intervals over `xsd:dateTime`,
  some overlaps between an existential and a range) are refused with
  exit 3, as before.
- **DL-safe rules** may use class expressions and equality in their
  atoms. Rules that reach classes through a named individual (AGRO, GENO,
  OHPI, SWO) and rules with a complex class atom (PSDO, STATO) are
  handled; 2.0.2 refused these ontologies.
- **Tolerant input for the query modes.** With `--lenient`, `--realize`,
  `--values`, `--different`, `--properties`, `--data-properties` and
  `--top` declare missing entities the way `classify --lenient` does.

### Changed

- **Strict mode checks the lexical form of literals** of 35 datatypes.
  A literal that is not in the lexical space of its datatype (for example
  an integer with surrounding spaces) is refused with exit 3; 2.0.2
  accepted it. `--lenient` is unchanged.
- Runs on inputs of up to 4 MiB keep their temporary files in memory
  (`/dev/shm`) when it exists. `KM_NO_MEMORY_RUN_DIR=1` restores the
  former place under `TMPDIR`.
- The saturation stage has a memory cap of its own (56% of the limit) and
  leaves the rest of the work to the tableau when it reaches it.
- The Protégé plugin is unchanged apart from the bundled `km`.

### Fixed

- **Classification that did not end on a small input with a number
  restriction** ([#12]). With many required successors and a small
  "at most" bound, every mergeable pair was tried as an alternative. The
  rule now decides one successor at a time.
- **Classification that did not end on a union of two date-time types**
  ([#13]). `DataUnionOf(xsd:dateTime xsd:dateTimeStamp)` is now simplified
  exactly, and the consequence-based engine no longer loops on the helper
  classes of such axioms.
- **Missing subsumptions and unsatisfiable classes reported as
  satisfiable** when functional or "at most" restrictions merge
  successors (2.0.2 and earlier, more often with inverse or
  inverse-functional properties and property hierarchies). The fast
  engine's saturation stage could accept its own result where it was
  incomplete; it now hands every case it cannot prove complete to the
  tableau. One case affected OBO `ado` (130 of 18,338 subsumptions
  missing, depending on timing).
- **An "at most" restriction was not tested again after a choice added
  successors** (2.0.2 only), which could report an unsatisfiable class as
  satisfiable.
- **Wrong answers on ontologies with individuals** whose property
  assertions the class axioms do not read: an inconsistent ontology could
  be reported as consistent (2.0.x).
- **Keys over data properties** (`HasKey` with data properties): an
  inconsistent ontology could be reported as consistent.
- **`--values` and `--different`**: role values were missed, or values
  that do not follow were listed, with merged individuals, reflexive,
  transitive or inverse properties, property chains, `HasSelf`, and
  number restrictions of 1 on data properties (2.0.2 and earlier).
- Number facets that overflowed 64 bits, datatype definitions inside
  complements and unions, and entity names containing `/__` gave wrong
  answers (2.0.2 and earlier).
- A forced consequence-based route (`--route cb_*`) could report an
  inconsistent ontology as consistent.
- **Missing subsumptions with reflexive properties** (2.0.2 and earlier):
  when an individual or successor was linked to itself by
  one property, the fast engine treated it as linked to itself by every
  property.
- **Wrong answers with symmetric properties and universal
  restrictions inside nested definitions**, and with property chains whose
  properties are used in both directions or are equivalent to each other
  (2.0.2 and earlier).
- **Unknown datatypes as free values** (`--unknown-datatypes=free`, 2.0.2
  and earlier): when the same literal of an unknown datatype occurred in several
  axioms, or was tied to other values by functional properties, number
  restrictions, negative assertions, keys or disjoint data properties, an
  inconsistent ontology could be reported as consistent and subsumptions
  could be missed. KM now keeps the rewrite only where it is exact and
  refuses the rest with exit 3.
- **A user name or comment containing the text `rdfs:Literal`** could
  change the answer or give a parse error with unknown datatypes as free
  values (2.0.2 and earlier).
- **Data assertions that clash on the same literal** (a positive and a
  negative assertion, `DataHasValue`, disjoint data properties listed
  twice) are now found before the rewrites for unknown datatypes.

### Known limits

- 13 of the 213 OBO ontologies are not classified within 30 minutes and
  64 GB: aism, cl, ecao, flopo, ovae, pato, prefer, rbo (time), fovt,
  oba, uberon, upheno (memory) and ecocore (refused).
- OBO ohpi ran out of memory in one of eleven runs; the other ten
  classified it in 4.5 to 7 minutes with 17 to 26 GB.
- `--values` on a few ontologies with many anonymous successors is slower
  than before, because cases that were skipped are now checked.
- With `--unknown-datatypes=free`, an ontology in which literals of
  unknown datatypes interact (see Fixed) is refused with exit 3 where 2.0.2
  answered. None of the 1,452 OBO and BioPortal ontologies is affected.
- XSD patterns are matched as XML Schema defines them: `^` and `$` are
  ordinary characters. Reasoners that read them as anchors answer
  differently (one class of BioPortal CHEMROF).
- BioPortal SITBAC (DL-safe rules over dates with a number restriction)
  is not classified within 30 minutes.
- Two rare cases are known and are not wrong answers: classification
  that does not end on a small input combining the domain of an inverse
  property, a functional property and `ObjectHasValue`; and
  `--export-model` refusing an input that `classify` answers.

[#12]: https://github.com/bio-ontology-research-group/kobayashi-marust/issues/12
[#13]: https://github.com/bio-ontology-research-group/kobayashi-marust/issues/13

## [2.0.2] - 2026-12-09

Tolerant input (`km classify --lenient`) now classifies more of the ontologies
that 2.0.1 refused or did not finish. All changes below are exact: they do not
change any answer, and none of them applies in strict mode.

### Added

- Data ranges that cannot change an answer are read as `rdfs:Literal`: a
  datatype outside the OWL 2 datatype map where a larger datatype only weakens
  the axiom, and any range on data properties for which no axiom names or
  counts a value and one datatype with enough values lies in all their ranges.
  A value of a datatype outside OWL 2 is read as "has some value", with a
  warning. A union member that another member contains is removed.
- Axioms about data properties that no class expression, assertion, key or
  rule uses are removed (the property can be empty in every model).
- String values (plain, language-tagged, `xsd:anyURI`) of data properties
  without ranges, counts or value restrictions are read as "has some value".
- DL-safe rules over data values are replaced by their instances over the
  asserted values when no axiom can force an unasserted value.
- A rule body part that shares no variable with the head becomes a rule of its
  own; an equality between two rule variables merges them.
- Two axioms that hold in every model are dropped:
  `SubClassOf(C ObjectSomeValuesFrom(owl:topObjectProperty C))` and
  `InverseObjectProperties(owl:topObjectProperty owl:topObjectProperty)`.
  The first kept two EL ontologies away from the EL engine.
- DL-safe rules that cannot fire are removed. When the ontology has no
  nominal, no key and no object property assertion, it is first classified
  without its rules and with every individual barred from having a successor
  for one body property of each rule. If that ontology is consistent, its
  answer is the answer of the input; otherwise the input is classified as
  before. OBO `planp` and `to` and BioPortal PLANP classify this way.
- MONDO classifies with default settings (22 minutes, 36 GB, one thread).
  The saturation now tries the disjuncts of an open disjunction ahead of the
  tableau, and passes that fix one disjunct bound the subsumers of a class
  from above. An enumerated class that no other class expression reads
  (`EquivalentClasses(X ObjectOneOf(a1 ... an))`, such as the IAO curation
  status values) is replaced by the class assertions of its members.

### Fixed

- **Wrong answers with a symmetric property above a property chain.** With
  `SymmetricObjectProperty(L)` (or `L` equivalent to its inverse in any other
  way) and a chain `L o P -> L` or `P o L -> L`, the tableau could treat a
  single `P` step as an `L` path. Satisfiable classes were then reported as
  unsatisfiable, or subsumptions were reported that do not hold. All earlier
  2.x releases are affected when the ontology also has individuals. Found on
  BioPortal OHD, where KM reported 415 unsatisfiable classes and HermiT,
  JFact and Konclude report none; KM now gives HermiT's answer. A chain
  element that the automaton cannot place now makes the tableau decline
  instead of building a shorter chain.
- **Incomplete answers were published without a warning.** On the automatic
  route `km classify` could exit 0 with a consistent answer that left out
  part of the input (`DROPPED` above 0): facet restrictions such as `pattern`
  and `length`, some property chains, some worker clauses. 45 answers of the
  2.0.1 benchmark on OBO Foundry and BioPortal were of this kind. Such an
  answer is now refused with exit code 3 and a message that names what would
  be left out; `KM_ALLOW_APPROXIMATE=1` publishes it as before.
- The consistency check for DL-safe rules accepted "consistent" from a
  worker whose input lacked a rule or a clause. It now declines.
- After a rule body was split into independent parts, the answer of the
  `classify` command could be empty (found on BioPortal OF before release).

### Changed

- The tableau's datatype check names the datatype symbol it declines.
- The Protégé plugin starts `km` with `KM_ALLOW_APPROXIMATE=1` and declines
  an answer that leaves input out from its `DROPPED` count, with the same
  message as in 2.0.1.
- Under `--time-limit`, the first rows of the tableau reach a partial answer
  only after the saturation passes have finished, which is later than in
  2.0.1 for inputs with many disjunctions.

## [2.0.1] - 2026-12-06

Tolerant input (`--lenient`) now accepts the ontologies found in the OBO
Foundry and BioPortal that are not OWL 2 DL, and DL-safe rules are handled on
many more ontologies. Strict mode is unchanged and remains the default; when
it rejects an input, KM prints a hint that names `--lenient`.
Details: [docs/V1.7.0-LENIENT-INPUT.md](docs/V1.7.0-LENIENT-INPUT.md),
benchmark: [results/benchmarks/2026-12-06-v2.0.1/](results/benchmarks/2026-12-06-v2.0.1/).

### Added

- Tolerant mode repairs a document the OWL 2 DL checks reject instead of
  refusing it. Annotations are removed first (they do not affect reasoning).
  Then the axioms that cause each remaining violation are left out: uses of a
  reserved IRI, an IRI used as two kinds of entity (the kind with fewer uses
  goes), number restrictions and property characteristics on a non-simple
  property, property chains that make the hierarchy irregular (a maximal
  regular set stays), literals outside their datatype, and others found by
  testing each axiom alone. An entity left without a declaration gets one. Every step is a `warning:` line on standard error and a note in the
  `"lenient"` field of the answer. Leaving out an axiom can only lose
  entailments, never add one.
- `km classify --lenient` leaves out DL-safe rules with SWRL built-in atoms
  when no route of KM can process them, with a warning (sessions and the
  incremental protocol still refuse). Rules over class and property
  atoms are never left out.
- A rule whose head is `owl:Nothing` is read as a constraint (a rule with a
  false head). `owl:Thing` atoms are dropped where they bind nothing.
- A rule with one object-property head atom and a tree-shaped body is
  compiled to one property chain when the chain keeps the property hierarchy
  regular (see `engine/src/frontend/rule_chains.rs`).

### Fixed

- Constraint rules (empty head) no longer switch off the analysis that prunes
  rule instances; the relation ontology and the ontologies that import it
  classify in seconds instead of running out of time.
- Rule ontologies above 16 MB, and rule compilations above 8 MB, were refused
  with "DL-safe rules reach class queries through a nominal". The bounds are
  now 1 GB and 512 MB.
- `SubObjectPropertyOf(R owl:topObjectProperty)`, a tautology, made the
  tableau route decline and the run end with "selected CB mechanism did not
  reach its complete fixpoint". The axiom is now removed before parsing.
- A rule written twice in the source was counted as an unsupported rule.
- The refusal "selected CB mechanism did not reach its complete fixpoint" now
  says what it is: an internal resource limit, not a property of the input.

### Known limits

- Two OBO ontologies (mondo, ppo) still end with that refusal inside 30
  minutes and 64 GiB; `--time-limit` gives a partial answer for them.
- A rule ontology whose rule instances cannot be pruned (at-most restrictions
  with a bound of 2 or more, or closed value-list classes used positively) is
  compiled for every named individual and can run out of time.
- A numeric datatype pattern the numeric preparation step cannot treat no
  longer makes the rule compiler refuse a rule ontology.

## [2.0.0] - 2026-12-05

KM can now classify under a time limit and a memory limit. When the normal
procedure finishes inside the limits, the answer is the normal answer, marked
complete. When a limit is reached first, KM stops every worker and publishes
every subsumption and unsatisfiable class it has established so far, marked
as possibly incomplete. Every published row is entailed by the ontology.
Details: [docs/ANYTIME.md](docs/ANYTIME.md).

### Added

- `km classify --time-limit SECONDS` and `--memory-limit GB` (environment:
  `KM_TIME_LIMIT`, `KM_MEMORY_LIMIT`). With a limit, the JSON answer ends with
  `"complete": true|false` and, when false, `"incomplete_reason"`; `--lines`
  prints `COMPLETE` or `INCOMPLETE<TAB>reason` as its third row. A partial
  answer reports consistency as `null` (`CONSISTENT ?`) unless an
  inconsistency was established. Exit code 0, with one stderr line saying the
  answer may be incomplete.
- Sources of a partial answer: the closure of the told subsumptions, EL
  completion of the EL clauses of the ontology (the others left out), the
  subsumptions the running CB engine has already derived, and what the
  running Konclude-port tableau has committed (its result rows and the
  trusted subsumer sets of its classifier, also in the HT-first phase of the
  automatic race). Snapshot files are replaced by atomic rename.
- A snapshot is used only when the input of the engine that wrote it is shown
  to be part of the ontology's clause set (clause fingerprints compared by
  the supervisor); anything else is ignored, so a route that rewrites the
  clause set cannot leak rows.
- A partial answer says `consistent: true` (`CONSISTENT 1`) when the tableau
  found a model of exactly the ontology's clause stream (a clash-free
  completion of a class, or a sufficient saturation node) and that stream is
  exact for satisfiability (no ABox, nominal, data value, datatype or rule,
  nothing dropped). Otherwise consistency stays unknown unless an
  inconsistency was found.
- A normal answer that finished inside the limits but drops axioms
  (`dropped > 0`) or is approximate (a forced route with
  `KM_ALLOW_APPROXIMATE=1`) is marked incomplete, with the reason.
- The exit of the normal procedure is sorted: exit 2 and 3 (the input
  refused) are passed through with nothing published; a crash (signal, panic)
  or another failure publishes the partial answer with a reason and a stderr
  line that name it. Table in docs/ANYTIME.md.
- The normal procedure runs in a process group of its own (unix), killed as
  a whole at the limit and when the supervisor is interrupted; on Windows in
  a job object. `--memory-limit` is refused (exit 2) outside Linux.
- The supervisor's lower bounds and snapshot checks are off when the caller
  sets a `KM_*` variable that could change the clause stream (fail-closed;
  the variables of route, input reading, output, resources and timing are
  tolerated).
- Refused with exit 2 in combination with a limit: `--certified`,
  `--cbalg-checker`, `--el-front-checker`, `KM_LEAN_CHECKERS`, the strict
  classification checks, `--realize`, `--properties`, `--data-properties`,
  `--values`, `--different`, `--top` and `--export-model`.

### Fixed

- `--export-model`: when the answering route declines its structure (for
  example the CB engine's "cb-horn unit-fact structure does not satisfy
  non-Horn clause"), KM now searches a checked finite model with the
  separations of the published answer, as it already did when a structure
  failed the model check. The export no longer depends on whether the
  in-process CB engine or the HT-first probe answered first (a CI test failed
  on loaded machines). The classification answer is unchanged.

### Measured

- Fuzz with the internal stop-after-N-snapshots hook: 3,000 random small
  ontologies (1,701 TBox only, 800 with an ABox, 499 with nominals; of the
  2,991 answered without a limit, 572 inconsistent and 946 with
  unsatisfiable classes), forced CB routes, the tableau route and the
  automatic route, four N each, with and without the lower bounds: 71,784
  stopped runs, no published row outside the unlimited answer and no wrong
  consistency claim (2,204 claims by the tableau, all correct). With the
  lower bounds, engine snapshots added rows in 3,679 runs.

- 79 repository ontologies plus one generated disjunctive ontology, limits
  0.1, 0.5 and 2 s (and 10 s on those taking over 2 s), each with the stage
  sets A, AB, ABC and ABCT: 884 limited runs, no published row outside the
  unlimited answer and no wrong consistency claim; latest output 0.005 s
  after the limit. Without limits the output is byte for byte that of 1.9.3
  on the 76 ontologies that finish in 120 s.
- The tableau harvest on a generated ontology of 30,000 case-split classes
  (19 s without a limit): at a 15 s limit 68,761 of 90,000 rows instead of
  the 60,000 of the lower bounds, at 18 s all 90,000, with consistency
  established.
- A 20 MB ORE ontology at a 30 s limit: answer written at 29.5 s, process
  exit at 31.5 s (releasing memory).
- A generous limit costs at most 2 % of wall time on six of ten slower
  inputs, 6 to 11 % on three, and 0.06 s on a 0.3 s input (snapshots and the
  lower bounds run beside the normal procedure).

### Unchanged

- Without `--time-limit` or `--memory-limit` the output of `km classify` is
  byte for byte the output of 1.9.3.
## [1.9.3] - 2026-12-04

More W3C OWL 2 conformance tests pass (conformance/owl2/README.md): approved
OWL 2 DL runs on the command line 58 of 60 in functional syntax (1.9.2: 52)
and 235 of 246 in RDF/XML (1.9.2: 210); through the plugin 345 of 350 (1.9.2:
344; HermiT 345). No answer contradicts a test.

### Fixed

- Keys (`HasKey`) with data properties were refused in functional-syntax files
  that declare their own prefixes: the finite data-rule gate read only full
  IRIs. It now reads a full-IRI copy (W3C tests New-Feature-Keys-001 to 006).
- RDF/XML and Turtle: the OWL 1 compatibility rules of the OWL 2 RDF mapping
  (`owl:DataRange`; symmetric, transitive and inverse-functional properties are
  object properties), blank-node class expressions used in several places,
  one-member `owl:intersectionOf` / `owl:unionOf`, untyped `owl:oneOf` lists,
  the built-in top and bottom properties, `owl:NamedIndividual` on a blank
  node, and unreferenced class expressions and annotation reifications.

## [1.9.2] - 2026-12-03

KM now runs the W3C OWL 2 conformance test cases as part of its test suite,
and reads RDF/XML much more completely. On the 350 approved OWL 2 DL test runs
through the OWL API, KM answers 344 correctly and none wrongly (1.9.1: 339;
HermiT: 345). On the command line, KM answers 210 of the 246 approved RDF/XML
premises correctly (1.9.1: 11); no answer contradicts a test. Details:
[conformance/owl2/README.md](conformance/owl2/README.md).

### Added

- W3C OWL 2 test cases (`conformance/owl2/`, the Working Group's repository as
  archived by W3C): `engine/tests/owl2_conformance.rs` (consistency and
  inconsistency tests on the command line, every syntax) and
  `Owl2ConformanceTest.java` (also the entailment tests, through the plugin).
  Both fail on any answer that contradicts a test and on any test that passed
  before and no longer does (`expected-cli.txt`, `expected-plugin.txt`).
- Protégé plugin: `isEntailed` for axioms with anonymous individuals (existential
  variables), rolled up into class expressions (`AnonymousQueryRollup`).
- `KM_RDF_DEBUG=1` prints the triples the RDF reader could not map.

### Fixed

- RDF/XML and Turtle: an anonymous ontology header (`<owl:Ontology/>`) made km
  refuse the file. Also read now: anonymous individuals, `owl:AllDisjointClasses`,
  `owl:AllDisjointProperties`, `:C owl:intersectionOf / unionOf / complementOf /
  oneOf` on a named class (EquivalentClasses), and unqualified
  `owl:minCardinality` / `owl:maxCardinality` on a data property (read as an
  object restriction before). Patches in the vendored horned-owl RDF reader.
- `owl:rational` literals (`"1/2"^^owl:rational`) are numbers, equal to the
  decimal of the same value. Before, they were opaque and the answer came with
  dropped axioms.

## [1.9.1] - 2026-12-03

A faster Protégé plugin, two fixes, updated benchmarks that count only
correctly solved inputs, and a checked proof for every wrong answer of
another reasoner in those benchmarks. Release notes with all numbers:
[docs/RELEASE-1.9.1.md](docs/RELEASE-1.9.1.md).

### Fixed

- `--route auto` routed an ontology differently when it was given as
  OWL/XML, RDF/XML or Turtle instead of functional syntax (issue #7). The
  automatic data-source attempt (the ground-rule source for DL-safe rules)
  and the other source-based route decisions read the input file with the
  functional-syntax reader and saw nothing in the other syntaxes, so a rule
  ontology went to the slow `ht_rules` route. IAO's logical content took
  1,390-1,440 s on 1.9.0 as OWL/XML, RDF/XML or Turtle and now takes 0.1 s
  in every syntax, as in functional syntax; the answers were and are identical (1,319
  subsumptions). Classification now continues with the validated
  functional-syntax copy of the input, so every syntax takes the same route.
  `KM_CLASSIFICATION_CHECK=1` also accepts the other syntaxes now. Test:
  `engine/tests/input_syntax_routing.rs`.
- `km classify --export-model` wrote structures that are not models of the
  ontology: on 53 inputs of the wrong-answer proofs (2026-12-01 runs) the Lean
  finite-model checker rejected KM's export, also on 2-axiom inputs. All 53
  came from the `ht-bridge` route (52) and the `cb-horn` route (1); the
  classification answers on them were right (all 53 and both minimal tests
  agree with HermiT). Causes: `ht-bridge` reuses one saturation-graph node as
  the element of several successors (two successors of a functional role,
  missing inverse predecessors) and appends probe components that caching
  truncated; `cb-horn` gave an individual with two assertion markers the
  witness's self-loop as an edge to the witness and no RBox closure (fixed at
  the cause). Every export is now checked against the source before it is
  written (`orchestrate/model_check.rs`, every source axiom evaluated on the
  written structure). An export that fails is replaced by a finite model found
  by SAT search with the same class separations (`"route": "finite-search"`,
  `"replaces"` names the failed axiom); where finite models cannot separate two
  classes, the export is `partial` and lists them in `unseparated_rows`; where
  no finite model is found, KM refuses: the file holds a `declined` header,
  stderr says `model export refused: …`, and `km classify` exits 1 after the
  classification. Exports the check cannot read (data values, rules, blocked
  nodes) carry `"checked": false` and the reason. On the 53 inputs: 52 checked
  models (45 complete, 7 partial), 1 refusal (`w0953` variant 4 has no finite
  model); all 52 accepted by the Lean checker, an axiom-by-axiom OWL API check,
  and HermiT and Openllet (ontology plus the model's full diagram consistent).
  (`w0928` variant 1 needs `--route ht_bridge`; the default run now picks
  `cb-horn`, which declines.) On the 29 generated benchmark inputs (25 to
  25,000 axioms) the check took 0.4 ms to 1.1 s where it could read the export
  (10 inputs; median 5 % of the export run, at most 31 %: 150 ms of 0.48 s on
  `el-2500-1`); 10 exports have blocked nodes and are not checked; it found
  `sroiq-25-2`'s `ht-bridge` export not to be a model and replaced it
  (`results/benchmarks/2026-12-02-model-export-fix/`, docs/MODEL-EXPORT.md,
  "Checked before publication").
- `km classify --values` / `--different` no longer use an exported structure
  the check proves is not a model for the negative bound; those rows go to the
  exact probes.

### Changed

- Protégé plugin faster (docs/PLUGIN-SPEED.md): the plugin writes the
  ontology for km in one pass without the OWL API renderer's grouping and
  comments, writes its request JSON without HTML escaping, asks km for answers
  as an IRI list with numeric rows (`KM_SESSION_RESULT=indexed`) and skips the
  inconsistency-witness search before the first answer (`KM_INCR_WITNESS=off`);
  km keeps its conformance caches in lenient mode and memoises the lenient
  rewrite. Answers are unchanged. In Protégé (warm JVM, one core):
  ore_ont_1886 13.2 to 6.9 s, ore_ont_8486 76 to 30 s, ore_ont_8792 2.1 to
  1.0 s. ORE pool on Ibex: 1,644 correctly solved against 1,642, none wrong;
  15,230 s against 18,250 s on the 1,642 both solve correctly
  (`results/benchmarks/2026-12-02-plugin-speed/`).

### Added

- Proofs for the other reasoners' wrong answers
  (`results/benchmarks/2026-12-01-wrong-answer-proofs/`): each of the 2,737
  answers of other reasoners that the 1.9.0 benchmarks count as wrong
  (2,314 classification, 423 consistency) is shown wrong by one of 1,157
  small witnesses (a justification, median 4 axioms, or a model). A witness
  counts when at least two of HermiT, Openllet, Konclude 0.7.0, Konclude
  master and JFact confirm every check and more confirm than contradict (6
  are proved by hand). None shows a KM answer wrong.
  `recheck.sh` reruns the checks.
- Benchmarks rerun with 1.9.1 (`results/benchmarks/2026-12-02-v1.9.1-rerun/`);
  `correct_solved.py` of the competitor and random suites takes the 1.9.1
  rows.
- `km check-model ONTOLOGY EXPORT.jsonl`: check a model export against the
  ontology (exit 0 a model, 1 not a model, 3 cannot check).

## [1.9.0] - 2026-12-02

Benchmark release: four new benchmark suites (competitors on the ORE pool,
random ontologies, incremental updates, justifications), each with KM's
command line and its Protégé plugin, and the four fixes they led to. Notes:
`docs/RELEASE-1.9.0.md`. Also contains the release merge of the proof
branches made after 1.8.0 (entries below).

### Fixed

- Missed subsumptions on the Konclude-port route: the saturation pre-pass
  shared a class's node with its told superclass although the class
  triggers an implication (`C ⊓ X → E`), so `E` was lost when `X` arrived
  later, e.g. through a transitive role. Konclude keeps such classes on their
  own node (`triggerImpHash`); the port now does too. Found by the
  random-ontology suite (`scaled-alchi-250-1`); KM 1.7.0 and 1.8.0 have the
  bug (`docs/KONCLUDE-HT-ALGORITHM-PROOF.md`, section 7).
- Missed subsumptions on the Konclude-port route with an individual whose
  role assertions meet a new successor: with `r` functional and inverse
  functional, `A ⊑ ∃r.{a}`, `C ⊑ ∃r⁻.A ⊓ ∃r⁻.D` and `r(a, a)`, KM missed
  `C ⊑ A` and `C ⊑ D`. The class test kept `a`'s assertion `r(a, a)` in the
  cached consistency model while `a` got a new r⁻-successor, so the at-most
  restriction at `a` never saw both. New links of such an individual now make
  KM recheck whether the cached assertions are needed. Found by the
  justification-suite rerun; every release back to 1.6.5 has the bug
  (`docs/KONCLUDE-HT-ALGORITHM-PROOF.md`, section 7).
- `km explain` (and the Protégé plugin's explanations) could return a
  justification that strictly contains another one. Declarations and
  annotation axioms are no longer deletion candidates: they stay in every
  candidate subset and are not part of any justification. A returned set
  that strictly contains another is withheld. Found by the justification
  suite (3 of 406 queries).
- The Protégé plugin was much slower than `km classify` on large ABoxes:
  the OWL API writer puts `#` banner comments into the functional syntax it
  hands to `km`, and KM's ABox quotient reader rejected comments, so these
  inputs lost the quotient (ore_ont_1886: 18 s instead of 2 s). The reader
  now skips comments like the main parser. `KM_PLUGIN_TIMING=1` prints the
  plugin's phase times on stderr.
- Wrong answers found by the proof work: EL `⊤`/`⊥` IRI collision and
  sparse-Horn reader cases, role automata on every route, CB with equivalent
  transitive roles and chains (missed subsumption), CB class dropping, and
  the Konclude port's probe-root NN rule (two wrong answers). Details in
  `docs/EL-RUST-REFINEMENT.md`, `docs/CB-ALGORITHM-PROOF.md`,
  `docs/FRONTEND-AUTOMATA.md` and `docs/KONCLUDE-HT-ALGORITHM-PROOF.md`.

### Changed

- KM's own hypertableau (`hypertableau::Ht` and the older `Tableau`) no
  longer publishes answers: it answered "consistent" on twelve known
  inconsistent inputs (negative role assertions or `SameIndividual` with
  chains or transitivity, `Trans(t)` with `∀t.C`). The routes `ht_general`,
  `ht_qo`, `ht_shoq`, `ht_card`, `ht_features`, `ht_full`, `card_fn` and
  `nominal_ni_tbox` are refused (exit 2); automatic routes answer with the
  Konclude port or the CB engine. HT Lean certification and the DL-safe
  rules route are unaffected; `KM_EXPERIMENTAL_OWN_HT=1` is an off-by-default
  opt-in for the engine's own tests (`docs/OWN-HT-OFF.md`).
- Merged the proof branches: EL, CB and Konclude-port algorithm proofs in
  Lean, the certified classification flags `--el-front-checker` and
  `--cbalg-checker`, and the role-automaton frontend
  (`docs/RELEASE-MERGE-1.8.x.md`).
- Plain `km classify` prints no `SUB` row whose subclass is unsatisfiable,
  on every route; the class is listed under `unsatisfiable` (`UNSAT`) only.
  Before, EL routes printed every derived superclass of such a class, CB
  routes some and tableau routes none, so the answer depended on the route.
  The extended outputs (`--realize`, `--properties`, `--top`) already did
  this. `km classify --cbalg-checker` now publishes such answers.

## [1.8.0] - 2026-11-28

Lean completeness proof for SROIQ-regular ontologies. Notes:
`docs/RELEASE-1.8.0.md`. The production engine's answers are unchanged.

### Added

- Lean proof that the reference procedure always terminates and decides OWL 2
  consistency on inputs whose property hierarchy is SROIQ-regular (Horrocks,
  Kutz and Sattler 2006, Definition 2), with simple counting roles and
  supported datatype facets (`docs/HKS-ROLE-COMPLETENESS.md`).
- `docs/OWL2-ROLE-ORDER-GAP.md`: the W3C OWL 2 property-order condition is
  weaker than SROIQ regularity and admits encodings of context-free grammar
  disjointness; Lean proofs and an OWL API/HermiT comparison.
- Lean proofs for length facets on strings, URIs and binary values, Unicode
  pattern cell counts, finite nominal covers, rule and object-key query rows,
  and original-source query reductions.

### Changed

- Strict mode refuses unchecked session, model, worker and extended API
  output.
- The Protégé plugin checks Boolean queries, data assertions, general subclass
  queries and complete named class hierarchies against the original input.

### Fixed

- The checker deadline now covers inherited pipes and startup retries.

## [1.7.0] - 2026-11-25

OWL 2 DL coverage, HermiT parity in Protégé, faster and smaller runs, and
fixes for wrong answers. Notes: `docs/RELEASE-1.7.0.md`. Errata for earlier releases:
`docs/ERRATA-1.6.5.md`. Plan and results: `docs/V1.7.0-PLAN.md`,
`docs/V1.7.0-PARITY-FINAL.md`, `docs/V1.7.0-SPEED.md`,
`docs/V1.7.0-NOMINAL-COVER.md`.

Open items (date, final-commit numbers, assets) are listed at the end of
"Evidence" below.

### Summary

- Query rows: `--realize` (TYPE, SAME), `--values` (VALUE), `--different`
  (DIFFERENT), `--properties`, `--data-properties`, `--top`. The Protégé
  plugin answers the `OWLReasoner` methods HermiT answers by reducing them
  to km runs.
- `--lenient` reads inputs that OWL API and HermiT load in Protégé but that
  strict OWL 2 DL checking rejects. `--unknown-datatypes=free` reads
  datatypes outside the OWL 2 datatype map as fresh datatypes.
- `--export-model FILE` writes a finite model (`km-model-v1`, see
  `docs/MODEL-EXPORT.md`).
- Finite-cover route: ontologies with a cover `⊤ ⊑ {o1, …, ok}` of up to
  four individuals no longer take minutes on small inputs
  (`docs/V1.7.0-NOMINAL-COVER.md`).
- Certificates: a checker proved in Lean accepts a model for the negative
  answers of an input, and a refutation certificate for inconsistent
  inputs. Coverage is partial; see the release notes.
- Speed and memory: see the release notes.
- Wrong answers fixed (see "Fixed" below). Releases up to v1.6.5 can miss
  an inconsistency, unsatisfiable classes or subsumptions on some inputs.
  See `docs/ERRATA-1.6.5.md`.

### Fixed (wrong answers)

Details, reproducers and which releases have each item:
`docs/ERRATA-1.6.5.md`, `docs/errata/1.6.5/`. Items 1 to 14 are in v1.6.5.

1. Saturation cache confirmed a label that it had not covered
   (`19b80195`, `af790502`, `554a72e7`): missed inconsistencies.
2. Functional merge kept one polarity per concept (`8a34a1e3`).
3. Value merges in saturation (`6b5e1613`): `A ⊑ ≥2 d` over a one-value
   range was satisfiable.
4. Universals over transitive roles were applied along one edge only on the
   CB routes (`a111e343`, `eb04beb3`, `d21a49e0`).
5. N-ary axioms with repeated operands are sets, as in the OWL API
   (`f2710130`, `bfb7be93`): `DisjointClasses(B D D)` no longer makes `D`
   unsatisfiable.
6. Classes that occur only as cardinality fillers get HT rows (`04a49e49`).
7. Bridge root label keeps the concepts of the substitute chain
   (`ee79d91a`).
8. HT cardinality number rule is a decision (`4acc762d`, `c6ff52f6`).
9. Certified EL arm: a node with an edge to a dead node is dead in that
   pass (`1f71bc91`).
10. A nominal in a domain or range blocks the separability certificate
    (`482a3458`).
11. Nominal CB routes: r-Succ offers the labels of individuals over every
    edge, as in the rule of arXiv:1805.01396, with a ground-unit cut; the
    Lean closure is extended (`30c850c4`, `a84969a4`, `9bd68cb6`,
    `24d50930`).
12. Rule worker: a self atom matches loop edges only (`b15cf0d8`).
13. Plugin: property values through anonymous individuals go to exact
    probes (`b6cb3438`, `34f9e651`).
14. OWL/XML input: full IRIs on conversion (issue #6, `df2529cf`); `km
    features` scans constructs after the conversion (issue #7, `42da1e86`).
    Reported by Michel Dumontier.
15. Not in v1.6.5: `--different` rows no longer depend on hash order and
    come from the model plan, with nine further causes fixed
    (`cc4529fc`, `cae7cc6e`, `71272d09`); optimized blocking reads the
    blocker's unapplied restrictions (`c11e5db6`); after an interrupted query
    the plugin answers correctly and starts fresh runs (`43beadd0`).

### Fixed since rc2 (third candidate)

- Wrong answer in rc1 and rc2 only: two values of a functional data property
  on one individual were reported consistent when another individual also
  had a value (`c616d963`, `1845fd9f`; regression from `bfb7be93`).
- Plugin: `getDataPropertyValues` next to integer facet restrictions
  (`1845fd9f`); no orphaned km processes, batch runs survive a per-call time
  out, temporary files cleaned up (`39f1d6b4`). Open: a one-shot km started
  by a JVM killed with SIGKILL runs to the end of its time limit.
- Engine: demand-driven r-Succ offers with Lean module `CBRSuccDemand`
  (`7616d8b7`): 407 of 503 newly silent sweep cases answer again;
  `ore_ont_13584` data-value batch 2.0 s (51 s on rc2). KM builds on macOS
  and Windows again.
- Plugin: interrupt and dispose return after stopped runs have cleaned up;
  a stopped batch always ends its call with the stop (`ad1411b3`).
- New: `km classify --iris full` (or `KM_IRIS=full`) prints full IRIs in
  every output for every input syntax; default unchanged
  (`docs/INPUT-FORMATS.md`, "Entity names in output"; issue #8, reported by
  Michel Dumontier).
- Release candidates: rc1 `caf9c171`, rc2 `9e6761f3`, rc3 `c63f3a44` (see
  `docs/RELEASE-1.7.0.md`).

### Changed

- Rule ontologies under certificate modes: the rules route runs first only
  when a rules certificate is requested by name, with a 30 s budget
  (`2baf64c2`). Under `KM_LEAN_CHECKERS` they take the default path and
  record a `cannot_check` event; wiring `rules-cert-check` into
  `KM_LEAN_CHECKERS` is open.
- r-Succ root-edge offers carry central labels only, as the Lean closure
  states (`73223020`).

### Removed

- The forced routes `tableau` and `tab_race` (`62ad6911`). They published
  wrong subsumptions with `DROPPED 0` on 15 sweep cases, and no automatic
  path reached them. The `km tableau` worker stays.

### Known limits

- The complete r-Succ rule costs time on some synthetic nominal inputs. With
  demand-driven offers, 407 of 503 newly silent sweep cases answer again.
  The cost stays on inputs where many individuals may equal the same nominal
  (the `f9001` family: one probe 1.2 s before the rule, over 120 s now) and
  on two `--realize --values --different` examples (about 30 s to about
  170 s). No pool input is affected (`docs/NOMINALS-CB.md`, 13.2 and 14).
- `ore_ont_12451` takes about 44 s (6 s in v1.6.5). `ore_ont_10926`, `1673`
  and `12128` use 13 to 16 percent more memory.

### Evidence

Measured on the third release candidate (`c63f3a44`) or its parent
`07fba7aa`, as stated.

- Release chain on `07fba7aa`: five Lean gates pass (elc 9, routing 311, ht
  254, cb 44, rules 40 tests; 0 `sorryAx`); axiom audit only `propext`,
  `Classical.choice`, `Quot.sound`; Rust step 3,810 passed, 0 failed, 12
  ignored; Java 219 tests, 0 failures.
- Pool: 1,696 of 1,708 solved, answers identical at every gate.
- Held-out (585 inputs, rc1 PGO binary, same run as Konclude v0.7.0-1138):
  KM 579 solved, mean 1.36 s, median 0.129 s, median memory 30.9 MiB;
  Konclude 578, 2.07 s, 0.186 s, 48.1 MiB; v1.6.5 (plain build) 578, 3.57 s,
  0.169 s, 72.5 MiB.
- Checkers-on pool run (`07fba7aa`): 1,696 solved, 1,621 fully certified, 75
  not certified, 0 rejected.
- Two TBox sweeps of 20,200 cases on 12 routes: 0 unsound, 0 incomplete. The
  automatic route gives no answer on 176 and 197 cases per round (129 and
  151 before the complete r-Succ rule). 64,000-case campaign: 0 wrong
  answers.
- Protégé parity (rc3, 349 ontologies): 554,406 comparable calls equal, KM
  right in 2,153 differing calls, HermiT right in 0, 46 declined, KM
  timeouts 2,211.

Items measured on the final commit:

- Release date: 2026-11-25
- Final-commit release chain: on `e6257322`, five Lean gates pass (elc 9, routing 311, ht 254, cb 44, rules 40; 0 `sorryAx`), axiom audit clean over 66,891 constants, Rust step 3,818 passed and 0 failed, Java 219 of 219
- Final held-out timing table against Konclude: final PGO binary, 585 inputs, same run: KM 579 solved, mean 1.70 s, median 0.141 s, median memory 31.2 MiB; Konclude 578, 2.06 s, 0.169 s, 48.5 MiB (times over the 577 inputs both solve)
- Final checkers-on counts: on `e6257322`, 1,696 solved, 1,618 fully certified, 78 not certified, 0 rejected
- Assets: listed on the GitHub release page, with a `SHA256SUMS` file; the Linux x86_64 PGO binary has sha256 `80819d30889401e680a11b1c6352fbf735f5d25700b6a405f5af04da5dfdfec3`

### Entries from the development log

The entries below were written during development. Several (E7, E8, E12,
E17, E18, E19, E20) also shipped in v1.6.5; see `docs/RELEASE-1.6.5.md` at
the tag `v1.6.5`.

### Engine

- Cheaper chain-consumer markers (E12 cost): a letter of a marker automaton
  whose every edge the clause stream already carries as an edge of another
  letter with the same moves (a reversed sub-role of an inverse, such as
  `starts⁻` beside `has_part` when `starts ⊑ part_of ≡ has_part⁻`, or a
  told sub-role beside its super-role) is dropped before the automaton is
  compared with the existing encodings and before its clauses are emitted.
  Consumers whose language then equals the same-orientation one keep their
  old clauses, and the remaining families no longer copy every edge of such
  letters into a group role. Paths over the stream's edges are the same, so
  answers are unchanged. Measured on one core against v1.6.4:
  `ore_ont_13242` 3.79 GB, 28.4 s → 2.38 GB, 25.5 s (v1.6.4 2.39 GB,
  23.5 s); `ore_ont_11695` 1.99 GB, 53.8 s → 1.61 GB, 48.6 s (1.63 GB,
  46.0 s); `ore_ont_10838` 2.76 GB, 118 s → 2.61 GB, 113 s (2.49 GB,
  110 s). The `ore_ont_9540` growth (0.75 → 10.7 GB) does not come from the
  chain encoding (it is unchanged with the encoding switched off); it starts
  with the bridge commit `6f2c0a8e` (no lazy definition for an absorption
  trigger name).
- `km classify --values` reports every entailed object property assertion
  between named individuals (`VALUE r a b`) and `--different` every
  entailed pair of different named individuals (`DIFFERENT a b`, `a < b`),
  from the one classification that realization already runs: fresh classes
  `∃r.{b}` and `¬{b}` next to the individual probes `{a}` (W5b,
  `orchestrate::abox_rows`). JSON keys `values`, `different`.
- Fixed: a speculative bridge attempt that declined left the frontend
  counters of its own run behind, and the answer of the route that
  published carried them (`{¬h(c,1), SameIndividual(d,c)}` was published
  with `DROPPED 1`, the `SameIndividual` the object-guard attempt does not
  represent). The counters are saved before each attempt and restored when
  it declines.
- `km classify --data-properties` reports the data property hierarchy
  (`SUBDATAPROP`), empty data properties (`BOTDATAPROP`), data property
  domains (`DATADOMAIN`) and disjoint data properties (`DISJOINTDATAPROP`)
  (W6), by fresh classes `∃p.{v}` over an opaque fresh literal `v`; see
  `docs/PROPERTIES.md`.
- Inverse property operands (E9): `SubObjectPropertyOf` with
  `ObjectInverseOf` on either side or both, `EquivalentObjectProperties`
  and `DisjointObjectProperties` with inverse members, and the
  characteristics of an inverse (`Functional(r⁻)` is `InverseFunctional(r)`
  and the converse; the others are those of `r`) are read in
  `km classify` and `km incremental-source`. `r⁻ ⊑ s⁻` is `r ⊑ s`; a mixed
  pair uses the converse proxy `__inv__r` of the chain encoding. Before,
  km refused them ("named role expected"), and `DisjointObjectProperties`
  with an inverse member became a disjointness with the empty role name.
  `InverseObjectProperties` takes object property expressions (the vendored
  functional-syntax grammar accepted only names). `ObjectPropertyAtom` of an inverse in
  a rule swaps its arguments. Tests: `tests/inverse_property_axioms.rs`
  (HermiT rows).
- `--unknown-datatypes=free` (W7): datatypes outside the OWL 2 datatype map
  are read as fresh datatypes and their literals as opaque values instead
  of being rejected; default `strict`. Semantics and the HermiT comparison:
  `docs/DATATYPES.md`, "Unknown datatypes".
- DL-safe rules (W8): a data variable that occurs in a rule body only in
  one `DataPropertyAtom(p t ?v)` and in `DataRangeAtom`s becomes the class
  atom `DataSomeValuesFrom(p D)(t)` (`frontend::rule_data_atoms`), so such
  rules are no longer refused. Joins on a data variable, data variables in
  heads and built-ins stay unsupported.
- The `symbolic_source_classification` decline test uses a data
  restriction in a nominal assertion: the universal role as a sub-role is
  now encoded (E8) and the symbolic bridge accepts it.
- Temporary files (E11): every temporary file of a run lives in one
  per-run directory `$TMPDIR/km-run-<pid>-<nonce>/` that the supervisor
  creates and exports to its workers (`KM_RUN_TMPDIR`) and removes on
  normal exit, error exit (`atexit`) and SIGTERM, SIGINT and SIGHUP (a
  handler using raw system calls that then re-raises the signal). At start a
  supervisor removes run directories and legacy `km-<pid>-*` files of dead
  processes. On 22 runs with a fresh `TMPDIR` (16 normal, 4 killed by
  `timeout 5`, one SIGTERM and one SIGINT to the supervisor alone, one error
  exit) nothing is left; v1.7.0 development left 6 files.
- Memory (E4, E5): km turns transparent huge pages off for its process tree
  at start (`PR_SET_THP_DISABLE`; `KM_KEEP_THP=1` keeps the system
  setting), and the supervisor returns freed heap pages before it waits on a
  worker.
- Library tests no longer race on the process environment (E13). One
  crate-wide read/write lock (`src/test_env.rs`) replaces the four
  per-module locks that did not exclude each other; every library test
  takes it, exclusively when it changes the environment or drives code
  that does (824 tests), shared otherwise (2,356 tests). Three consecutive
  full `cargo test --release --lib` runs now fail the same 21 tests, all of
  which need the Lean checker binaries. The suite takes about 25 s
  instead of 5 s.
- Fixed (E19, wrong answer): the native bridge reported `{a} ⊓ {b}`
  satisfiable when a functional data property separates `a` from `b` and
  a data value is asserted for both individuals (`g(a,0)`, `g(b,255)`,
  `h(b,0)`, `g` functional; ore_ont_15667's `ColorBlue`, `ColorCyan`).
  Root cause: the bridge realises a value singleton `v(y₁) ∧ v(y₂) → y₁ ≈ y₂`
  by merging the two carriers and moving the incoming links of one to the
  other, so `a`'s `g`-successor with value 0 became one node with `b`'s
  `h`-successor, a child of `b`. The nominal merge of `b` into `a` then
  pruned that child (and its link from `a`), but `a`'s `∃g.{0}` had already
  been processed and was never queued again; `a` ended with one live
  `g`-successor (255) and no clash. The hypertableau rules apply whenever
  their premise holds and to unpruned nodes only, so the bridge now (1)
  skips pruned nodes when it looks for singleton carriers, and (2) after a
  merge prunes nodes on an input with value singletons, queues the
  generating concepts (`∃`, `≥`, `¬∀`, `¬≤`) of every live neighbour of a
  pruned node again (the some and at-least rules create a successor only
  when no live witness exists). The stopgap that kept such sources off the
  bridge (`shared_data_value_hazard`) is removed: ore_ont_15063 (timed out
  at 300 s) is back to 13 s, ore_ont_934 (timed out) to 1.0 s, 15680 and
  4609 from 77 s to 23 s, 7610 from 42 s to 4 s, all with the answers of
  the release before the stopgap (15063 agrees with HermiT). The bridge's
  saturation-coupling gate on inputs with a consumed value singleton is
  removed too (it cost ore_ont_15623 its 0.8 s, and 15074 and 15687;
  `KM_BRIDGE_SINGLETON_SATEXP_GATE=1` restores it for diagnosis).
- Fixed (wrong answer, found by the E19 differential): `{Functional(k),
  {c} ⊑ ¬C, C ≡ =1 k.xsd:integer, k(c,2)}` was reported consistent (the
  ground-rule data source and the native bridge). The bridge encoded
  `{c} ⊑ ¬C` as an inclusion absorbed onto the trigger `C` and then made
  `C` a lazily unfolded definition (`C → D`, `¬C → ¬D`) because `D` is not
  fully triggerable; a node in `D` never receives `C`, so the inclusion
  never fired. A name in a trigger position of an absorbed inclusion is no
  longer a lazy definition unless its definition is fully triggerable; its
  equivalence becomes the two inclusions.
- The chain-consumer encoding emits fewer clauses: consumers with an empty
  seed are skipped when the last (first) letters already carry an equal
  plain consumer, letters of roles that nothing creates edges for are
  dropped, symmetric roles are their own converse, and letters with equal
  transitions share one internal super-role.
- Fixed a regression of the repeated-ABox-axiom count: repeats produced
  by the data-assertion conversion were counted as source repeats, so the
  native ABox coverage check declined on data ABoxes.
- The CB translation drops and counts a body equality between an
  individual and a non-central variable.
- Fixed (wrong answer, since v1.4.4): `{r(a,b), ¬r(a,c)}` was reported
  inconsistent. The CB worker read the ground negative assertion as
  `r(x,c) → x ≉ a`, and Hyper binds the non-central individual `c` like a
  variable, so any `r(a,·)` edge refuted it. The nominal clause stream now
  carries the guarded form `{a}(x) ∧ r(x,y) ∧ {c}(y) → ⊥` over exact
  nominal proxies (the form the native bridge already used), and the CB
  translation drops and counts any remaining ground form.
- Fixed (wrong answer, since v1.4.4): over ground role assertions a `∀`
  consumer of a transitive role depended on the order of the assertions
  (`Transitive(p)`, `p(a,b)`, `p(b,c)`, `a : ¬∃p.{c}` was consistent in
  one order). In the nominal clause stream with an ABox, transitive roles
  now get the forward role-automaton markers of the chain encoding.
- A repeated ABox axiom (for example `SameIndividual(a b)` twice) made
  the native bridge's ABox coverage check decline, and the answer of the
  fallback route was published with the declined attempt's `DROPPED`
  count. Repeats are counted as covered.
- `km classify --realize` and `--properties` ran their workers with
  `KM_THREADS=16` (the route bundle's value) when the caller set a
  smaller `KM_THREADS`. Route bundles now never exceed the caller's value.
- Fixed (E12, wrong answers): the CB clause stream lost consequences of
  role chains for every consumer of a chain-derived role other than a
  plain existential over same-orientation roles: `∀r.C` and ranges of a
  chain super-role, consumers of its inverse, negated existentials,
  existentials without a filler, and longer chains through such roles.
  Example: `s ∘ t ∘ t⁻ ⊑ r`, `⊤ ⊑ ∃t.{g}`, `A ⊑ ∃s.⊤`, `A ⊑ ∀r.C`
  entails `A ⊑ C`, which km missed; so did `s ∘ t ∘ u ⊑ r`,
  `A ⊑ ∃s.∃t.∃u.D`, `A ⊑ ∀r.C` for `A ⊑ ∃r.(C ⊓ D)`. Answers were wrong
  whenever CB answered: every chain of three or more roles (the native
  bridge fences them), every nominal input and every bridge deferral. The
  frontend now adds a complete role-automaton encoding for these
  consumers (`preprocess::chain_consumer_automaton_clauses`): forward
  markers for consumers with a head on the role's target, backward
  markers otherwise, over an automaton that unfolds sub-roles in both
  orientations, chains and transitivity, determinized and minimized,
  with one marker family per role and seed condition. Consumers that the
  existing same-orientation encodings already cover (their language equals
  the full one) keep their old clauses. The CB rules are unchanged.
  Consumers outside the encodable shape are counted as dropped
  (`RoleChainConsumer`); none occurs in the corpus. Of 1,708 pool inputs,
  326 have a role chain; the clause stream changes on 87 of them, and no
  completed answer changes. Ranges of chain super-roles cost memory on
  some large OBO inputs (ore_ont_12208 about 1.4 to 2.5 times, 1028 about
  1.8 times). Tests: `tests/role_chain_consumers.rs` (26 HermiT-checked
  cases on the automatic, nominal-CB and plain-CB routes).
- `km classify --properties` reports the inferred object property
  hierarchy (`SUBPROP r f`, with `f` a named property or
  `ObjectInverseOf(s)`), the properties equivalent to
  `owl:topObjectProperty` (`TOPPROP`) and `owl:bottomObjectProperty`
  (`BOTPROP`), and the entailed named domains and ranges (`DOMAIN`,
  `RANGE`), after the class rows. JSON output carries them under
  `subproperties`, `topproperties`, `bottomproperties`, `domains` and
  `ranges`. It combines with `--lines` and `--realize` (one
  classification answers both). The rows come from the classification of
  the source extended with fresh classes `P_e ≡ ∃e.B` per property
  expression, for a fresh class `B`, the same reduction as `--realize`
  (see the cheaper revision below). Without the flag the output is
  unchanged. See `docs/PROPERTIES.md`.
- Fixed (E7): `ObjectPropertyDomain(r owl:Nothing)` and
  `ObjectPropertyRange(r owl:Nothing)` were dropped without being counted,
  so classes that need an `r` edge were not reported unsatisfiable. They
  are now clausified as `∃r.⊤ ⊑ ⊥` and `⊤ ⊑ ∀r.⊥`.
- Fixed (E8): `owl:topObjectProperty` outside class restrictions and
  domain and range axioms (as a sub-property, in a chain, in equivalent or
  inverse property axioms, characteristics, assertions and rule atoms) was
  read as an ordinary property, and its other occurrences were then not
  rewritten either, which lost consequences. Every such position is now
  encoded exactly through the nominal hub of the universal-role rewrite
  (`U` becomes the chain `S ∘ S⁻`) or removed as a tautology. Keys are
  rewritten to rules first, so a key on `owl:topObjectProperty` is encoded
  too.
- `km classify --properties` is much cheaper (plan section 12, W2b). The
  domains are the named superclasses of `P_r ≡ ∃r.B` (`Dom_r` and `Ran_r`
  are gone); `P_⊤` is added only when the source uses
  `owl:topObjectProperty` or an object nominal; on an inverse-free source
  (no inverses, symmetric, inverse functional or reflexive properties, self
  restrictions, nominals, universal role, rules or keys) no inverse probes
  are added and the ranges come from a second classification with fresh
  asserted pairs `r(a_r, b_r)`. On 32 ORE inputs every inverse-free input now
  takes at most three times its plain time plus one second (ore_ont_10009:
  77 s to 0.9 s; ore_ont_9800: over 300 s to 5.9 s), and the rows agree with
  HermiT 1.4.3 on 60 ORE inputs and the hand cases except the known HermiT
  miss. When the positive-EL ABox certificate declines a probe extension,
  KM now classifies it on the general route instead of failing.
- `km classify --top` (E1) reports the named classes equivalent to
  `owl:Thing` as `TOP<TAB>C` rows after the class rows (JSON key `top`),
  so a consumer can build the Top node. km reads them off one fresh class
  `T ≡ owl:Thing` added to the classified ontology (`T ⊑ C` iff `C` is
  equivalent to `owl:Thing`), the same conservative reduction as
  `--realize`. It combines with `--realize` and `--properties` in one run;
  without the flag the output is unchanged. The incremental sessions do not
  report these rows (their protocol has no place for them yet).

## [1.6.4] - 2026-11-14

Fixes issue #5: FLOPO annotation classes with negated qualities, which
did not classify in 300 s, now classify in about 17 s. No proof changes.
Notes: `docs/RELEASE-1.6.4.md`.

### Engine

- `km classify` sets the release flags (`KM_HT_DDB`, `KM_HT_NATIVE_FULL`,
  `KM_CACHE_CONFORMANCE`, `KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE`,
  `KM_FAST_IRI_GRAMMAR`) when the caller leaves them unset
  (`routing::RELEASE_DEFAULTS`). Every release benchmark ran under them and
  `km incremental` already set them; plain `km classify` did not. Without
  `KM_HT_DDB` the konclude_ht bridge backtracks chronologically and the
  FLOPO inputs of issue #5 did not finish in 300 s; with it, 17.5 s (136
  negated definitions of one form and one of the other) and 133 s (the full
  reproducer). `KM_NO_RELEASE_DEFAULTS=1` restores the old behaviour.
- konclude_ht bridge, possible-subsumer verification: the satisfiability
  model's definition markers are kept for authoritative read-offs too, so a
  non-triggerable definition whose marker the model lacks is refuted
  without a probe and no longer enters the batched refutation probe. The
  batch is probed in chunks of at most 16 candidates
  (`KM_BRIDGE_BATCH_CHUNK`, 0 = one probe). Issue #5 reproducer: 132 s to
  17 s on one thread, same answer.

### Tests and release tools

- The `frontend_check` integration tests expect the v1.6.3 `el-then-sri`
  route (`procedure=sri`, no ALC budget); the v1.6.3 routing gate rejected
  the old expectations.
- The Java release step finds the Protégé 5 jar at
  `protege/target/protege5/kobayashi-marust-protege5-*.jar`.

### Protégé plugin

- Version 1.6.4; the plugin list descriptors point at the v1.6.4 jars.

## [1.6.3] - 2026-11-13

The proved OWL reference procedure extends from OWL EL and OWL ALC to
SHI: ALC with inverse roles, role hierarchies and transitive roles. km's
answers on those inputs can be certified against it, and the Protégé
plugin becomes installable from Protégé's plugin list with km bundled for
five platforms. No theorem of 1.6.0 to 1.6.2 changes. Notes:
`docs/RELEASE-1.6.3.md`.

### Lean

- `SRI`: a normal form for SHI ontologies with inverses and role chains,
  `translateSRI` from OWL with `translateSRI_correct`.
- A complete procedure on that normal form: candidate types closed under
  the rules, then elimination (`classify_spec`, `classifyF_spec` for the
  fast executable version); transitivity removed by `encTrans` with
  `encTrans_correct`.
- `OWL.Ontology.isSHI` (role inclusions and transitivity only);
  `owlSRIReference_sound` and `owlSRIReference_complete`: on every OWL SHI
  ontology the route publishes an answer that is exact for
  `OWL.EntailsSub`. `owlReferenceSHI` tries EL first, then SHI, and is
  complete on OWL EL and OWL SHI (OWL ALC included).
- `km-owl-reference --procedure el|alc|el-then-alc|sri|el-then-sri`; the
  default is `el-then-sri`, with no concept budget. Inputs with other
  role chains are declined, naming the first such axiom.

### Engine

- `KM_FRONTEND_CHECK=1` uses `km-owl-reference --procedure el-then-sri`.
  Off by default; the production routes are unchanged.
- The engine compiles for macOS and Windows (code that uses Unix process
  groups and signals is gated; Windows stops a child with `taskkill`).
  Linux behaviour is unchanged.

### Protégé plugin

- The plugin jar bundles `km` for linux-x86_64, linux-aarch64,
  macos-x86_64, macos-aarch64 and windows-x86_64 and unpacks the matching
  one to a per-user cache on first use (`km.bin` and `KM_BIN` still take
  precedence, `PATH` comes last).
- Two jars: `kobayashi-marust-protege5-1.6.3.jar` (Protégé 5.x, OWL API
  4) and `kobayashi-marust-protege6-1.6.3.jar` (Protégé 6.0.0-alpha-1,
  OWL API 5).
- CI (`.github/workflows/protege-plugin.yml`) builds km on all five
  platforms, builds and tests both jars, runs an installation test in
  Protégé 5.6.9 and 6.0.0-alpha-1, and attaches the jars to the release.
- Descriptors for the Protégé plugin lists in `protege/update-info/`.
  Licence BSD-3-Clause, copyright Robert Hoehndorf.

## [1.6.2] - 2026-11-13

The reference procedures get a proved frontend: from the OWL 2 functional
syntax text to an answer that is exact under the OWL 2 direct semantics,
for OWL EL and OWL ALC. km's answers on those inputs can be certified
against it. No theorem of 1.6.0 or 1.6.1 changes. Acceptance:
`docs/V1.6.2-ACCEPTANCE.md`; notes: `docs/RELEASE-1.6.2.md`.

### Lean

- `OWL.Semantics`: OWL 2 class expressions, axioms and the direct
  semantics; `OWL.Fragment`: the EL and ALC fragments and the probe lemmas
  (`unsatisfiable_iff_entailsSub_fresh`, `inconsistent_iff_entailsSub_fresh`).
- `OWL.Parse`: a functional-syntax parser with prefix expansion
  (FSS 2.4, 3.7); it agrees with the Rust parser on all 499 suite inputs of
  the fragment.
- `OWLFrontend.translateEL` and `translateALC` normalise OWL directly into
  the reference procedures' normal forms with polarity definers;
  `translateEL_correct`, `translateALC_correct`.
- `owlReference_sound` and `owlReference_complete`: the OWL reference
  procedure publishes on every OWL EL and OWL ALC ontology, and what it
  publishes is exact for `OWL.EntailsSub`; `owlReadout_exact` covers what
  the executable prints.
- `km-owl-reference`: the executable (`owl-sparse-v1` output; exit codes
  0, 2, 3, 4 as `km-el-reference`; ALC budget of 16 concept names).

### Engine

- `KM_FRONTEND_CHECK=1` compares km's answer with `km-owl-reference`
  (`KM_OWL_REFERENCE_CHECKER`, budget `KM_FRONTEND_CHECK_BUDGET_S`);
  disagreement fails closed with exit 6, a decline changes nothing. Off by
  default.
- OWL functional syntax parsing follows the specification on IRI identity:
  an abbreviated IRI and its expansion denote one entity, builtins and
  datatypes are recognised by their expanded IRI, whitespace is U+20, U+9,
  U+A, U+D and comments end at LF or CR. Malformed input (missing operands,
  `SubClassOf()`, non-ASCII bytes in bare words, nested `ObjectInverseOf`)
  gives a parse error with exit 2 instead of a panic. Inputs that spell each
  entity one way print the same answer as before.

### Certification

- The routing gate builds and audits the OWL frontend and checks
  `km-owl-reference` and `engine/tests/frontend_check.rs`.

## [1.6.1] - 2026-11-12

The reference stage of 1.6.0 scales to the suite's large inputs and its
failures name their cause. No theorem of 1.6.0 changes. Acceptance:
`docs/V1.6.1-ACCEPTANCE.md`; notes: `docs/RELEASE-1.6.1.md`.

### Lean

- `SparseTaxonomy`: the sparse reference answer (one row per requested
  name: unsatisfiability flag, named subsumers), its dense denotation, and
  the agreement theorems `sparseElReference_agrees` and
  `sparseAlcReference_agrees` with the 1.6.0 executions, plus
  `sparseElReference_correct`, `sparseAlcReference_correct`,
  `sparseElReference_complete` and `sparseAlcReference_complete`.
- Tail-recursive `@[csimp]` twins, each proved equal to its original, for
  `parseSource`, `maxNatList`, `compileDirect`, `collectRoleHalves`,
  `collectFillerHalves`, `mergeHalvesFuel`, `mergePairs`,
  `zipSortedHalves` (EL recogniser) and `listMax`, `buildIndexedClauses`,
  `assignFnNames` (ALC recogniser). The routing gate audits all eleven.

### km-el-reference and the reference stage

- Output format `sparse-v1`; publication takes the correctness proof
  (`publishSparse`) in place of the runtime recheck; streamed output.
- Read failures exit 2 (`failed to read`), later I/O failures exit 4
  (`io error`); `KM_REFERENCE_TIMING=1` prints per-phase timing.
- Rust: parses the sparse rows without an N x N structure and declines on
  any shape deviation; decline reasons come from stderr first and skip
  timing lines; the metadata guard names the condition that fired.

### Measurement

- Forced suite on Ibex: 575 of 592 recognised inputs published (1.6.0:
  378), none lost, 0 disagreements with the production answer over 1,781
  inputs (`results/agents/2026-11-12/v161-q2/`).

## [1.6.0] - 2026-11-12

Version 1.6.0 is the completeness release. The Lean routing capstone no
longer assumes that the selected procedure or its fallback is complete:
the two assumed fields are gone, the supervisor is instantiated, and
completeness is proved on the EL and ALC fragments of the common clause
source through two executable reference procedures that the shipped
binary runs after its production routes decline. The acceptance contract
is `docs/V1.6.0-ACCEPTANCE.md`; the plan and the exact statement of the
claim are `docs/V1.6.0-COMPLETENESS-PLAN.md`; the campaign log is
`docs/V1.6.0-STATUS.md`.

### Lean: completeness

- `KMAutomaticSupervisor.CertifiedSupervisor` and
  `KMConcreteAutomaticSupervisor.ConcreteSupervisor` lose the fields
  `selectedComplete` and `fallbackComplete`. Coverage is the predicate
  `CoversAt`; soundness is unconditional; the completeness theorems take
  coverage as a hypothesis (`completeAt`, `complete_on`,
  `sound_and_complete`).
- `ELCompletionRelativeRefinement`: closure obligations relative to a
  context universe (`ClosedStateOn`), with the exact readout theorems.
- `ELReferenceSaturation`: an executable fixpoint of the NF1 to NF7
  completion closure, proved closed on its universe and sound; the readout
  `referenceBit` is exact (`referenceBit_exact`).
- `ELCommonSourceRecognizer`: `recognizeEL` reads the common clause source
  as a pure EL ontology (NF1 to NF7, reflexive roles, role domains, binary
  and n-ary conjunction bodies through fresh NF2 prefix chains,
  disjointness) and fails closed otherwise; `recognizeEL_entails_iff`
  and `recognizeEL_unsat_iff` state that the reading changes no requested
  subsumption and no inconsistency verdict. The existential pairing is a
  merge-sort pass (linear up to the sort).
- `ALCReferenceSaturation`: a computable twin of
  `CompletenessStrategy.saturate` (`saturateC_eq`) with the exact readout
  `alcBit_exact`; `ALCCommonSourceRecognizer`: `recognizeALC` inverting
  `CBALCEncoding.encode` with `recognizeALC_entails_iff`.
- `KMConcreteWorkerAdapters`: evidence constructors `elReference` and
  `alcReference` whose acceptance recomputes the reference answer;
  `elReferenceExecution`, `alcReferenceExecution` and their totality
  theorems; `KMRequestedExecution.orElse` with both coverage lemmas.
- `KMSupervisorInstance`: `kmSupervisor rust decide`, for every
  fail-closed executor and every router decision, with
  `kmSupervisor_sound`, `kmSupervisor_complete_on_EL`,
  `kmSupervisor_complete_on_ALC` and `kmSupervisor_complete_on_EL_or_ALC`,
  all at `[propext, Classical.choice, Quot.sound]`.
- The boundary is stated in `docs/CERTIFICATION-ROADMAP.md` and
  `lean/README.md`: complete up to resource exhaustion on the recognised
  fragments; the frontend, role hierarchies, inverses, chains, nominals,
  cardinalities, data and rules remain outside. The hypertableau and CB
  completeness status is surveyed in
  `docs/history/SURVEY-HT-CB-COMPLETENESS-2026-11-09.md`.

### Shipped reference stage

- `km-el-reference` (Lean executable): reads the engine's normalised
  clause stream and the requested names, runs the EL reference and then
  the ALC reference (`--procedure el|alc|el-then-alc`), rechecks every
  publication with `requestedExactAccept`, and prints the matrix;
  `--recognize-only` reports fragment membership. The ALC procedure is
  exponential and runs under the signature budget
  `KM_ALC_REFERENCE_MAX_CONCEPTS` (default 16).
- `km classify` on the automatic route runs the reference stage after the
  selected route and its exact fallback have declined
  (`KM_REFERENCE_STAGE=0` disables it; `KM_REFERENCE_FORCE=1` forces every
  production route to decline; `KM_KEEP_CLAUSES=<dir>` saves the clause
  stream). Integration tests `engine/tests/reference_stage.rs`; the
  routing gate builds the binary, audits the new theorems and runs the
  tests.
- Fragment measurement on the 593 `elc`-routed inputs of the checkers-on
  suite: 592 recognised, including all 585 ORE inputs; recogniser time
  0.17 s median, 32 s maximum (2.9 million clauses).

## [1.5.5] - 2026-11-09

Version 1.5.5 fixes every soundness and completeness defect found since
v1.5.4, including the fr282 dropped-rule miss, the nominal-mode items
deferred from v1.5.4 and nine defects of the ported Konclude bridge found
after the first candidate, adds exact native data-value reasoning, and
recovers the speed of v1.5.3 without a performance amendment (released
from a4bb4808 after candidates rc1 of 2026-11-01, not released, and rc3). Every calculus or
encoding change is covered by a Lean theorem or by a Lean checker whose
acceptance implies exactness. The acceptance contract is
`docs/V1.5.5-ACCEPTANCE.md`; the campaign log is `docs/V1.5.5-STATUS.md`.

### Correctness: wrong answers fixed

- Rules route: any consistent ontology with an executable DL-safe rule and
  an object nominal published the CB taxonomy without its rules and counted
  them as `DROPPED` (119 of 400 generated `fr` seeds in v1.5.4). The rule
  worker now classifies its own input, and binary object-atom rules beside a
  TBox nominal and a data property get a verdict (`fix/v155-fr282-dropped-rules`).
- Nominal CB route: side condition (*) blocked every r-Succ push of a query
  context whose element may be an individual, so `r1600` missed `B ⊑ A` on
  the automatic route; the nominal-label cache read units off an ordered
  ground context. Both fixed (`fix/v155-nominal-r1600`; docs/NOMINALS-CB.md
  10.1).
- R3 and unannounced individuals: four counterexample motifs against HermiT
  (v1.5.4 missed 480 of 2,000 and 155 of 1,000 motif seeds on the exact
  `nominals` route). R3 now delivers every clause inside the announced
  interface and R2 orders ground (in)equalities only against literals
  sharing an individual (`lean/ContextCalculus/ExchangeEquality.lean`;
  docs/PER-CONTEXT-ORDERING.md section 8).
- Bridge (ported Konclude algorithm): three defects in the reuse of the
  consistency model (functional successor reused through a merged-away
  node, stale current-node pointer, representative-cache replay missing the
  merged individuals' nominals) and the forward role-assertion transfer
  with a target merged two or more hops away. 2,000 merge seeds: 22 wrong
  to 0 on both routes; Konclude 0.7.0 misses the same answers
  (`fix/v155-bridge-nominal-merge`, `fix/v155-bridge-merge-edges`).
- Global refutation stop: with `⊤ ⊑ ⊥` added, the incremental CB oracle and
  the `km engine` worker lost rows after the stop, and the automatic route
  missed the inconsistency of three ALCHIQ seeds because `Engine::inconsistent`
  did not read the stop flag (`fix/v155-alchiq-regression`,
  `fix/v155-incremental-ht-regression`).
- Data values: a value-singleton elision admitted a missing singleton
  before every value had a key; a finite range of more than eight values got
  no cover when the count bound was below two (`range_exhaust.ofn`: HermiT
  inconsistent, KM consistent); the data-ABox omission accepted two values
  whose owners merge by inverse functionality; the bridge's satisfiable
  expander cache was reused beside consumed value singletons. All fixed
  (`fix/v155-data-values-2`, `fix/v155-forced-nominal-data-misses`;
  `DataAboxOmission.lean`).
- Subset blocking: the finite fold used by the certificate copied only the
  blocker's successor edges where the classical unravelling also copies the
  predecessor edge. No wrong published answer was found (1,466 of 1,500
  ALCI seeds agree with HermiT, 0 wrong); the fold now copies both
  directions and `check_sound` is proved for every choice of folds
  (`fix/v155-subset-blocking-gap`, `fix/v155-subset-unravelling`).
- Worker exits under load: strict overcommit (`vm.overcommit_memory=2`)
  charged nested thread stacks at spawn; the worker raises its soft stack
  limit, re-executes once, runs deep searches on the main stack and retries
  failed spawns (1,757 seeds at 12 jobs: 0 differences, 0 exits).

### Nominal routes

- Inert object sort release in the rule checker (7278 and 3726 from 31 s to
  9.3 s) with `RulesInertSortRelease.lean` and the fifth gate
  `run-rules-certification-gate.sh`; the nominal CB arms get the released
  clause file with the CB reservation set and the universal-definer
  elimination (`UniversalDefinerElimination.lean`, `nominal-cb-input-check`;
  the CB arm fails closed on rejection). ORE 9800 and 10874 answer under the
  complete regime.
- Exchange cut: r-Succ pushes and merge hypotheses that a worked-off ground
  clause already strengthens are skipped (`ExchangeCut.lean`:
  `cut_exchange_complete`, `no_merge_hypothesis_counterexample`).
- Pred premises on composite edges (`PredClause.resolve`,
  `CBPredResolving.lean`) and least-key forward-subsumption postings; the
  certified surface (`KM_CB_LEAN_REQUIRED`) keeps the previous rule.
- Polarity encoding of complement definers: the frontend drops the excluded
  middle `→ Q ∨ A` of a definer `Q ≡ ¬A` whose `Q` occurs only in heads
  otherwise and rewrites each complement constraint `N ∧ Q → ⊥` to
  `N → A` (`PolarityDefiners.lean`, `run_answers`; `KM_NO_POLARITY_DEFINERS=1`
  turns it off). The object-value case of
  `data_value_singleton_next_to_nominal_successors` answers in 0.04 s on
  forced `nominals` (over 60 s before). Not covered: `KM_ABSORB=1`
  negative-only negations and `¬A` fillers of ∃ and cardinalities
  (docs/NOMINALS-CB.md 11.2).
- Object guard for nominal data inputs (`frontend/object_guard.rs`,
  `ObjectGuardRestriction.lean`) so the bridge's one-sorted reading admits
  them. Generated nominal seeds 2000-2399: 366 ok / 34 timeout / 0 wrong
  (v1.5.4: 275 / 125).
- Conflict-directed backjumping on the rule tableau's careful path, with
  certificates the unchanged Lean checker accepts (fr6 150 s to 0.64 s);
  selective join order on every rule-worker call (incremental 7278 revision
  6 s where it did not finish in 600 s).

### Data values

- Native data-value reasoning: no answer depends on the 512-literal cap
  (linear relation form above 1,024 values, object-level projection of
  functional data properties, exact counting over finite ranges); the five
  merge-and-count inputs answer without `DROPPED`; QUDT exact in 108 s with
  759 subsumptions equal to HermiT's 2,340 s answer; 7610 exact
  (inconsistent) in 55 s. `DataValueProjection.lean`,
  `DataValueSingletonElision.lean`, `TwoSortedDL.lean`.
- Data range corners: Boolean ranges, ordered cells per role group, a
  decided fragment (pattern, length, digits, facets, ill-typed literals),
  dateTime bound facets under the XSD 1.1 order with two axes and the
  fourteen-hour rule (`DataRangeDateTime.lean`), `rdf:XMLLiteral` canonical
  forms. Inputs KM cannot represent are published as `DROPPED` with a reason
  or refused; none is answered approximately. ORE 13077 and 13584 answer
  with `DROPPED 0` as in v1.5.3.
- The bridge keeps its satisfiable expander cache when consumed value
  singletons can never reach a label (`konclude_ht/value_singletons.rs`,
  least fixpoint over labels and edges; audit `KM_HT_SINGLETON_INERT_AUDIT=1`;
  argued in docs/DATATYPES.md, not Lean-proved). ORE 9027 back from a
  240 s timeout to the v1.5.3 time.

### Hypertableau

- Incremental checked subset blocking: exact incremental scan; ORE 205 and
  7499 at 0.36 and 0.35 of the v1.5.4 time. `HypertableauSubsetUnravelling.lean`
  and `ht-subset-unravelling-check` check every mode 1/5 SAT terminal's
  unravelling as a finite model.
- Ported Konclude bridge, after the first candidate (`docs/HYBRID-CB-HT.md`
  sections 18 to 25, each defect checked against the Konclude source):
  `SELF` in the concept saturation and the expansion-cache gate (ORE 12128
  published an incomplete taxonomy); the role-successor count, a u20
  mis-port, DDB popped-node attribution and at-most re-arm (m413, forced
  bridge panic); distinct at-least successors and the blocker self link
  (inconsistent reflexive-plus-functional inputs were reported consistent);
  Konclude's NN rule in the at-most rule with cached-nominal criticality
  (f1008, f439) and per-candidate NN decisions with a fixed slot budget and a
  termination argument (seven seeds); the satisfiable-cached absorption gates
  and replay without the AND skip (nn1064, nn1313, nn1348); the B6 count test
  and B4a nominal guard of the optimized blocking (sat578, `F ⊑ Q1`,
  `F ⊑ Q4` on both routes) with nominal-connection propagation for existing
  some-rule witnesses, so the 12 seed-route answers the first sat578 fix had
  lost are back; precomputation replay for nondeterministic consistency
  completions (3917, 11378, 12191, 9151, 9577) and retained base under
  `SELF` (6132, 9899); exact value-helper disjointness admission and
  `SameIndividual` admission on the automatic route. Nominal CB stack:
  `x ≈ y` over Pred (s974, s1966), entailed functional clauses in the HT view
  and root reach offers to the ground context (nn1811).

### Lean

- New modules, all without `sorry`, standard axioms only (propext,
  Classical.choice, Quot.sound): `RulesRouteSemantics`, `RulesRouteRefutation`,
  `RulesRouteModel`, `RulesRouteCertificate` (executable `rules-cert-check`),
  `RulesInertSortRelease`, `HypertableauSubsetUnravelling`,
  `UniversalDefinerElimination`, `ExchangeCut`, `ExchangeEquality`,
  `CBPredResolving` (and the `x ≈ y` case of `CBPredSendEnumeration`,
  `root_label_hyp_sound`), `PolarityDefiners`, `ObjectGuardRestriction`,
  `DataValueProjection`, `DataValueSingletonElision`, `TwoSortedDL`,
  `DataAboxOmission`, `DataRangeDateTime`.
- Checkers-on suite (`docs/CHECKERS-ON.md`): `KM_LEAN_CHECKERS=<dir>` runs
  every applicable checker on the classification route, logs each verdict
  and exits 6 with no answer on any rejection; 105 checkers inventoried;
  1,781 inputs run with checkers on (0 answer changes, 0 wrong against
  HermiT); certificate defects found by the suite fixed
  (`fix/v155-certificate-defects`, 26 commits). `lean/run-checker-tests.sh`
  runs the 22 CI-skipped checker tests.
- Five production gates (`elc`, `routing`, `ht`, `cb`, `rules`) run from
  the exact tag (receipts in `build-completion.json`).

### Performance

- Held-out half (585 inputs, same day 2026-11-09, v1.5.3 protocol, PGO binary `5ac7eafe…`): 577 verified against 558 for the same-day v1.5.3 run and 560 for its 2026-10-25 run, no loss, 17 gained; mean ratio 0.903 and median 0.827 against v1.5.3 on the 558 common inputs (bound 1.10). Against the same-day Konclude run: 577 against 575 solved (more verified, the clause the first candidate missed at 562), KM slower in mean (3.94 s against 2.12 s) and median (0.218 s against 0.202 s) on 574 common inputs. Two inputs that hit the cap on their first node were rerun once under the protocol (`docs/V1.5.5-ACCEPTANCE.md`, S1).
- Full regression pool: 1,687 of 1,708 admitted inputs verified (v1.5.3: 1,662; first candidate 1,671), no loss, 25 gained, no wrong answer, 18 timeouts.
- ORE 205 and 7499 at about a third of the v1.5.4 time; 7278 and 3726 from 31 s to 9.3 s; 9027 back from a 240 s timeout to 40 s; 13077 and 13584 answer with `DROPPED 0` again.

### Known limits

- Cheaper exact R2 for ground equalities: 36 random seeds and fr248 time out
  at 60 s on forced `nominals` (exact, no answer); the automatic route
  answers 3,795 of 4,000 random seeds within 10 s.
- B2 layer 2 of the CB closure component checkers (`set=all`) is not
  mechanised; the default route runs no checker.
- The bridge's clause translation (`KM_NO_SOURCE_TBOX=1`, diagnostic only)
  misses `≤2` when a predecessor must be counted.
- The value-singleton inertness gate and the frontend passes outside the
  Lean clause language are argued, not proved (`docs/DATATYPES.md`,
  `docs/NOMINALS-CB.md`).

## [1.5.4] - 2026-10-30

### General routing policy

- Replace the v1.5.3 route selector, whose numeric bands each admitted one or
  two known ORE ontologies, with a general policy (`KM_ROUTING_POLICY=general`,
  the default; `v153` keeps the old selector). The general policy uses
  semantic, certificate, and construct evidence only and falls back to a
  portfolio when it cannot decide (`engine/src/routing.rs`, `general_rules`).
  An audit test rejects numeric thresholds in the general rules, metamorphic
  tests check route stability under renaming and axiom reordering, and a
  design/held-out split (`results/benchmarks/2026-10-26-v154-routing/`) keeps
  the measurement honest. See `docs/V1.5.4-ACCEPTANCE.md` and
  `docs/V1.5.4-ROUTING-INVENTORY.md`.
- Nine paired design-half runs against the v1.5.3 policy on the same binary
  are logged in `results/benchmarks/2026-10-26-v154-routing/RUNS.md`; run 9
  from the release tree verifies 1,099 inputs against 1,094, loses no
  input, gives no wrong answer, and runs within 9% of the v1.5.3 policy in
  mean and median time (1.081, 1.088).
- Held-out half (585 inputs, run once from the tag's PGO binary): 0 lost, 2
  gained, no wrong answer attributable to KM (`ore_ont_3794` is a Konclude
  incompleteness, adjudicated with HermiT). G8 against the v1.5.3 PGO binary
  rerun the same evening under the v1.5.3 protocol: median ratio 1.077
  (bound 1.10), mean ratio 1.172. The mean is outside the bound and the
  release is accepted under the amendment of 2026-10-30
  (`docs/V1.5.4-ACCEPTANCE.md`): the excess is the cost of two soundness
  fixes (checked subset blocking on `ore_ont_205`; carried data-property
  assertions in the rules-consistency worker on `ore_ont_7278` and
  `ore_ont_3726`) and of the certified nominal route replacing the Konclude
  bridge on six inputs. Tables in `BENCHMARKS.md` and
  `build-completion.json` among the release assets; the authorized
  exception is recorded there.

### Wrong answers fixed

- Role chains: the frontend's chain encoding missed consumers of a super-role
  of a chained or transitive role, so every clause route missed 20
  subsumptions on ORE 14101 (v1.5.3 answered it correctly only because its
  routing sent the input to the Konclude bridge). The frontend now encodes
  regular role inclusions with the Horrocks, Kutz and Sattler automaton
  (`preprocess.rs`, `regular_role_automaton_clauses`); five completeness
  tests run six routes.
- Entity spellings: a full IRI and its prefixed name, or two prefixes bound
  to the same namespace, named different entities. The frontend now respells
  an IRI in full whenever it has more than one spelling
  (`builtin_aliases.rs`).
- `owl:topObjectProperty` was clausified as an ordinary role, which was
  incomplete (`A ⊑ F`, `F ⊑ ∀U.B` did not give `A ⊑ B`) and ran small inputs
  to the worker limit. `universal_role.rs` rewrites `∃U.C` and `∀U.C` through
  a hub individual and a fresh role, exactly.
- Data ranges: every data range was an opaque label, so an empty range
  (`DataComplementOf(rdfs:Literal)`, `DataIntersectionOf(xsd:integer
  xsd:string)`, crossed facets) in `∃`, `≥n`, or `∃ ⊓ ∀` was satisfiable, a
  universal range in `∀` was not `⊤`, and `owl:bottomDataProperty` and
  `owl:bottomObjectProperty` related things. `datatypes/extent.rs` decides
  provably empty and universal ranges; `syntax.rs` folds the trivial
  restrictions; the bottom properties get `∃bottom.⊤ ⊑ ⊥`; complement ranges
  are related to their operands; and the ABox precheck clashes on assertions
  under an empty range. `DataSomeValuesFrom(p rdfs:Literal)` is read as
  `DataMinCardinality(1 p)`. HermiT 1.4.3 was the reference except for one
  HermiT wrong answer (`DataIntersectionOf(xsd:integer xsd:string)` with
  min-1), where the tests follow the OWL 2 datatype map.
- Incremental source: an incremental replacement missed an unsatisfiable
  class that a fresh classification found (`incr_session.rs`,
  `replace_rows_from` looked up unsatisfiable names in the fresh IRI table).
- Fresh nominals are bounded by the composite term field, which removes a
  `calc.rs` panic on inputs whose nominal budget did not fit.

### Wrong answers fixed (2026-10-28 and 2026-10-29)

Every item below was found by differential testing against HermiT 1.4.3 on
generated ALCHIQ, nominal and data-property inputs or on Protégé bug
reports, fixed exactly (no approximation), and covered by fixtures that run
on the affected routes.

- Object and data sorts in nominal mode (`frontend/sorts.rs`): data values
  are a separate sort, closed under the clause set, with fixed sorts never
  widened and individuals pinned through proxies (Protégé bug 1). The sort
  encoding now also runs when a data property or data range is present
  without any literal: `⊤ ⊑ {a}` with `⊤ ⊑ ≥2 u` on a data property was
  answered "inconsistent" because the unqualified `rdfs:Literal` filler
  shared the `owl:Thing` definer and both `u`-successors were merged with
  `a`. The native bridge defers on such inputs (its datatype gate now sees
  data properties), forced routes that read data successors as objects
  beside a TBox nominal refuse both verdicts, and the DL-safe rule checker no
  longer publishes an inconsistency found on a one-sorted clause stream
  (`docs/NOMINALS-CB.md` section 6).
- Konclude bridge: negated `≤n` polarity, the `≥0` trigger and insufficiency
  propagation (three unsound or incomplete defects, 70 wrong answers on 700
  generated seeds before); resolved definer markers on the clause path (302
  wrong of 700 before, 0 after); `≤0 R.C` built as `∀R.¬C` as Konclude does,
  because the ported saturation counted only linked successors and missed a
  predecessor reached over the inverse role (seed 1241, unsatisfiable `D`
  published satisfiable on the automatic route).
- CB engine: clauses of the shared facts-and-TBox closure never entered a
  context's r-Succ pool, so a successor never saw its parent's labels for a
  backward role (`⊤ ⊑ D`, `B ⊑ ∃t.C`, `Q3 ≡ ∃t.∃t⁻.D` missed `B ⊑ Q3` on
  every CB route); a retained incremental insertion that first enables
  r-Succ now rebuilds. 0 wrong of 1,000 seeds on the pure CB route after.
- CB to HT conversion: the complementary-definer fold dropped a body atom's
  contrapositive, so `ht_general` missed `No ⊑ AtMostOne` on complemented
  data cardinalities (`docs/HYBRID-CB-HT.md` section 7).
- Native hypertableau: subset blocking (the `ht_general` default and the
  card arm) admitted a pair whose gained literals a backward clause reads,
  which published `CONSISTENT` for an inconsistent ontology through
  `certified_card_proxy_abox` on the automatic route. A pair is admitted
  only without relevant gain (`SubsetGain`, `docs/HYBRID-CB-HT.md` section 9);
  38 wrong of 700 seeds on forced `ht_general` before, 0 after.
- Sequoia ordering under nominals: the plain ordering is incomplete with the
  nominal ground context (seed 297), and the unordered regime is incomplete
  too (`p1_cross_individual`, five axioms). Nominal mode now uses the context
  regime: Sequoia order on non-ground literals, ground atoms ordered only
  along inclusion of their individuals, unit ground equalities crossing the
  announcement guard; the two ground rules apply whether or not the Sequoia
  order is selected. `lean/ContextCalculus/CompletenessExchange.lean` proves
  the ground-level exchange between differently ordered contexts without
  `sorry`; the mapping from KM's guard to the theorem is argued in
  `docs/PER-CONTEXT-ORDERING.md`. 10874 and 15655 are answered again.
- Clausifier: one definer for `≤n r.F`'s complement and `≥(n+1) r.F`, and
  for `∃r.F` and `≥1 r.F`, on every mechanism; the five-class data-range
  inputs drop from up to 49 s to under 1 s on the nominal routes.
- Source-incremental sessions (legacy mode): a revision with uncarried data
  assertions was answered by the retained backend; it is classified exactly.
- HasKey axioms are reasoned over as DL-safe rules with values compared by
  value; the rule route counts uncarried rules.
- Forced routes fail closed: a forced route that would drop or approximate
  exits 3 with the reason; `KM_ALLOW_APPROXIMATE=1` publishes with an
  `APPROXIMATE` line and the Protégé adapter declines such answers
  (`docs/ROUTING.md`, "Forced routes").
- Panics: the vendored horned-owl 1.4.0 OFN writer sliced inside a
  multi-byte character (QUDT, issue #4); the proxy-ABox certificate indexed
  an individual's empty assertion list; fresh nominals outside the composite
  term field.

### Realization

- `km classify --realize` (or `--realize=direct`) appends `TYPE a C` and
  `SAME a b` rows, exact under the OWL 2 direct semantics; default output is
  unchanged. It adds one fresh class per named individual and classifies
  once (`orchestrate/realize.rs`). On the W3C wine and food ontologies (206
  individuals) it matches HermiT row for row in about 19 s against 7 s for the
  plain taxonomy. See `docs/REALIZATION.md`.

### Lean boundary

- The documentation now states the proved boundary: a checker's acceptance
  of an evidence document proves the answer exact for the normalised clauses
  in that document. The frontend is unmodelled, procedure completeness is a
  theorem premise, and no checker runs on the default route. See
  `docs/history/LEAN-BOUNDARY-AUDIT-2026-10-27.md` and
  `docs/CERTIFICATION-ROADMAP.md` (v1.5.5 checkers-on suite, v1.5.6 frontend
  proof, v1.6.0 completeness proofs). A checkers-on test suite over 101
  inputs and five routes is recorded in
  `results/benchmarks/2026-10-27-checkers-on/` on branch
  `test/v154-checkers-on`.

## [1.5.3]

### Matched 1,920-ontology classification and 80-ontology incremental results

On the full 1,920-ontology total static classification benchmark
(`full-candidate-inputs.json`, SHA-256
`0309377d05dfd0cd81eb46050416272fbd52b16e77f21d9a37d732b352817fb4`, `1,708`
admitted `checks_passed` ontologies and `212` `invalid_input` expected refusals),
evaluated on matched IBEX `cpu_intel_gold_6248` hardware (Intel Xeon Gold 6248 @
2.50 GHz) with scoped process-tree monitoring (`ScopedSnapshot` + kernel `pidfd`
exit readiness) and profile-guided optimization (`-Cprofile-use`, profile SHA-256
`63c8227e30b6008625bacce2e2ff2e6986a1c124e7bba702f993e4b9019f745b`), KM 1.5.3
solves `1,662 / 1,708` admitted ontologies verified against the four independent
reference reasoners (`konclude`, `hermit`, `openllet`, `jfact`), refuses
`212 / 212` invalid inputs (`0` unresolved), and produces `0` taxonomy
differences across all `1,663` common completed classifications compared against
released KM 1.5.0 while newly solving `ore_ont_8509` in `4.02 s` and recovering
`ore_ont_2874`.

Across all `1,662` verified completions, KM 1.5.3 achieves `2.6581 s` mean and
`0.1377 s` median classification time (`218.23 MiB` mean peak RSS, `56.27 MiB`
median peak RSS), beating `konclude` (`2.9232 s` mean / `0.2690 s` median across
`1,655` solved; `2.1246 s / 0.1336 s` vs `2.9334 s / 0.2671 s` on the `1,642`
common verified ontologies), KM 1.5.0 (`3.2557 s / 0.2305 s` across `1,661`
solved; `2.6574 s / 0.1374 s` vs `3.2557 s / 0.2305 s` on the `1,661` common),
KM 1.5.2 (`5.6605 s / 0.3209 s` across `1,660` solved; `2.5969 s / 0.1373 s` vs
`5.6605 s / 0.3209 s` on the `1,660` common), `rustdl v0.4.41` (`8.5060 s /
0.6576 s` across `1,428` solved; `1.0699 s / 0.1050 s` vs `8.3728 s / 0.6257 s`
on `1,419` common), `rustdl v0.4.28` (`5.1386 s / 0.3312 s` across `1,212`
solved; `1.0381 s / 0.0979 s` vs `5.0630 s / 0.3183 s` on `1,205` common), and
`elk v0.6.0` (`11.9712 s / 4.7772 s` across `1,411` solved; `1.7085 s / 0.1061 s`
vs `11.7327 s / 4.7464 s` on `1,399` common).

Across the frozen 80-ontology incremental benchmark panel (`r0` initialization
plus `r1..r8` updates, four arms, five counterbalanced repetitions), every
evaluated incremental update cell (`632 / 632` CLI and `632 / 632` OWLAPI;
`624 / 624` four-arm CLI and `608 / 608` four-arm OWLAPI) has a median paired
`candidate_retained / candidate_fresh` ratio strictly below `1.0`, and every
completed whole session (`79 / 79` candidate-complete on both CLI and OWLAPI;
`78 / 78` four-arm CLI and `76 / 76` four-arm OWLAPI) has a lower
`candidate_retained` session median than `candidate_fresh` and every available
fresh baseline, with `0` semantic differences across `3,555` candidate-pair
revision checks on CLI and `3,555` on OWLAPI. See the attached `BENCHMARKS.md`,
`build-completion.json`, and [release protocol](docs/RELEASE-1.5.3.md).

### Classification, routing, and harness improvements

- Diagnose and resolve the v1.5.2 static-classification slowdown caused by (1)
  unscoped `/proc` process-tree polling (`tree_watchdog.snapshot_all()`) sharing
  the single pinned CPU core at 50 Hz and adding up to `20 ms` post-exit sleep
  latency, replaced by scoped `/proc/<pid>/task/<tid>/children` + `cgroup.procs`
  sampling (`ScopedSnapshot`) and kernel `pidfd` exit readiness, (2) Broadwell
  workstation multi-worker contention versus IBEX `cpu_intel_gold_6248` Cascade
  Lake hardware, and (3) non-PGO compilation versus PGO (`-Cprofile-use`).
- Replace eager per-node resolution vector clones with copy-on-write storage in
  hypertableau (`engine/src/tableau.rs`) and pack clause head bitsets into a
  single machine word when the signature fits (`engine/src/clause.rs`).
- Extend classifier-owned atomic ABox projection across the screened nominal-free
  object fragment and anonymous individuals (`engine/src/abox_project.rs`), retry
  compact EL-ABox fallback in-memory without reloading the ontology from disk
  (`engine/src/orchestrate/runner.rs`), refine HT bridge-first and
  certified-nominal routing guards (`engine/src/routing.rs`), and add fast
  integral decimal lexical screening (`engine/src/frontend/conformance.rs`).

### Comparison identities and validation

Both the native implementation and the Java OWLAPI adapter are built from commit
`ecc4b1c57bc799bd8b2cf501fb5c2921607d9051`. The final release commit adds release
documentation only, with an empty tree diff against `engine/`, `lean/`, and
`protege/`.

| Method | Version and full source commit | Artifact SHA-256 | Execution / scope |
|---|---|---|---|
| Candidate retained | KM 1.5.3, `ecc4b1c57bc799bd8b2cf501fb5c2921607d9051` | `2470b0415f1a78533024e15b5c317f9e743a98916b597739db93b9452a8dd8d4` (native), `fa6d4c6aa97da3811bc411ab51d597d25c1a8d31e333383599ef13be916b10be` (JAR) | Persistent source/OWLAPI session |
| Candidate fresh | KM 1.5.3, `ecc4b1c57bc799bd8b2cf501fb5c2921607d9051` | `2470b0415f1a78533024e15b5c317f9e743a98916b597739db93b9452a8dd8d4` (native), `fa6d4c6aa97da3811bc411ab51d597d25c1a8d31e333383599ef13be916b10be` (JAR) | 1,920-input static classifier and fresh per-revision classifier |
| Released retained | KM 1.5.0, `d95f0b840a433b5b43c4eff48092e8b600bca8de` | `1dbc0dd92170abcd70e948fa2dc2d9d13d5c72076bcff9ad7a664921188e5900` | Released persistent session |
| Released fresh | KM 1.5.0, `d95f0b840a433b5b43c4eff48092e8b600bca8de` | `1dbc0dd92170abcd70e948fa2dc2d9d13d5c72076bcff9ad7a664921188e5900` | Released 1,920-input static and fresh per-revision classifier |
| Prior release | KM 1.5.2, `860d2a41861554c4ec2966d961781b87c6c732ee` (impl `1f4fb91e61ae072aa64ad6d8ca58732a77e90a59`) | `5bdced8e7926686927799b61549cdc19e122487d36d32f58d48a25d064c0662b` (native), `25f9f66f7f7164225f65cfc04ab8c335b3f25f394a9153a45dec942370cc0053` (JAR) | Prior non-PGO release reference |
| Prior incremental release | KM 1.5.1, `2823c0ebd98ec9d6f4afd2cdb19bb0ba5bffab2a` | `5ee715d66e391e561e188c735a8fa6a0aaabc4383e7d8bd243b52495b2cac3a8` (native), `8ffdfbc4d3e947afe1b03d86a17bb9d57ff5f73b12acfc01b1f2d00f5e2cabb9` (JAR) | Prior incremental release reference |
| Konclude | `v0.7.0-1138`, `0002e80635403960a7df5d93bd0e8f994d4952d0` (banner `500e11d9`) | `e8dd5373d4606a1c9dbab0896b5939124ef7997781f15aea0d6f5fc6fd4cf0f4` | 1,920-input correctness and comparative reference |
| RustDL (updated latest) | `v0.4.41`, `7bf5af7e1b1381bf879540f433d6b5f0f4c70f89` (tag `6f50561fdf5ed6b442cd9e3da38a05c78c076645`) | `52f3e03be74a82a51854e76e26cc4aa95681f87f340f1ba11fa81fecffc243a1` | 1,920-input comparative benchmark (updated latest) |
| RustDL (v1.5.0 baseline) | `v0.4.28`, `b120b1783dc83838df186591b18ac68891a2e87d` | `20b31b3f53474e95e533e0eae84d7d85da48be6987599f4ba6ee947e65ab6bea` | 1,920-input comparative benchmark (historical baseline) |
| ELK | `v0.6.0`, `b8ac5ce83db0704a7359d96aa382891e2f547863` | `7ffc442f2966667a488479a748502276136445c8e44ffd9e8498873a401cb3d4` | 1,920-input and ORE comparative reference |
| HermiT | `1.4.5.519` (Maven `net.sourceforge.owlapi:org.semanticweb.hermit:1.4.5.519`) | `59a7dc34d874c0dd9fb752594eb8d55b611e70d3cf7e839d581d7c366a5dd99c` | 1,920-input correctness and ORE comparative reference |
| Openllet | `2.6.5` (Maven `com.github.galigator.openllet:openllet-owlapi:2.6.5`) | `43671b4a4ea06a24834183b5c55cdb3830fe1c96d33ffe56b32a5167d6f0319f` | 1,920-input correctness reference |
| JFact | `5.0.3` (Maven `net.sourceforge.owlapi:jfact:5.0.3`) | `06f85fd8e6cc647f7436b8a13da13a4d0b03b2df1d1184394ebe885f29c65867` | 1,920-input correctness reference |
| Whelk | `v1.2.1`, `cd559645c89337190331e66673dc6d31eed5a291` (tag `d0f430f6468b6449cbaa6cf3e5d63f4042aae998`) | `e5ce43b18ee9e8ada9ce9cc2a7cea35f6658d56089b3d4caa4bb9bfec2fce55b` | Comparative benchmark reference |
| MORe | `0.2.0-SNAPSHOT`, `9d29fb15352b781a3dba015696b1b269320603b2` | `1097e637fd25f2f64b9fd63c1f0f2ab24c2c2c3a198b7b5c521ea43915840302` | Comparative benchmark reference |
| Sequoia | `0.6.1-alpha`, `c5248ec7be30` | `a84dfc7b30cb46dfd9333ef89ac6c2b1cd3bb27025777cc02f8c84b6df7a7649` (launcher), `283a6b1b0f1113a4c40403f81eab28bc972926cd984f9e484a949ffbfbd6f39f` (runtime manifest) | Comparative benchmark reference |

All four production Lean certification gates (`elc`, `routing`, `ht`, `cb`) pass
from the exact tagged commit with zero `sorryAx`, alongside the 45-command serial
Rust CI suite (`3,120` passed, `0` failed) and all 76 Java tests.

### Release artifacts and reproducibility

[Release documentation](docs/RELEASE-1.5.3.md) describes the root-cause analysis,
benchmark protocol, and competing method identities. The release's
[`BENCHMARKS.md`](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.3/BENCHMARKS.md)
contains per-case and per-update timing, coverage, and strategy tables.
[`build-completion.json`](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.3/build-completion.json)
binds those results, exact-tag certification, source, native executable, and JAR
hashes. Assets include `km-v1.5.3-linux-x86_64`, `kobayashi-marust-protege-1.5.3.jar`,
`km-v1.5.3-certified-source.tar.gz`, `BENCHMARKS.md`, `build-completion.json`, and
`SHA256SUMS`.

## [1.5.2]

### Benchmark result and removal of performance exception

Across the frozen 80-ontology incremental benchmark panel (`r0` initialization plus
`r1..r8` updates, four arms, five counterbalanced repetitions), every evaluated
incremental update cell (`632 / 632` CLI and `632 / 632` OWLAPI; `624 / 624`
four-arm CLI and `608 / 608` four-arm OWLAPI) has a median paired
`candidate_retained / candidate_fresh` ratio strictly below `1.0`, and every
completed whole session (`79 / 79` candidate-complete on both CLI and OWLAPI;
`78 / 78` four-arm CLI and `76 / 76` four-arm OWLAPI) has a lower
`candidate_retained` session median than `candidate_fresh` and every available
fresh baseline.

The v1.5.1 whole-session performance exception on `ore_ont_2713` has been resolved
and [`docs/release-1.5.1-performance-exception.json`](docs/release-1.5.1-performance-exception.json)
has been removed. On `ore_ont_16744`, KM 1.5.2 (`candidate_retained` and
`candidate_fresh`) completes all nine revisions across all five repetitions on both
CLI and OWLAPI (where v1.5.0 and v1.5.1 timed out on updates 7 and 8). On
`ore_ont_10689` and `ore_ont_15703`, KM 1.5.2 completes all five repetitions of
both `candidate_retained` and `candidate_fresh` on CLI and OWLAPI (whereas v1.5.0
had OWLAPI baseline non-completions). Only `ore_ont_1194` times out at 240 seconds
across all four arms and remains in the 80-case / 640-cell denominators. Zero
available answers differ across arms (`0` semantic differences across `3,555`
candidate-pair revision checks on CLI and `3,555` on OWLAPI), and zero completed
update cells (`r1..r8`) fall back to `full_classify`.

On the full 1,920-ontology total static classification benchmark
(`full-candidate-inputs.json`, SHA-256
`0309377d05dfd0cd81eb46050416272fbd52b16e77f21d9a37d732b352817fb4`, `1,708`
admitted `checks_passed` ontologies and `212` `invalid_input` expected refusals),
KM 1.5.2 solves `1,660 / 1,708` admitted ontologies verified against the four
independent reference reasoners (`konclude`, `hermit`, `openllet`, `jfact`),
refuses `212 / 212` invalid inputs (`0` unresolved), and produces `0` taxonomy
differences across all `1,660` completed classifications compared against released
KM 1.5.0. Updated `RustDL v0.4.41` (`7bf5af7e1b1381bf879540f433d6b5f0f4c70f89`,
SHA-256 `52f3e03be74a82a51854e76e26cc4aa95681f87f340f1ba11fa81fecffc243a1`) was
also built and evaluated on the 1,920-ontology benchmark, solving `1,428 / 1,708`
admitted ontologies (up from `1,212` in `RustDL v0.4.28`); on the `1,419` common
verified ontologies, KM 1.5.2 has mean / median wall time `2.3638 s / 0.2462 s`
versus `8.3728 s / 0.6257 s` for `RustDL v0.4.41`. See the attached
`BENCHMARKS.md`, `build-completion.json`, and
[release protocol](docs/RELEASE-1.5.2.md).

### Incremental and classification improvements

- Add a direct `flat_nf1` classification and incremental locality fast path
  (`engine/src/orchestrate/flat_nf1.rs`, `engine/src/routing.rs`,
  `engine/src/source_locality.rs`, `engine/src/named_subclass_validation.rs`) for
  assertion-free ontologies whose TBox consists of unary named-class
  `SubClassOf(A, B)` axioms, declarations, and annotations. This path computes the
  exact transitive closure over dense integer class IDs while preserving full ELC
  publication certification and incremental module reuse, recovering `ore_ont_16744`
  updates 7 and 8 from 240-second timeouts down to ~0.4–13 seconds.
- Upgrade assertion-free initial TBox locality indexes to `exact_full` cross-revision
  compiler donors (`engine/src/incr_session.rs`) and extend localized incremental
  support reuse (`engine/src/incr_support/rules.rs`,
  `engine/src/incr_support/object.rs`), eliminating all remaining `full_classify`
  update fallbacks across `r1..r8`.
- Initialize retained OWLAPI sessions directly through `sendSessionInit` in
  `KMReasoner` (`protege/src/main/java/org/bioontology/kobayashimarust/protege/KMReasoner.java`),
  eliminating the duplicate one-shot `km classify` process spawn during `r0`
  initialization, and stream compact functional syntax without non-semantic comment
  lines or per-token flushes (`Classifier.java`, `RetainedFunctionalSyntax.java`).

### Comparison identities and validation

Both the native implementation and the Java OWLAPI adapter are built from commit
`1f4fb91e61ae072aa64ad6d8ca58732a77e90a59`. The final release commit adds release
documentation only, with an empty tree diff against `engine/`, `lean/`, and
`protege/`.

| Method | Version and full source commit | Artifact SHA-256 | Execution / scope |
|---|---|---|---|
| Candidate retained | KM 1.5.2, `1f4fb91e61ae072aa64ad6d8ca58732a77e90a59` | `5bdced8e7926686927799b61549cdc19e122487d36d32f58d48a25d064c0662b` (native), `25f9f66f7f7164225f65cfc04ab8c335b3f25f394a9153a45dec942370cc0053` (JAR) | Persistent source/OWLAPI session |
| Candidate fresh | KM 1.5.2, `1f4fb91e61ae072aa64ad6d8ca58732a77e90a59` | `5bdced8e7926686927799b61549cdc19e122487d36d32f58d48a25d064c0662b` (native), `25f9f66f7f7164225f65cfc04ab8c335b3f25f394a9153a45dec942370cc0053` (JAR) | 1,920-input static classifier and fresh per-revision classifier |
| Released retained | KM 1.5.0, `d95f0b840a433b5b43c4eff48092e8b600bca8de` | `1dbc0dd92170abcd70e948fa2dc2d9d13d5c72076bcff9ad7a664921188e5900` | Released persistent session |
| Released fresh | KM 1.5.0, `d95f0b840a433b5b43c4eff48092e8b600bca8de` | `1dbc0dd92170abcd70e948fa2dc2d9d13d5c72076bcff9ad7a664921188e5900` | Released 1,920-input static and fresh per-revision classifier |
| Prior incremental release | KM 1.5.1, `2823c0ebd98ec9d6f4afd2cdb19bb0ba5bffab2a` | `5ee715d66e391e561e188c735a8fa6a0aaabc4383e7d8bd243b52495b2cac3a8` (native), `8ffdfbc4d3e947afe1b03d86a17bb9d57ff5f73b12acfc01b1f2d00f5e2cabb9` (JAR) | Prior incremental release reference |
| Konclude | `v0.7.0-1138`, `0002e80635403960a7df5d93bd0e8f994d4952d0` (banner `500e11d9`) | `e8dd5373d4606a1c9dbab0896b5939124ef7997781f15aea0d6f5fc6fd4cf0f4` | 1,920-input correctness and comparative reference |
| RustDL (updated latest) | `v0.4.41`, `7bf5af7e1b1381bf879540f433d6b5f0f4c70f89` (tag `6f50561fdf5ed6b442cd9e3da38a05c78c076645`) | `52f3e03be74a82a51854e76e26cc4aa95681f87f340f1ba11fa81fecffc243a1` | 1,920-input comparative benchmark (updated latest) |
| RustDL (v1.5.0 baseline) | `v0.4.28`, `b120b1783dc83838df186591b18ac68891a2e87d` | `20b31b3f53474e95e533e0eae84d7d85da48be6987599f4ba6ee947e65ab6bea` | 1,920-input comparative benchmark (historical baseline) |
| ELK | `v0.6.0`, `b8ac5ce83db0704a7359d96aa382891e2f547863` | `7ffc442f2966667a488479a748502276136445c8e44ffd9e8498873a401cb3d4` | 1,920-input and ORE comparative reference |
| HermiT | `1.4.5.519` (Maven `net.sourceforge.owlapi:org.semanticweb.hermit:1.4.5.519`) | `59a7dc34d874c0dd9fb752594eb8d55b611e70d3cf7e839d581d7c366a5dd99c` | 1,920-input correctness and ORE comparative reference |
| Openllet | `2.6.5` (Maven `com.github.galigator.openllet:openllet-owlapi:2.6.5`) | `43671b4a4ea06a24834183b5c55cdb3830fe1c96d33ffe56b32a5167d6f0319f` | 1,920-input correctness reference |
| JFact | `5.0.3` (Maven `net.sourceforge.owlapi:jfact:5.0.3`) | `06f85fd8e6cc647f7436b8a13da13a4d0b03b2df1d1184394ebe885f29c65867` | 1,920-input correctness reference |
| Whelk | `v1.2.1`, `cd559645c89337190331e66673dc6d31eed5a291` (tag `d0f430f6468b6449cbaa6cf3e5d63f4042aae998`) | `e5ce43b18ee9e8ada9ce9cc2a7cea35f6658d56089b3d4caa4bb9bfec2fce55b` | Comparative benchmark reference |
| MORe | `0.2.0-SNAPSHOT`, `9d29fb15352b781a3dba015696b1b269320603b2` | `1097e637fd25f2f64b9fd63c1f0f2ab24c2c2c3a198b7b5c521ea43915840302` | Comparative benchmark reference |
| Sequoia | `0.6.1-alpha`, `c5248ec7be30` | `a84dfc7b30cb46dfd9333ef89ac6c2b1cd3bb27025777cc02f8c84b6df7a7649` (launcher), `283a6b1b0f1113a4c40403f81eab28bc972926cd984f9e484a949ffbfbd6f39f` (runtime manifest) | Comparative benchmark reference |

All four production Lean certification gates (`elc`, `routing`, `ht`, `cb`) pass
from the exact tagged commit with zero `sorryAx`, alongside the 45-command serial
Rust CI suite and all 76 Java tests.

### Release artifacts and reproducibility

[Release documentation](docs/RELEASE-1.5.2.md) describes the benchmark protocol and
competing method identities. The release's
[`BENCHMARKS.md`](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.2/BENCHMARKS.md)
contains per-case and per-update timing, coverage, and strategy tables.
[`build-completion.json`](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.2/build-completion.json)
binds those results, exact-tag certification, source, native executable, and JAR
hashes. Assets include `km-v1.5.2-linux-x86_64`, `kobayashi-marust-protege-1.5.2.jar`,
`km-v1.5.2-certified-source.tar.gz`, `BENCHMARKS.md`, `build-completion.json`, and
`SHA256SUMS`.

## [1.5.1]

### Benchmark result and accepted exception

All 1,232 comparable incremental update timing cells pass: 624 CLI and 608
OWLAPI. Available answers agree across arms. Whole-session medians beat both
fresh arms on 78/78 complete CLI cases and 75/76 complete OWLAPI cases.
ORE 2713 is the one accepted exception: retained 4.446917 s versus candidate
fresh 4.339352 s, a 2.48% slowdown including startup and initialization.
The user explicitly authorized this release with that slowdown. Original
measurements remain unchanged; diagnostic reruns do not replace them.
Incomplete cases remain in the 80-case denominators and count as no timing pass.
See the attached `BENCHMARKS.md` and `build-completion.json` for every case,
exact baseline versions/commits and artifact hashes, and the
[exception record](docs/release-1.5.1-performance-exception.json).

### Incremental source and OWLAPI updates

- Retain exact source snapshots, taxonomy rows, locality indexes, and compiled
  locality axioms across additions, deletions, and mixed edits. Reclassify
  affected modules or subjects when the source and consistency checks permit;
  otherwise classify the complete new revision.
- Reuse independently checked named-inclusion proofs and narrow inconsistency
  supports. Preserve full-IRI identities, statement multiplicities, source
  admission, and the current public signature. Refused updates leave the
  committed revision and answer intact.
- Extend eligible nominal and fixed-data reuse under their consistency and
  locality certificates. Treat `SubObjectPropertyOf(R owl:topObjectProperty)`
  as inert in the common-object envelope, matching the frontend's existing
  tautology elimination. Other uses of universal builtins still decline.
- Preserve captured functional-syntax spans in OWLAPI, check effective deltas,
  retain shrinking and restored typed signatures, and stream requests.
- Send optional revision-bound row deltas to retained Java sessions. Validate
  a complete response before mutation, recover a full answer on a mismatched
  delta, and skip hierarchy rebuilding when the published state is unchanged.
- Reap cancelled native workers before stopping their supervisor.
- Reuse the initial detached snapshot signature in the OWLAPI serializer,
  avoiding duplicate sorting on large ontologies. Preserve the exact rendered
  source and ontology-annotation entities across the imports closure.

These changes reuse answers and preparation work. The default source session
reports zero resumed backend states. Receipts distinguish actual reuse from
full classification; a fallback is never counted as incremental reuse.
The earlier per-route adapter remains available through
`KM_SOURCE_SESSION=legacy`. See the
[incremental protocol](docs/INCREMENTAL-REASONING.md).

### Comparison identities and validation

The native implementation is commit
`4dd7995b5def62bb8f9140dd2be62b671816f71b`. The final Java adapter is commit
`11db48ce73029227c7a28b9ad5e2e2a25189cc2a`, which removes redundant signature
construction after ORE 12351 exceeded the original initialization timeout once.
Subsequent release preparation changes documentation and evidence tooling only.
The OWLAPI benchmark monitor now samples the job cgroup and reuses its process
snapshot, avoiding repeated whole-node scans on the worker’s allocated CPU.
The corrected panel retains the original limits and records both earlier panels,
including their timeouts; see the [release protocol](docs/RELEASE-1.5.1.md).

All four benchmark arms have explicit identities:

| Method | Version and full source commit | Execution |
|---|---|---|
| Candidate retained | KM 1.5.1, `4dd7995b5def62bb8f9140dd2be62b671816f71b` | Persistent source/OWLAPI session |
| Candidate fresh | KM 1.5.1, `4dd7995b5def62bb8f9140dd2be62b671816f71b` | Fresh classification of each revision |
| Released retained | KM 1.5.0, `d95f0b840a433b5b43c4eff48092e8b600bca8de` | Released persistent session |
| Released fresh | KM 1.5.0, `d95f0b840a433b5b43c4eff48092e8b600bca8de` | Released fresh classifier |

Candidate native SHA-256:
`5ee715d66e391e561e188c735a8fa6a0aaabc4383e7d8bd243b52495b2cac3a8`.
Released baseline native SHA-256:
`1dbc0dd92170abcd70e948fa2dc2d9d13d5c72076bcff9ad7a664921188e5900`.
The candidate is an ordinary release build with mimalloc and no PGO; the
baseline is the published v1.5.0 profile-use binary. The candidate OWLAPI arms use Java sources from
`11db48ce73029227c7a28b9ad5e2e2a25189cc2a`; both released OWLAPI arms use
`d95f0b840a433b5b43c4eff48092e8b600bca8de`. The original candidate adapter
at `4dd7995b5def62bb8f9140dd2be62b671816f71b` remains separately identified
in the preserved first-panel evidence. External reasoner comparisons from
older releases are not new v1.5.1 measurements.

The frozen panel comprises 80 ontologies, initialization plus eight update
revisions, four arms, and five paired repetitions on both CLI and OWLAPI.
Resources are one Intel Xeon Gold 6248 CPU, a 240-second per-request limit,
and 20,480 MiB memory. CLI acceptance uses end-to-end update time. OWLAPI
acceptance uses apply/flush plus taxonomy publication, with harness file-load
time and end-to-end time reported alongside. Whole-session comparisons include
initialization. Missing answers and timeouts remain in the reported denominator.
A finite panel gives no universal performance guarantee.

The implementation's 1,920-input correctness audit recorded 1,661 completed
answers, all canonically identical to v1.5.0, 212 expected invalid-input
refusals, 34 timeouts, and 13 admitted process errors. v1.5.0 completed 1,663
answers under that audit. The two lost solves, ORE 10949 and 15687, completed
in separate reruns in 74.0 and 94.9 seconds with byte-identical output. Those
reruns do not replace the original coverage counts.

Pre-release implementation checks recorded 3,094 passing Rust tests in the CI
recipe, 75 passing Java tests before the signature fix (76 afterward), six
transactional fixtures, and 502 passing
Lean-gate tests without `sorryAx`. Checker-dependent tests run inside the Lean
gates. The literal parallel Rust run also exposed existing checker-environment
failures and a known thread-parallel flake, documented in the evidence.
Publication additionally requires all four Lean gates from the exact tagged
commit.

### Release artifacts and reproducibility

[Release documentation](docs/RELEASE-1.5.1.md) describes the protocol,
limitations, and exact baseline identities. The release's
[`BENCHMARKS.md`](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.1/BENCHMARKS.md)
contains final per-case timing, coverage, failure, and before/after results.
[`build-completion.json`](https://github.com/bio-ontology-research-group/kobayashi-marust/releases/download/v1.5.1/build-completion.json)
binds those results, exact-tag certification, source, native executable, and
JAR hashes. These generated receipts are bound by the annotated tag's manifest
pointer, avoiding a source/archive checksum cycle.

Assets include the measured Linux x86-64 executable, the Protégé 1.5.1 JAR,
the exact tagged source archive, the two evidence files, and `SHA256SUMS`.
The publication workflow verifies all hashes and uploads all assets to a draft
before making the release public. After downloading the executable, run
`chmod +x km-v1.5.1-linux-x86_64`.

## [1.5.0] - 2026-10-14

### Verified performance and correctness

- The Cargo package and lockfile identify version 1.5.0.
  On combined source manifest `7c99458ed0084910cb145d99192b64d42479f6f5eaf0206f42b2b1177d57705f`,
  IBEX job 53634952 completed all 1,920 inputs in 60/60 successful array tasks
  under the 240-second and 20-GiB limits. It admitted 1,708 inputs and
  preserved all 212 invalid-input refusals; 1,661 admitted answers were
  independently verified, compared with 1,655 for Konclude, 1,212 for RustDL,
  and 1,411 for ELK. The candidate's full-corpus mean is 3.2557 seconds
  (median 0.2305 seconds) over its 1,661 verified solves.
- On independently verified common inputs, the candidate beat each reference
  on both mean and median runtime: Konclude, n=1,641, 2.6468/0.2268 seconds
  versus 2.9347/0.2668; RustDL, n=1,205, 1.4107/0.1691 versus 5.0630/0.3183;
  ELK, n=1,399, 2.0140/0.1743 versus 11.7327/4.7464. All four exact-source
  Lean certification gates passed against the same manifest: 412 tests
  passed, none failed, two were ignored, and no `sorryAx` was found.
- Preserve inherited positive completion labels when reading copy-on-write
  label sets, including local shadows, and reuse immutable analyser visits
  when the corrected root stays unchanged.
- Before scanning two negative-nominal merge candidates' full label maps,
  probe the processed concept tag in both main maps. An opposite-polarity
  hit proves the same clash the existing scan would find; every miss takes
  the existing path. Three regressions cover 363 bounded layouts, dependency
  and pending state, and copy-on-write rollback. All 33 reference fixtures
  passed. A paired diagnostic on ORE 10621 fell from 144.49 to 65.78 seconds
  with identical output and Konclude agreement. This selected-case result
  does not establish the full-corpus performance goal.
- An earlier profile-guided build passed all 56 held-out panel runs with
  unchanged semantic output and reference agreements. For the combined source
  manifest above, fresh PGO training completed on 22 independently verified
  inputs, and the resulting profile was used for the release-mode build. The
  training timings are not benchmark results; the full-corpus measurements
  above come from the profile-use binary.
- Ordinary frontend clause and metadata outputs remained byte-identical on
  1,919 inputs. ORE 15687's ordinary million-cardinality path remained
  memory-capped before producing artifacts, so no ordinary-output identity is
  claimed for that input. Its production symbolic frontend comparison matched
  clauses, metadata, and typed `TInput` byte-for-byte. An independent source
  audit found the current producer and serialization paths unchanged from the
  tested source; this supports equivalence when an ordinary run completes, but
  is not an observed ordinary-output hash for ORE 15687.

### Deferred engine thread budget in the production race

- Start the CB stack of `race_cb_vs_ht` before the supervisor reads, converts,
  and serialises the completion-bridge worker's input. That preparation ran
  first and delayed every CB-stack racer by the whole parent-only phase: on
  the workstation it is about 1.1 seconds on ORE 10032 and about 2 seconds on
  ORE 4604 between the frontend finishing and the first racer starting. The
  stack's engine thread count now arrives through a `ThreadBudget` cell that
  the supervisor resolves once the bridge input is known, so a non-routable
  input keeps the ambient count, a routable one keeps the reservation, and a
  large synchronous bridge still limits its concurrent CB fallback to one
  thread. The stack reads the count only when it spawns its first engine,
  after its plain-frontend probe, so the EL certificate worker and that probe
  no longer wait. A drop guard resolves the cell if the supervisor thread
  fails first. Worker set, worker inputs, the CB-preference winner rule, and
  every answer are unchanged; this is scheduling only.
- Evidence comes from the 23 production-CB residuals of the v1.4 panel, whose
  production answers do not come from the context engine: on ORE 3215, 9663,
  11460, 14817, 9724, 16444, 7127, and 7956 the completion bridge answers and
  the CB fallback is killed, while on ORE 10032 and 4604 the EL certificate
  racer answers within 0.9 and 4.2 seconds of starting. Alternating
  workstation pairs of the pinned parent and candidate on the production route
  gave byte-identical JSON output on every pair and exact retained-gold
  signatures. ORE 10032 wall fell from 5.12/5.15/5.23 to 4.24/4.27/4.16
  seconds; ORE 4604 from 10.58/11.09/11.10 to 8.90/9.21/8.67 seconds. Sampled
  process-tree peaks did not rise (394 versus 394 MiB and 2349 versus
  1718 MiB maxima). Bridge-answered residuals gain nothing from this change;
  their wall is the bridge saturation and completion phases plus the JSON
  hand-offs around the worker, which remain the next lever.

### Packed EL rule index

- Store each concept trigger's NF1, NF2, NF3, NF4, and NF5 rule record in one
  contiguous offset-indexed `u32` pool instead of four independently allocated
  boxed slices. The new layout preserves NF1/NF3 input order, duplicate rules,
  the NF5 flag, and the sorted NF2/NF4 join order. Direct-construction tests
  compare every pooled record, and all 106 focused EL completion tests pass,
  including randomized naive-fixpoint and serial/parallel equivalence checks.
- IBEX job 51342464 ran parent and candidate in alternating order five times on
  all six remaining ELC performance residuals. All 60 runs completed, matched
  retained gold, and recorded checkpoints. Candidate median wall improved on
  five inputs: 16596 by 2.6%, 15976 by 6.9%, 6722 by 2.6%, 7868 by 5.9%, and
  13224 by 4.7%; 12087 was neutral within noise (+0.5%). Median RSS improved or
  remained effectively flat throughout, including 396.80 to 387.72 MiB on
  13224. No input crosses its external time target yet, so the repeated-evidence
  composite remains 529/589 and 60 comparable residuals remain.

### Allocation-light OWL frontend

- Avoid repeated IRI ownership, deep copies of concepts already in negation
  normal form, duplicate role-chain detection, heap allocation for the common
  annotation-free operand list, and eager construction of an ABox hierarchy
  that no consistency check will read. Frontend hash tables use an independent
  process-random seed, retaining collision resistance for untrusted ontology
  symbols. Source-route screens now share a conservative fail-fast pass.
- A pinned 592-input IBEX differential run compared the candidate frontend with
  the preceding accepted binary. It produced exactly 592 result files and 592
  completion markers, and every serialized clause stream and metadata file was
  byte-identical, including the three giant inputs 8737, 15059, and 16744.
- A 40-run panel then completed all eight EL performance residuals five times
  each through `elc`, with exact retained-gold signatures. ORE 7340 had medians
  of 2.4082 seconds and 275.68 MiB, below targets of 2.5354 seconds and
  759.47 MiB. ORE 12387 had medians of 2.8338 seconds and 368.60 MiB, below
  targets of 3.2375 seconds and 729.74 MiB. This raises the repeated-evidence
  composite from 527/589 to 529/589 strict joint wins, leaving 60 comparable
  residuals.
- The first identity-array submission exposed that this IBEX partition did not
  define `SLURM_TMPDIR`; every task failed before producing a result. The
  corrected harness uses a unique persistent-scratch fallback, and acceptance
  counts result files, checkpoints, completion markers, mismatches, and errors
  separately so an empty or partial run cannot pass.
- The pinned integrated build retained all four affected wins in repeated
  panels. Its full automatic sweep produced 592 results, 592 checkpoints, and
  592 completion markers, with all statuses `ok` and no status or signature
  difference from the preceding accepted sweep. The conservative source route
  also moved giant inputs 8737, 15059, and 16744 onto exact `flat_nf1`, where
  they completed in 10.2619, 3.9179, and 12.0602 seconds at 59.61, 69.80, and
  67.39 MiB respectively.
- The final exact-source replay disables the irrelevant rules precheck inside
  `cb_portfolio16`, whose source fence already requires zero rule axioms. Its
  20-run panel matched gold throughout; ORE 11316 selected the route five times
  with medians of 0.1696 seconds and 36.31 MiB. Full job 51341068 produced 592
  results, checkpoints, and completion markers, all `ok`, with no status or
  signature difference from integrated sweep 51340008. The pinned binary is
  `151bf5dece8b61829dcff7a63f7d0ed9b07c8a9aa030b161a04dc55c9385db4c`.

### Small Horn-ABox CB scheduling

- Add the named `cb_portfolio16` route: the exact absorbed/plain CB portfolio
  with speculative EL and hypertableau conductors disabled. The automatic
  router selects it only inside the existing certified-ABox production probe
  for a narrow, source-checked small Horn-ABox envelope. This changes worker
  scheduling, not clauses, calculus rules, or the accepted answer.
- On ORE 11316, five exact IBEX runs selected `cb_portfolio16`, matched the
  retained canonical signature, and had medians of 0.1893 seconds and 39.67 MiB.
  Both are below the fastest correct external targets, 0.2201 seconds and
  42.43 MiB. The route therefore raises the repeated-evidence composite from
  525/589 to 526/589 strict joint wins.
- Full automatic-route job 51335892 produced exactly 592 results, 592
  checkpoints, and 592 completion markers from one pinned binary. All 592
  status values are `ok`; 588 match retained Konclude signatures directly,
  the two independently adjudicated consistency cases retain their accepted
  results, and the two no-gold cases retain their established signatures.
  Every output signature is identical to the preceding accepted 592-input
  sweep.

### Copy-free clean EL certificate

- Run the complete residual-clause check over the unchanged EL canonical model
  before copying that model for repair. A clean check is exactly the existing
  first repair pass's `Pristine` outcome. If the check finds a violation, its
  enumeration index is handed to the first fork and refreshed against an empty
  journal, which tests confirm is identical to rebuilding the index there.
- This is an allocation and scheduling optimization. It changes no completion
  rule, residual clause, repair choice, model criterion, or fail-closed
  fallback.
- A 55-run affected-route panel completed all eleven tested ontologies five
  times each with exact retained-gold signatures. ORE 14312 had medians of
  1.3680 seconds and 201.58 MiB, below its 1.4472-second and 279.24-MiB external
  targets. A pinned combined build retained both the ORE 11316 and 14312 wins,
  and its full 592-input automatic-route sweep produced 592 exact completions
  with no status or signature difference from the preceding accepted sweep.
  This raises the repeated-evidence composite to 527/589 strict joint wins,
  leaving 62 comparable residuals.

### Minimum-head forward-subsumption index

- Index every active nonempty-head clause once by its least sorted head
  literal. A clause whose head subsumes an incoming head must have that least
  literal in the incoming head, so forward subsumption visits every possible
  candidate exactly once while avoiding repeated traversal of all-literal
  postings. The existing all-literal index remains unchanged for backward
  subsumption.
- Release-mode randomized linear-scan equivalence and base-plus-delta tests
  pass. This is a candidate-enumeration optimization and does not change the
  calculus or its fixpoint.
- On the normalized current Uberon main component, a same-node sequential
  comparison at exactly two million messages reduced wall time from 88.50 to
  54.62 seconds and forward-subsumption time from 49.74 to 20.25 seconds.
  Peak RSS increased from 817,564 to 877,428 KiB.
- The exact integrated automatic-route sweep completed all 592 ORE inputs with
  592 checkpoints and no new semantic disagreement. Its one-shot strict joint
  score remains 493/589, so the repeated-evidence composite remains 525/589.
  The unrestricted Uberon runs remain in progress.
- Partition the all-head and minimum-head postings so each active clause ID is
  stored exactly once. At the same two-million-message Uberon stopping point,
  this preserved wall time (53.98 versus 53.74 seconds) while reducing peak
  RSS from 877,788 to 814,544 KiB, slightly below the 817,564-KiB pre-index
  engine. Forward linear-scan, backward removal-set, and base/delta
  equivalence tests pass.

### Move-only normalized-clause handoff

- Convert owned normalized frontend clauses into worker clauses by moving atom
  names and nested terms instead of cloning them. The borrowed conversion
  remains available for callers that retain their normalized clauses, and a
  differential regression covers every term shape. This changes neither the
  normalized clause set nor any calculus rule.
- On IBEX, a 48-run interleaved panel compared the parent and candidate over
  all eight exact-EL performance residuals, with three repetitions per arm.
  Every run completed through `elc` and matched its retained gold signature.
  Candidate median wall time improved by 0.4--3.3% on the seven inputs that use
  the move-only handoff; ORE 6722 takes a different frontend path and remained
  neutral. Median peak RSS remained within 0.4% on every input. This is a
  general aggregate improvement, but it does not add a strict joint win, so
  the evidence-composite score remains 525/589.

### Streaming positive-EL ABox quotient

- Add a fail-closed streaming quotient for large, dense positive EL ABoxes.
  The scanner verifies complete one-axiom-per-line functional syntax, checks
  `SameIndividual`/`DifferentIndividuals` consistency exactly, maps every
  positive class assertion to one representative, and deduplicates class and
  role assertions. The normal frontend must independently recover the existing
  positive-EL-ABox certificate before the quotient answer can be published; a
  refusal or quotient clash runs the unchanged complete path.
- Gate the full source pass with a fixed 1 MiB middle sample and reject
  expressive or data-bearing source constructors in a streaming prepass before
  allocating quotient dictionaries. A false rejection affects only route
  selection. Seven focused tests cover nested class expressions, role
  assertions, deduplication, n-ary identity contradiction, malformed input,
  the density gate, and expressive-source refusal.
- On IBEX, five interleaved repetitions preserved one byte-identical normalized
  taxonomy for ORE 1579. Median wall time fell from 6.24 to 2.20 seconds and
  median peak RSS from 473.88 to 219.77 MiB. This clears the 2.4938-second and
  596.66-MiB strict targets, provisionally raising the joint score from 524 to
  525 of 589 pending the integrated sweep.
- Reject the first broad integrated candidate after its 592-input sweep exposed
  a costly quotient decline on expressive ORE 15846 and a timeout on ORE 9654.
  The source prepass restores both established routes. A same-binary 18-run
  ablation preserved exact output on 1579, 15846, and 9654, and a fresh
  corrected sweep returned 592/592 `ok` results with zero semantic differences
  from the prior accepted sweep. ORE 1579 completed that sweep in 1.8762
  seconds at 220.2 MiB. The evidence-composite strict score is 525/589.

### Compact positive-EL ABox taxonomy output

- Reuse the positive-ABox completion as a dictionary-coded taxonomy instead of
  allocating one superclass string per pair. The compact and string paths run
  the same EL rules and fixpoint; a regression compares their consistency
  verdict and complete named-class taxonomy.
- Keep the positive-ABox frontend in its isolated subprocess. A measured typed
  in-process handoff reduced frontend time but retained parser allocation and a
  less local clause layout, increasing EL indexing time and peak RSS on ORE
  1579. The production change preserves the established lower-memory boundary.
- On IBEX, five paired repetitions preserved byte-identical normalized output.
  Median wall fell from 9.30 to 8.71 seconds on ORE 1579 and from 3.56 to 3.27
  seconds on ORE 6722. Peak RSS stayed effectively flat. Neither reaches its
  fastest-baseline wall target, so the strict score remains 524/589.
- Add a homomorphic merged-node consistency certificate for positive EL
  ABoxes. Every source individual maps to one abstract completion root, class
  assertions are unioned, and each asserted role becomes an abstract self
  edge. If this over-approximation does not derive bottom, the original ABox
  cannot derive bottom. An abstract clash reloads the unchanged clauses and
  runs exact per-individual materialization.
- Recognize both `owl:Nothing` and the compact interner spelling `⊥` at this
  boundary. Focused tests cover a genuine node-local clash and a spurious
  cross-individual abstract clash that must take the exact fallback.
- The merged certificate reduced ORE 1579 median peak RSS from 820.36 to
  472.41 MiB and median wall from 8.58 to 5.68 seconds over five paired runs.
  It therefore clears 1579's memory target but not its 2.4938-second wall
  target. ORE 6722 improved from 3.59 to 3.42 seconds. The strict score remains
  524/589.

## [1.4.5] - 2026-10-05

### Correctness and comparative benchmarks

- Reject asserted data values outside an applicable finite data range, including
  inherited constraints on the top data property. ORE 13219 now reports the
  inconsistency detected by the independent reference reasoners.
- Preserve the dependency of nominal membership through node merges so that
  backtracking retains the proof supporting a pending nominal choice. A reduced
  wine-ontology regression covers this case. Full classifications of ORE 11477,
  1397, 13954, and 14334 still reach the 240-second benchmark limit; the reduced
  regression does not establish successful full-ontology classification.
- Respect the physical orientation of ancestor links when propagating universal
  restrictions in the completion engine. This removes the false subsumptions
  observed on ORE 185.
- Handle floating-point facet ranges over representable float and double values,
  including signed zero, infinities, NaN, and empty intervals. The corrected
  taxonomies for ORE 16708 and 3685 agree with HermiT and Konclude.
- Reset cancellation state between classifications in a retained process so that
  an earlier cancellation does not abort subsequent justification checks.
- Keep unresolved equivalent-class definitions out of saturation-only taxonomy
  answers, and materialize cached disjunctions when reading classification
  models. Check live ancestor edges before reusing cached universal automata.
  These changes recover missing subsumptions in ORE 6333, 7877, and 6134.
  Full taxonomies match JFact, HermiT, and Konclude respectively; reduced
  source-preserving examples and cache-compatibility tests cover the failures.
- Preserve global superclass consequences during retained EL replacements.
  When a changed component reaches a global rule, recompute all class rows:
  implicit top membership connects rows that share no explicit source symbols.
  This restores 798 missing entailments on ORE 5295. All five update revisions
  match fresh classification and Konclude across all three cold and retained
  repetitions; disconnected components still reuse their closure.
- Add comparative classification, incremental-update, and justification panels
  for KM, RustDL, Konclude, HermiT, JFact, Openllet, ELK, Whelk, MORe, and Sequoia.
  Reports retain preparation failures, invalid-input refusals, timeouts, and
  incomplete outputs. Performance comparisons use paired verified outcomes;
  justification verification checks source membership, entailment, and
  subset-minimality independently. Retained sessions are distinguished from
  demonstrated internal reuse.
- Complete and review the 1920-input classification panel: KM produces 1594
  outputs, rejects 212 invalid inputs, reaches 44 worker time limits, and reaches
  70 external timeouts. All 45 reasoner-pair statistics are independently
  recomputed. On the 1195 valid, fully agreeing KM/RustDL cases, the median
  paired RustDL/KM ratios are 0.595 for wall time and 0.838 for peak memory.
  Four inputs completed in the preceding candidate run but time out in this
  run; the report retains these outcomes without substituting earlier timings.
- Complete and review the justification panel: 80 selected sources yield 124
  queries from 42 sources, with 24 preparation failures and 14 sources without
  eligible queries. Across three repetitions, KM has 336 independently verified
  justifications, 18 worker time-limit errors, and 18 external timeouts. On the
  336 verified KM/RustDL pairs, median paired RustDL/KM ratios are 0.746 for
  wall time and 0.630 for peak memory. Failures remain outside paired costs.
- Complete the incremental measurements on 80 selected sources: 79 prepared
  sources provide five revisions and three repetitions; one source reaches the
  preparation time limit. KM's 1185 cold runs produce 1149 outputs, 21 external
  timeouts, and 15 verified worker time-limit errors. Of 237 retained sessions,
  204 finish, 24 time out, six exceed the memory limit, and three report an
  internal worker time limit. For the 948 scheduled updates after initialization,
  receipts report 206 incremental updates and 615 exact rebuilds, with 121
  revisions skipped after session failure and six update timeouts. These are
  measurement outcomes. All 395 revision audits are complete. The KM reference,
  repeatability, and fresh-versus-retained checks have 4321 taxonomy agreements,
  145 inconsistent agreements, 198 unavailable comparisons, and no
  disagreements. Independently recompute all 272 phase-specific method-pair
  reports and verify 7252 retained-reuse entries against measurement records.
  All 1977 KM-baseline disagreement records have an agreeing full-DL reference
  in the same repetition; the raw disagreements remain in the reports.
- Record the independent-reference gap on all five update revisions of ORE
  1194: all three cold KM repetitions agree, but every other reasoner and the
  retained KM sessions produce no usable result under the benchmark protocol.
  These results establish repeatability only; independent correctness and
  fresh-versus-retained equivalence remain unverified for these revisions.
- Retained KM is slower on this workload: on 803 fully agreeing update pairs,
  median paired retained/fresh ratios are 1.255 for wall time and 1.627 for peak
  memory. RustDL/KM-cold ratios are 0.538 and 0.867 on 647 agreeing update pairs;
  RustDL/KM-retained ratios are 0.417 and 0.459 on 592 agreeing update pairs.
  Initialization has separate statistics. RustDL, MORe, and Sequoia participate
  through cold reruns; retained-session methods are available for the other
  seven reasoners. Do not interpret cold reruns as internal incremental reuse.
- Keep 227 incomplete or dropped-axiom RustDL update outputs out of verified
  cost pairs. Three retained Konclude execution records marked `ok` have no
  canonical result and likewise provide no verified pair. Unknown consistency,
  missing outputs, and failed sessions are never promoted to semantic agreement.
- Release validation: 2835 Rust tests passed (8 ignored), 31 Java tests passed,
  plugin installation smoke passed, all four Lean certification gates passed
  without `sorryAx`, and 68 benchmark-harness tests passed. All four panel
  reports and the combined readable report have been reviewed. Evidence is under
  `results/benchmarks/2026-10-04-v1.4.5-comparative/`.

## [1.4.4] - 2026-10-04

### Inverse chains, DL-safe rules, and input validation

- Support inverse object-property expressions in role chains, including
  inverse superproperties, with direction and source-name collision tests.
- Extend DL-safe rule normalization and execution. Preserve the consistency
  precheck when normalization moves rule obligations into ordinary clauses.
- Reject detected OWL 2 DL input violations with an explanation and exit code
  2, without repairing the source or returning a classification. Keep support
  refusals distinct (exit code 3). DL-safe SWRL remains admitted by the input
  contract. For anonymous-individual trees, follow the explicit named-neighbour
  condition in OWL 2 section 11.2, including isolated vertices. The following
  named-star example conflicts with that formal condition and is not treated
  as an exception. Count distinct assertions, including incoming assertions,
  and require one qualifying vertex per component.
- Fix validation memory growth in the functional-syntax grammar and correct
  `DataPropertyAtom` subject typing and empty IRI paths. The final 1,920-input
  inventory has 1,708 inputs passing the implemented checks and 212 refusals,
  with no validation errors or timeouts. Independent source-witness audits
  confirmed all 212 violations, including the 33 new anonymous-tree diagnoses.
- Use direct witness inequalities for minimum cardinalities up to seven,
  where they need fewer clauses than role colours. Keep colours for larger
  minima and for maximum bounds. This resolves the shared-successor regression
  without relaxing its assertions or time limit.
- The final candidate passed 2,822 Rust tests (8 ignored), all four production
  Lean gates with no `sorryAx` in the audited surfaces, 31 Java tests, plugin
  packaging, and the Protégé installation smoke test. Certification and builds
  use the same 863-file source manifest. The final 592-input Konclude
  comparison has 552 matches, two successes without gold, 35 independently
  verified invalid-input refusals, two memory-limit failures, and one timeout.
  No successful taxonomy disagrees with gold. All 554 successful signatures
  match the preceding candidate. The final 1,920-input classification run
  reports 1,622 successes, 212 input rejections, and 86 non-completions under
  the unchanged 240-second / 20-GiB / one-CPU protocol. The final output audit
  verifies all successful output hashes, zero dropped axioms, and all 212
  invalid-input diagnoses. There are no unsupported-input outcomes or
  unexplained engine errors in this run. All eight differences from the
  v1.4.3 baseline match independently checked reference outputs.
- Original errors 15687 and 9890 complete in 109.6 and 7.3 seconds on the final
  candidate, with actual output hashes verified against independent references.
  Three preceding successes (13229, 14817, 5162) now hit the
  240-second limit, compared with preceding times of 227.0, 211.7, and 230.6
  seconds. Retain those outcomes in the final totals.

- Release evidence: `results/benchmarks/2026-10-02-v1.4.4-support/validation/`
  contains the final source manifest, test and certification logs, corpus
  inventories, gold comparison, full output audit, and adjudication.

## [1.3.0] - 2026-08-30

### Incremental reasoning and explanations

- Extend the Lean release boundary to incremental revisions and source-axiom
  explanations. Every revision publication is tied to the exact post-update
  source through accepted ELC, HT, or CB evidence. Explanation entailment and
  each deletion verdict use the same checked taxonomy-cell contract; global
  inconsistency explanations use exact SAT/UNSAT publications. Lean derives
  one-deletion and full subset minimality by semantic monotonicity. The routing
  release gate builds these capstones and rejects `sorryAx`.

- Add retained EL, CB, ordinary HT, quasi-order HT, cardinality HT, bridge,
  positive-ABox, and DL-safe-rule adapters behind a complete source-level
  transactional session used by OWLAPI. Receipts expose the selected route,
  migrations, retained and invalidated state, and honest exact-rebuild
  boundaries.
- Route automatic first-class cardinality plus native-nominal sessions through
  the same normalized number-role separation, complete-ABox, role-automata,
  datatype, dropped-clause, and fence certificates as batch classification.
  The retained HT keeps cardinality definitions, role metadata, and native
  individuals, reuses disconnected probes, and fails closed when any typed
  certificate no longer holds.
- Retain first-class cardinality probes for the automatic proxy-ABox route.
  Every incremental candidate passes the existing concrete positive-role ABox
  closure and taxonomy-preservation certificate before commit; certificate-only
  queries are filtered through the same batch publication path.
- Retain typed HT models for the automatic nominal/number-restriction ABox
  route. The adapter carries the complete native ABox, cardinality definitions,
  inverse-role metadata, and supported inverse-functional equality clause into
  each revision, reconstructs negative-role assertions as guarded clashes, and
  repeats the batch no-blocking certificate before publication. Resumed models
  now repeat the nominal-introduction risk check before they can serve as SAT
  witnesses.
- Retain clause-only HT probe state for the automatic compact-nominal
  `ht_general` leaf. The adapter matches the batch worker's legacy input view,
  requires lossless conversion with no inverse-role, native-ABox,
  side-cardinality, or route-fence state, and verifies meaningful insertion and
  removal against fresh automatic classification.
- Seed automatic `ht_bridge` sessions from the exact public taxonomy already
  produced by the supervisor instead of repeating a full bridge
  classification. Changed dependency components still use bridge subject
  probes, unaffected rows remain exact, and any specialist defer takes the
  visible exact-classification fallback.
- Keep automatic `ht_bridge` sessions on that exact bridge core. Ordinary
  typed HT and quasi-order adapters can no longer intercept bridge
  initialization or fallback under the same route name; the previous
  interception produced nine extra subsumptions on ORE 9944. IBEX job
  51003988 proves fresh-result equality and exact restoration on both bridge
  profiles. Concept-only bridge replacements now retain disconnected query
  components, while the connected ORE edits honestly report an exact rebuild.
- Keep a certified Wine-family `nominal_ni_tbox` session for semantically
  redundant named-class edits. Insertions must already occur in the published
  exact taxonomy, removals must remain entailed after the candidate update,
  and the worker still rechecks its complete no-nominal-introduction
  certificate. All other edits use the exact automatic fallback. A nearby
  Wine TBox profile is also fenced out of the broader typed-ABox specialist,
  which could report a false inconsistency outside its validated shapes. On
  ORE 10702 plus one already entailed subclass axiom, insertion retained 653
  model/probe states, removal retained 806, both used `ht_delta`, and all three
  taxonomies had the same canonical SHA-256.
- Retain the certified `mirror_private` positive slice through its exact
  `ht_bridge` worker and rerun the existing reconstruction checks after each
  delta. Concept-only dependency traversal no longer merges unrelated fillers
  merely because their clauses use the same role; any changed clause containing
  a role atom still invalidates every query. On ORE 4669, adding and removing
  `GO_0000005 ⊆ GO_0000008` each retained 72,981 of 72,989 projection
  queries and invalidated 8. The added result matched an independent fresh
  mirror classification at SHA-256 `6f821693...`; removal restored
  `3c6f5166...` exactly.
- Preserve the classifier's stable clause order after source-level insertions.
  Frontend normalization may place a new generated clause before existing
  clauses; the session now keeps its clause mirror in stable-id order, so a
  later removal cannot retract an unrelated ABox assertion. This restores
  singleton-derived taxonomy across add/remove cycles on the automatic
  `certified_nominals` route.
- Verify atomic source-session migration across `elc`, `ht_rules`, and back to
  `elc`. The real-binary regression covers an exact route transition,
  meaningful rule insertion and retraction, a malformed replacement that must
  preserve the prior revision byte-for-byte, restoration after the declined
  transaction, and a subsequent meaningful EL delta equal to a fresh session.
- Retain CB context fixpoints for ordering-stable additions. For removals and
  replacements, rebuild only dependency components reached through changed
  concepts, roles, functions, individuals, or auxiliary constants, and retain
  exact taxonomy rows in disconnected components. Symbol-free, globally
  connected, and inconsistent cases fail closed to full classification.
- Keep exact singleton/ABox clauses on retained nominal CB sessions when the
  frontend certifies complete nominal metadata and no unrepresented typed side
  state remains.
- Add source-axiom, subset-minimal explanations through the native CLI and OWL
  Explanation API, including bounded enumeration, cancellation, imports,
  duplicate and annotated axioms, cardinality clashes, rules, native ABoxes,
  and automatic route migration during minimisation.
- Make OWLAPI incremental and explanation cancellation, timeout, and disposal
  terminate the complete native process tree. Protégé now waits for
  route-worker descendants to exit instead of reporting cancellation while an
  orphaned reasoner still consumes memory; the integration test launches and
  verifies a real child process.
- Verify OWLAPI failure atomicity with an unsupported SWRL built-in. A failed
  buffered `flush()` preserves the committed ontology and hierarchy; removing
  the unsupported change and adding a valid axiom starts a clean native
  session and publishes the recovered classification without claiming retained
  delta work.
- Treat an absent signature-expansion-cache dependency as the cache miss that
  the completion handler already represents. Debug builds now take the same
  ordinary-derivation fallback as release builds instead of aborting automatic
  bridge initialization on a recoverable stale suffix.

### Certification and release evidence

- Pass the ELC, hypertableau, consequence-based, and automatic-routing Lean
  certification gates from the v1.3.0 source. The routing capstone includes
  exact incremental revision publication and source-axiom explanation
  entailment and subset minimality. The public theorem audit rejects `sorryAx`
  and reports only `propext`, `Classical.choice`, and `Quot.sound`.
- Pass all 31 OWLAPI lifecycle and explanation tests and the packaged Protégé
  5.6.6 OSGi installation smoke, including native classification, a retained
  non-buffering update, and a source-axiom explanation in one session.
- Record a fresh 592-ontology ORE 2015 automatic-route sweep from engine commit
  `5c64a02`. Binary
  `cb9eabac9f5e4f351947b69f5f61df85cdf450da7f4f398b17cf34b79620aa7d`
  completes 591 ontologies: 588 retained-gold signature matches, two
  independently adjudicated consistency mismatches, one ontology without
  retained gold, and the established fail-closed ORE1194 parse error. Every
  semantic result field is identical to v1.2.0.
- Measure 1.494590 seconds mean and 0.1376 seconds median wall time, with
  221.573 MiB mean and 27.19 MiB median peak process-tree RSS over the 591
  correct completions. The exact aggregate and 27 intentional execution-route
  trace changes are recorded under
  `results/benchmarks/2026-08-30-v1.3.0-release/`.
- Separate execution-route provenance from release-blocking semantic fields in
  the corpus auditor. Status, verdict, consistency, signature, taxonomy counts,
  and mismatch counts still fail the release; a changed exact route is reported
  without being mislabelled as a semantic regression.

## [1.2.0] - 2026-08-30

### Certification and release evidence

- Complete the ELC, hypertableau, consequence-based, and automatic-routing
  certification gates from source. The release gates reject `sorryAx` and the
  Rust suite passes 2,217 library tests plus every integration target and the
  packaged-engine smoke test.
- Record a fresh exact-artifact ORE 2015 sweep on Intel Xeon Gold 6248 nodes.
  The automatic `km classify` route completes 591 of 592 ontologies under the
  release contract; ORE1194 remains the established fail-closed parse error.
  The semantic gate reports 588 gold matches, two independently adjudicated
  consistency mismatches in the retained gold, and one ontology without gold.
- Final benchmark binary
  `4d04cc8491597f67c9c0f4c57a5fe6422d46144643fbe74efbb8d64646ebfb91`
  measured 1.464575 seconds mean and 0.1559 seconds median wall time, with
  226.307 MiB mean and 26.98 MiB median peak process-tree RSS over 591 correct
  completions. All four aggregate metrics remain strictly below every retained
  external reasoner arm.

## [1.1.0] - 2026-08-26

### Faster automatic classification with certified publication

- Add a source-profiled flat-NF1 completion route and profitable mixed
  intersection, union, and finite-nominal routing. The automatic selector uses
  these routes only on source shapes and size ranges validated by full-corpus
  sweeps; other ontologies retain their established production routes.
- Reduce work in ELC, frontend profiling, clause handling, orchestration, and
  selected Konclude-compatible completion paths. These changes preserve the
  accepted taxonomy rather than weakening or approximating unsupported OWL
  features.
- Extend Lean certification for flat NF1, mixed ELC taxonomy publication,
  taxonomy-edge elision, positive empty sources, conservative mirror proxies,
  and disjoint-union ABox projection. Strengthen the HT release gate so every
  checker-backed Rust test excluded from ordinary unit testing runs under its
  required Lean checker environment.
- Keep CI manually dispatched and bound Cargo build concurrency to two jobs.
  Add a repository-local workspace preflight so release builds and proof gates
  fail before consuming the workstation's disk or memory reserve.

### ORE 2015 release evidence

- The automatic `km classify` route completes 591 of 592 ontologies under a
  240-second, 20-GiB process-tree contract. ORE1194 remains a fail-closed parse
  error. All 592 statuses and signatures are identical to the v1.0 preservation
  and independently adjudicated recovery ledgers.
- Final binary `fd9d7f1a1f4365a3262aeb37be8095631489257ea1e030e400a647d382b6a88a`
  measured 1.399664 seconds mean and 0.1303 seconds median wall time, with
  225.696 MiB mean and 27.02 MiB median peak process-tree RSS over correct
  completions on Intel Xeon Gold 6248 nodes.
- The fail-closed aggregate gate reports all four metrics strictly below each
  retained correct-completion arm for ELK 0.6.0, HermiT
  1.4.6.519-SNAPSHOT, Konclude v0.7.0-1138 (`0002e8063540`), and Sequoia
  0.6.1-alpha (`c5248ec7be30`).

## [1.0.0] - 2026-08-24

### Complete source-bound CB and automatic-routing certification

- Export the accepted CB production taxonomy as an exact common-source matrix.
  Every positive cell is backed by the checked chronological production
  derivation; every negative cell is backed by a finite, blocked, or regular
  countermodel. The complete source-bound closure and canonical-model chain is
  included in the public CB surface.
- Bind ELC, direct/mixed/bundle HT, all three cardinality HT publications, and
  CB publications to one common proper-term clause semantics. Each executable
  adapter fails closed unless its wire checker accepts the exact source and
  answer proposed to routing.
- Reconstruct complete row-major taxonomy answers from each accepted worker
  document. Cardinality answers are read from the covered certificate cells;
  bundle answers map target-only definers back through the checked source
  embedding.
- Add one evidence dispatcher for all HT families and one dispatcher for ELC,
  HT, and CB. A route tag selects no theorem: acceptance always delegates to a
  concrete source-bound checker.
- Add the concrete automatic-supervisor capstone. It checks the ordered
  selector and fallback sequence, proves every accepted publication exact, and
  derives completeness from the selected route or retained fallback's concrete
  publication fact.
- Strengthen routed sources with the complete requested named-class signature.
  An answer must use that exact signature and contain the complete row-major
  matrix, preventing a vacuous empty taxonomy from satisfying the routing
  contract.
- Audit the ELC, HT, CB, and routing capstones. All four local certification
  gates pass, reject `sorryAx`, and report only `propext`, `Classical.choice`,
  and `Quot.sound` on the public surfaces.

### Bind live CB imports and Pred transfers to the chronological derivation

- Separate clauses imported through inter-context Pred from ontology and core
  assumptions in each local production trace. The decoder requires every
  declared import to occur in the context's checked retained state; standalone
  taxonomy evidence rejects imports because it has no enclosing global proof.
- Keep chronological insertion-event traces core-only, then prove globally
  that every final retained clause is context-valid. This theorem discharges
  local import assumptions and proves every terminal Pred payload and arrival
  valid without treating imported clauses as source premises.
- Export the composed live-production theorem from the public CB certification
  surface. Exhaustive Pred coverage now consumes the same globally established
  retained-state invariant. Positive, empty-import, and forged-import fixtures
  pass, and the complete local CB certification gate passes without `sorryAx`.
- Add a source-bound live-derivation wire that does not require a preassembled
  global completeness/model fixture. Native KM constructs its production
  contexts, retained imports, arenas, and chronological evidence directly from
  the in-band typed source and terminal snapshot. A real Rust-to-Lean Pred test
  accepts the native document and rejects a forged forward sender reference.
- Add source-bound local Resolution and Factor closure. Lean independently
  enumerates all terminal candidates and checks a retained strengthening, plus
  terminal head normalization, so Rust emits no trusted candidate list. The
  native source-live fixture passes the standalone local-closure checker.
- Add source-bound Hyper and residual Join-3 closure checkers. Lean reconstructs
  the exact finite term/literal universe from the typed source and terminal
  contexts, enumerates substitutions, maximal providers, and bounded Join-3
  tuples, then requires retained strengthening. These checkers remove trusted
  candidate lists. The following ordering refinement binds those candidates to
  production's partial-order shape.
- Replace the temporary total literal-rank approximation with KM's executable
  partial ordering: predecessor triggers remain at the bottom, same-term named
  concepts can stay incomparable, Sequoia internal definers sit above named
  concepts, and root/non-root domains select their own mode. Lean also requires
  the exact Rust variable/individual/`f(x)`/`f(o)` term order and rejects unsafe
  bare-total modes, internal query concepts, duplicate terms, and unsupported
  term shapes. Native snapshots now emit the effective modes, internal mask,
  and predecessor triggers; real Rust-to-Lean Hyper and Join-3 candidates pass,
  while a forged duplicate term universe is rejected.
- Add source-bound direct Succ and r-Succ closure. Lean decodes the live forward
  and reverse edge maps, independently selects every maximal direct Succ offer
  and every enabled successor-edge × central-reach pair, and checks both exact
  reverse-edge delivery and retained strengthening of the target hypothesis.
  Rust emits and gates the nested certificate from the same terminal snapshot;
  the real cross-language fixture passes through local, Hyper, Join-3, and Succ
  closure checkers. Reach identifiers remain bounded and duplicate-free, but
  deriving that metadata independently from the typed source remains open.
- Add source-bound Eq closure over the same terminal snapshot and production
  partial order. Lean independently enumerates every provider/target/head-index
  tuple, recomputes maximality, performs KM's first direct-position rewrite,
  applies the exact equality/inequality suppression and head normalization,
  and requires a retained strengthening. The rewrite and complete paramodulant
  have semantic soundness theorems, every candidate has a checked origin, and
  native Rust output passes the executable checker. The canonical-model theorem
  connecting this closure to ordered-paramodulation completeness remains open.
- Add source-bound ordinary Pred closure. The decoder now requires exact,
  duplicate-free terminal Pred-pool and edge watermarks. Lean independently
  recomputes every eligible final retained pool index for every non-nominal
  sender edge, requires the serialized sent-index list to match exactly,
  reconstructs each backward-substituted payload, enumerates the receiver's
  complete provider Cartesian product, and requires retained strengthening of
  every arrival. Rust emits the nested document from its terminal snapshot and
  fails closed on checker rejection. The native Rust document passes the real
  checker. Nominal-ground r-Pred remains a separate open rule family.
- Add source-bound nominal-ground r-Pred closure and compose it after ordinary
  Pred over the same terminal snapshot. Lean reconstructs individual-labelled
  edges, checks both the x-free per-source multi-edge branch and x-containing
  per-edge branch, compares every sent pool index exactly, and checks every
  receiver-provider arrival product. A non-empty native root send and arrival
  passes both the established transfer checker and the new source-bound
  checker. The source term-order refinement now enumerates actual source/live
  terms instead of the reserved, unrepresentable individual-ID-zero slot.
- Require source-bound certificates to describe a genuinely quiescent terminal
  state: no queued clauses or messages, no dirty contexts or r-Succ edges, no
  truncation, and complete Pred, Succ, and r-Succ watermarks. Lean exposes the
  global and per-context terminal invariants, and native forged-state tests
  reject pending messages and dirty contexts.
- Close the Pred-pool population gap. Lean now requires bounded,
  duplicate-free pool IDs and proves that every Pred-eligible retained clause
  occurs in the pool. KM uses one eligibility predicate for both ordinary
  saturation and shared-base seeding; this corrects the shared-base omission
  of nominal equality clauses such as `o ≈ x`. A representation regression
  test and a forged missing-pool certificate test cover both sides.
- Compose the nested source-bound certificate into one public production
  closure theorem. A single accepted document now yields terminal quiescence,
  source-valid retained clauses, and closure under local Resolution, Factor,
  Hyper, Join-3, direct Succ, r-Succ, ordered equality, ordinary Pred, and
  nominal r-Pred over the same typed source and terminal snapshot. This is the
  unified saturation premise for the remaining canonical-model bridge.
- Prove ordered ground-resolution completeness modulo KM's retained-antichain
  redundancy. The candidate-model argument now accepts a retained clause that
  strengthens an inferred resolvent, instead of requiring the exact resolvent
  to remain stored. The polarity-aware CB grounding preserves this
  strengthening relation, including inequalities translated as negative
  equality atoms. This removes the generic subsumption mismatch from the
  source-bound canonical-model bridge; transporting each production rule into
  the required ground closure remains open.
- Generalize the ordered candidate-model theorem from finite atom types to any
  well-founded linear atom order. Production's recursive `FTerm` syntax is not
  finite, so the former type-class requirement could not certify its live term
  algebra even though the proof only recurses down the order. The translated
  retained antichain now has a `sorry`-free canonical-model endpoint from
  modulo-subsumption closure, and checked FCL strengthenings transport directly
  into that ground antichain. Establishing closure from all context-local and
  inter-context production families is the next remaining bridge.
- Connect production's ordinary local Resolution rule exactly to ground
  resolution for inequality-free retained contexts. The proof derives the
  shared source literal from both translated atom occurrences, proves that
  list-level literal removal commutes with finite ground-clause translation,
  and transports the retained FCL strengthening into the ground antichain.
  Consequently, the single composed source-bound production certificate now
  yields a `sorry`-free canonical valuation for every clash-free terminal
  context in this slice. Factor and ordered paramodulation must extend this
  result across explicit equality/inequality polarity before contexts can be
  assembled into the full source model.
- Remove the feature restriction from the local candidate-model layer by first
  treating every production `FLit` as a propositional atom. KM's list-level
  Resolution now translates exactly to ordered finset resolution for concepts,
  roles, equalities, and inequalities, and source-bound antichain closure yields
  a clash-free candidate valuation for every terminal context. This separates
  the remaining obligation cleanly: Factor and Eq closure must show that this
  valuation can be replaced by an equality-coherent term interpretation, while
  Succ and Pred assemble those local interpretations globally.
- Expose the equality-normal-form invariants implied by every accepted
  source-bound terminal context. No retained head contains reflexive equality,
  reflexive inequality, or a matching equality/inequality pair. These are now
  proved consequences of the executable head normalizer, rather than comments
  about Rust filtering, and provide the first premises for turning the raw
  literal candidate valuation into an equality-coherent term model.
- Eliminate the Factor enumerator from the source-bound semantic surface. For
  any retained clause and any indexed pair of distinct head equalities with a
  common left term, every successfully normalized Factor conclusion now has a
  retained strengthening. The theorem reconstructs the exact finite candidate
  and obtains its coverage from the same composed terminal certificate. This
  is the pairwise equality-consistency premise needed by the ordered canonical
  term-model construction.
- Eliminate the ordered-paramodulation enumerator from the source-bound
  semantic surface. Given concrete retained equality and target clauses, the
  theorem checks their terminal indices, maximal-head membership, direct
  rewrite, production-case guard, and normalized head, reconstructs the exact
  Eq candidate, and obtains a retained strengthening from the same terminal
  certificate. The composed production theorem now exposes both Factor-pair
  and Eq-pair closure without trusting Rust's serialized candidate list.
- Correct source-bound maximal-head reconstruction to match production Rust.
  Maximality in KM's partial order means that no distinct head literal is
  greater; it does not mean that every other literal is below the candidate.
  The former Lean predicate omitted every member of a mutually incomparable
  disjunction and therefore under-checked Hyper, Eq, Join-3, and Succ closure.
  Lean now proves that both members of an incomparable pair are maximal, a Rust
  regression test checks the same bitmask, and the full local CB certification
  gate, including native Rust-to-Lean closure documents, passes with the
  expanded candidate set.
- Prove the order-transfer lemma needed by the CB canonical model. On any
  retained head, a maximum of an injective total rank extending KM's partial
  literal order is one of KM's production-maximal literals. Therefore the
  existing all-partial-maxima closure covers whichever literal a total ordered
  model construction selects. Constructing and checking the finite extending
  rank over the complete source/live literal support remains the next step.

### Accept empty exact CB transfer partitions

- Permit exact CB inter-context and Pred send-coverage certificates with zero
  transfers. A saturated run with no eligible predecessor edge has an empty
  transfer partition; rejecting that state made the executable certificate
  format incomplete. A kernel-evaluated no-edge fixture checks the empty
  ordinary partition through the full send-coverage decoder.
- Reconstruct the terminal Pred sender snapshots and complete transfer
  partition natively from each live predecessor edge and its final retained
  `pred_pool_seen` records. The producer removes historical IDs eliminated by
  back-subsumption, orders final sends clause-major/edge-minor, derives each
  backward-substituted payload, and separates the nominal-ground sender. Real
  Lean checker tests accept both ordinary and nominal-root documents. The
  release gate now requires both cross-language paths.

### Correct the CB terminal predecessor-edge binding

- Correct the executable Lean terminal-state checker to compare each
  context's `edge_seen` watermarks with pushed-set lengths on edges incoming to
  that receiver. The previous expression selected the same context as a
  sender and therefore inspected outgoing edges, while Rust serializes the
  receiver context's predecessor map. A directed two-context fixture now
  distinguishes the two orientations and proves that an edge from context 0
  to context 1 contributes no incoming watermark to context 0 and one to
  context 1.
- Rebuild the complete live-state and public CB certification surfaces after
  the correction. Their axiom reports remain limited to `propext`,
  `Classical.choice`, and `Quot.sound`.
- Add native Rust terminal-state emission from the same deterministic live
  snapshot used for publication. The emitter reconstructs the enclosing
  certificate's Pred edge and transfer evidence, serializes receiver-side
  predecessor watermarks and outgoing r-Succ pair watermarks separately, and
  can require the standalone Lean checker before stdout. Missing coverage,
  missing candidate configuration, or checker rejection fails closed.

### Start the concrete automatic-routing certification

- Add a source-indexed routing composition layer in Lean. A worker publication
  can be erased into a portfolio only after its evidence checker accepts the
  proposed answer against the exact source delivered to that worker. Lean then
  proves soundness and completeness for profile-selected sequential portfolios,
  with coverage remaining an explicit fragment or fallback obligation. The
  capstones contain no `sorryAx`.
- Mirror the semantic branch order and complete set of production automatic
  routes in Lean. Each selected route is classified as fragment-complete,
  fallback-complete, or a total CB-family calculus. The mirror also records
  mandatory source identity and the routes whose absorbed preprocessing still
  needs a source-equivalence certificate. Concrete profile-predicate and worker
  adapter proofs remain before the integrated routing theorem is complete.
- Add the versioned executable automatic-selector checker and a local routing
  certification gate. The checker recomputes the ordered Lean selector and
  rejects a claimed route that differs; fixtures cover the large Horn fallback
  branch and a forged ELC selection. The gate audits the routing capstones for
  `sorryAx`, runs both wire checks, and executes the focused Rust release
  regression.
- Replace the automatic large Horn-functional atomic bridge leaf with the
  bridge-first `production_all` portfolio. The bridge still runs before CB with
  two bounded subject workers, preserving the non-concurrent memory schedule,
  but an honest bridge decline now starts the exact fallback instead of ending
  classification. The focused release-mode routing regression and the Lean
  selector mirror both pass.
- Make every remaining automatically selected atomic ELC/HT specialist retry a
  source-appropriate exact route after an honest decline: nominal/ABox inputs
  use the nominal-aware CB calculus, while nominal-free and certified-positive
  inputs use the production portfolio. Explicit matrix routes remain atomic.
  Lean proves that every eligible specialist decline has a fallback whose
  coverage does not depend on the failed specialist fragment. Unit and process
  regressions force ELC failure, verify automatic recovery with the exact
  taxonomy, and verify that explicit `--route elc` still fails closed.
- Certify the automatic supervisor's actual ordered execution plan in Lean.
  The new theorem composes source-indexed worker adapters, proves every
  publication sound, and proves coverage through either the selected complete
  route or its retained exact fallback. Completeness is an explicit adapter
  obligation and cannot be inferred from a route tag or worker termination.
- Add the certified frontend-adapter theorem used to lift an ELC, HT, or CB
  worker from its normalized source to the router's exact source. The adapter
  must prove semantic equivalence for every published answer; Lean then
  transports both source-bound soundness and completeness through the
  translation. Byte hashes and route labels cannot discharge this obligation.
- Unify the executable ELC, HT, and CB publication documents behind one tagged
  Lean checker. The worker tag selects a decoder but supplies no theorem
  premise: every accepted branch recovers its existing source-bound soundness
  and completeness contract, including the exact published taxonomy payload.
- Embed ELC's exact raw frontend clauses into CB's general proper-term
  first-order source language. Lean proves satisfaction equivalent for every
  clause and ontology, including individuals, auxiliary names, and arbitrarily
  nested Skolem functions. This establishes a semantic common-source boundary
  for ELC and CB without relying on byte identity or hashes.
- Extend that common-language embedding to ELC's exact V5 residual source.
  Equality atoms, nested terms, individuals, auxiliaries, concepts, and roles
  now have proved clause and whole-list satisfaction equivalence in the common
  proper-term language, rather than covering only the ordinary raw partition.
- Prove the reverse ELC residual model construction. A disjoint, injective
  constant code reconstructs every individual and labelled auxiliary exactly;
  function interpretations preserve arbitrary nesting. Lean now proves full
  residual-taxonomy equivalence between ELC semantics and the common source,
  not only satisfaction preservation from an existing common model.
- Bind the finite identifiers decoded by the executable V5 ELC wire to that
  common residual source. Lean proves natural extension and finite restriction
  preserve equality-bearing residual clauses and all taxonomy queries. One
  accepted wire now yields both its existing publication contract and this
  complete source-translation theorem.
- Package HT's retained direct clauses and complete, uniquely keyed Skolem-pair
  family as a routing source. Lean proves both model-existence equivalence and
  taxonomy-entailment equivalence with the exact existential HT ontology. This
  makes existential projection a checked source translation rather than an
  assumed preprocessing step.
- Extend the HT routing-source contract to cardinality projections. Lean proves
  that the complete maximum/minimum frontend clause families, witness
  expansions, distinctness constraints, and exact complementary-pair
  recognition have the same models and taxonomy consequences as the
  first-class cardinality definitions consumed by certified HT search.
- Add one executable joint native-ABox classification checker for all direct,
  mixed, bundle, and cardinality variants. The checker injects one shared TBox
  source and ABox into both global-consistency and complete-taxonomy evidence;
  acceptance proves both source-level contracts and never trusts fingerprints
  or independently supplied duplicate sources.
- Normalize signed direct HT clauses into the same proper-term first-order
  source used by ELC and CB. Lean proves clause, ontology, and taxonomy
  equivalence: negative body concepts move to heads, negative head concepts
  move to bodies, and existential atoms are explicitly excluded because their
  separate Skolem-pair and bundle projections carry that obligation.
- Bind that signed normalization theorem to an executable, versioned direct-HT
  source document. Its decoder reruns exact name-to-finite-ID projection,
  rejects residual existential atoms, maps the finite source into the common
  first-order ontology, and proves the complete taxonomy equivalent to the
  exact HT source carried by the certificate.
- Reconstruct mixed HT Skolem-pair sources in the common proper-term language.
  Lean proves that the two shared-function role/filler clauses are equivalent
  to the checked HT pair semantics for positive or negative bodies and fillers,
  lifts the result to whole ontologies and taxonomy entailment, and binds it to
  a versioned mixed-projection wire. The wire rejects existential atoms inside
  residual or pair bodies and proves its common-source taxonomy equivalent to
  the exact projected HT target.
- Reconstruct multi-filler HT Skolem bundles in the common proper-term source,
  including the role-witness clause for bundles with no concept fillers. Lean
  proves whole-bundle model and taxonomy equivalence, and binds the result to a
  versioned, fail-closed wire that preserves the checked source-concept image
  across finite-name projection and the exact HT target.
- Reconstruct the cardinality frontend's actual proper-term clause families.
  Lean proves exact semantics for universal maximum pigeonhole clauses,
  minimum Skolem role and filler clauses with every required witness
  disequality, and complementary-pair split and clash clauses. Function names
  derive from both checked definition and witness slots, preventing accidental
  witness sharing across cardinality definitions.
- Compose every reconstructed cardinality clause family into one shared source.
  A typed, injectively coded address assembles all minimum-witness families into
  one proper-term function interpretation. Lean proves both directions of model
  construction and complete taxonomy-entailment equivalence for whole
  definition lists and complementary-pair lists.
- Connect finite executable HT concept and role identifiers to the reconstructed
  natural-number cardinality source. Lean proves projected definition and
  complementary-pair semantics in both directions through finite restriction
  and natural extension, preparing the direct executable cardinality wire.
- Bind the versioned direct-cardinality executable wire to one combined common
  ontology containing its exact signed residual and reconstructed cardinality
  clauses. The decoder rejects residual existential atoms, and Lean proves the
  common taxonomy equivalent to the exact direct HT target with first-class
  cardinality definitions.
- Separate mixed Skolem functions from cardinality witness functions with a
  proved namespace shift. Lean proves term, literal, clause, and whole-ontology
  semantic preservation, then proves that the merged model retains the mixed
  finite prefix and exposes the cardinality model exactly through its shifted
  suffix. This prevents accidental cross-family function aliasing.
- Bind the versioned mixed-cardinality executable wire to that disjoint common
  source. Its decoder rejects existential atoms in both residual clauses and
  Skolem-pair bodies. Lean constructs and restricts merged models in both
  directions and proves that the common proper-term taxonomy is equivalent to
  the exact mixed HT target with first-class cardinality definitions.
- Extend the same collision-free common source to bundle-cardinality inputs.
  The executable decoder fails closed on residual existential atoms, Lean
  preserves every bundle role and filler witness through the merged function
  table, and the capstone proves complete taxonomy equivalence at every checked
  source-concept image in the renamed bundle target.
- Unify all six executable HT source translations behind one tagged checker.
  Each accepted direct, mixed, bundle, or cardinality document now yields its
  complete branch-specific common-source-to-target taxonomy equivalence. The
  direct branch additionally composes signed normalization with its checked HT
  projection instead of stopping at the intermediate normalized source.

### Close the executable ELC certification boundary

- Add the wire-level ELC publication capstone. Acceptance of the exact
  `WireCertificate` consumed by `elc-cert-check` now proves that decoding
  succeeded and yields the same decoded V5 certificate together with exact
  source-level inconsistency, ID-taxonomy, and named-taxonomy semantics. This
  closes the gap between the prior theorem over an already decoded value and
  the executable JSON checker boundary.
- Make the native ELC checker import that executable capstone and extend the
  local gate's axiom audit to require it. The exhaustive ELC gate passes with
  no `sorryAx`: production-fixpoint reconstruction, source partitioning,
  canonical witnesses, finite residual compilation, tamper rejection,
  fail-closed checker configuration, and exact checker-approved publication
  all pass against the real Lean executable.

### Complete the local hypertableau certification gate

- Audit the executable HT publication boundary across ordinary, cardinality,
  native-ABox, and native-ABox-cardinality global and taxonomy routes. Each
  accepted branch reruns its source normalization, complete production-run or
  run-matrix check, and exact payload binding. The public Lean surface exposes
  13 capstones and its kernel axiom report contains no `sorryAx`.
- Pass the exhaustive local HT gate: every checker declared in the Lake
  manifest builds, all public capstones pass the axiom audit, and the complete
  Rust-to-Lean suite passes, including 16 publication-boundary tests covering
  route dispatch, source projection, frontier histories, checker rejection,
  bridge bypass attempts, complete taxonomy payloads, role chains, native
  ABoxes, and cardinality.
- Reclaim statically linked native checker executables automatically when the
  CB, HT, or ELC gate exits. They are reproducible gate products and had grown
  the shared Lean cache by about 12 GiB during the HT audit. Set
  `KM_CERT_KEEP_NATIVE_CHECKERS=1` only when retaining binaries for a focused
  investigation.

### Advance the CB semantic refinement

- Add a compact joint production boundary for the typed CB source. Lean checks
  one chronological proof DAG containing local and arbitrarily nested Pred
  nodes, then requires every positive taxonomy cell to cite the exact checked
  node that proves its target unit or contradiction. Negative cells retain
  independently checked finite or arbitrary-chain regular countermodels. The
  matrix shape, publication bits, public names, source encoding, and shared
  proof are checked together. Native KM emits each insertion event once,
  rejects cycles and forward references, invokes the real Lean checker
  fail-closed, and has cross-language tests for local and Pred DAGs plus a
  forged cell redirected to the wrong node. This closes detached and duplicated
  positive evidence; automatic delivery of the typed source through routing is
  still required before this becomes the default certified route.
- Add the source-bound extensional production capstone. `CBTaxonomyWire` now
  accepts complete production traces for positive cells and the strongest
  arbitrary-chain regular countermodel for negative cells. The new
  `cb-source-taxonomy-cert-check` executable checks the typed source, exact
  encoded ontology, complete row-major matrix, public name payload, and every
  cell's soundness/completeness evidence in one document. Mandatory CB mode can
  use `KM_CB_TYPED_SOURCE_CERT`,
  `KM_CB_SOURCE_EXACT_TAXONOMY_CANDIDATE`, and
  `KM_CB_SOURCE_EXACT_LEAN_CERT_CHECKER`; no abstract global-closure checker is
  trusted on this path, and failed or unresolved evidence produces no stdout.
  Cross-language tests run the real worker and checker on a derived positive
  and explicit negative cell, accept both finite and regular negative evidence,
  and reject a forged publication bit.
- Add `run-cb-certification-gate.sh`. It builds every declared native CB
  checker, audits all public CB capstones for `sorryAx`, and runs the real
  fail-closed process tests. The first exhaustive run found four theorem-only
  modules incorrectly declared as executables and three wire auditors without
  entry points. The manifest now declares only real checkers, and the Hyper,
  Join-3, Succ, and r-Succ wire auditors link as JSON executables. The complete
  local gate passes. This is not yet a CB release: total standalone-trace
  production for every cross-context inference shape and routed typed-source
  delivery remain open.

- Add `CBLiveExactTaxonomyPublication`, the production-bound exact-matrix
  capstone for CB. Every row-major cell over the materialized query concepts
  must cite reflexivity, an exact live positive, an exact unsatisfiable-row
  contradiction, or a checked countermodel. This reuses the chronological
  production proof instead of duplicating positive derivations and expands
  compact bottom rows to their semantic all-superclasses meaning. Lean proves
  every accepted bit exact for the normalized ontology. The native checker
  builds without `sorryAx`. KM can now write this matrix through
  `KM_CB_EXACT_TAXONOMY_CANDIDATE`: reflexive, live-positive, and bottom-implied
  cells are filled automatically, while omitted cells carry a fail-closed
  `unresolved` marker and are counted. Automatic negative-evidence generation
  and a regular/infinite model constructor remain open, so this is local
  integrated work rather than a release.
  The producer now fills omitted cells that have a one-element countermodel by
  solving the exact sole-domain propositional reduction. It emits complete
  concept, role, constant, and function tables, which Lean independently checks
  against every normalized clause and the failed subsumption witness. Cells
  needing larger or regular models remain unresolved. Setting
  `KM_CB_EXACT_LEAN_CERT_CHECKER` now adds the exact checker to mandatory CB
  publication: KM requires an exact-candidate path, refuses any unresolved
  cell, and publishes only after both the live derivation checker and the exact
  matrix checker accept. Process-level tests cover missing configuration,
  checker rejection, and successful dual-checker publication.
  The bounded producer now tries two-element models after the sole-domain
  reduction. It enumerates referenced constant and unary-function tables,
  grounds each clause over all values of its actual variables, and solves the
  remaining concept and role tables propositionally. Explicit caps on table
  interpretations, ground instances, atoms, and DPLL nodes leave expensive
  cells unresolved. Emitted two-element models remain subject to the same
  independent Lean table and source-ontology check.
  Add the query-augmented blocked-countermodel layer for the remaining finite
  quotient cases. It inserts exact `A(w)` and `not B(w)` units into the
  authoritative blocked grounding, checks that a resolution saturation has
  exactly those premises and remains open, and constructs the existing
  equality-quotient source model with the failed subsumption witness. The
  exact taxonomy checker accepts this as a second negative evidence form and
  transports it through the production normalized-source identity. The native
  exact-matrix producer now constructs these certificates from the
  production-bound blocked grounding, computes a complete propositional
  resolution closure, and fails closed on contradiction or explicit clause and
  resolution-attempt caps. Focused tests cover both an accepted open closure
  and rejection of a refuted query. Genuinely infinite regular evidence remains
  open for the full SROIQ source.
  Add the first regular negative-evidence bridge for exact ALC-shaped CB
  sources. A bounds-checked wire requires byte-structural semantic identity at
  both boundaries: the decoded ALC indexed-Skolem encoding must equal the exact
  production CB source, and the checked regular certificate ontology must equal
  its guarded HT translation. Lean then transports the HT regular unravelling
  through ALC semantics and installs the CB Skolem functions, yielding a
  possibly infinite `TModel` that refutes the taxonomy cell. The exact matrix
  accepts this as `regularALC`; richer equality, nominal, and cardinality
  projections remain open.
  Extend regular CB countermodels through the equality-free RBox. The new
  source-preserving syntax retains production clause order and proves the
  semantic transport for subroles, inverse-role equivalences, and binary role
  chains alongside the ALC forms. Its wire independently checks the exact CB
  source encoding, HT residual clauses, normalized role clauses, root query
  labels, and regular certificate. Exact taxonomy cells can cite this as
  `regularRole`. Functionality, nominals, qualified cardinality, and longer
  chains remain outside this fail-closed projection.
  Add exact nominal-aware regular countermodels on top of that role fragment.
  The mixed source representation preserves arbitrary production clause order,
  including interleaved nominal and existential clauses, so every Skolem index
  remains exact. A checked anchored equality certificate maps each source
  individual to a canonical root; Lean proves the corresponding nominal
  concept is exactly that singleton, combines it with the base role model, and
  installs the full CB term model. The bounds-checked wire verifies exact CB
  source identity, residual and RBox identity, every individual-to-root anchor,
  query labels, and certificate acceptance.
  Extend the same mixed, order-preserving source through global functionality
  and qualified at-most restrictions. The projection records an HT maximum
  definition for each source clause and includes explicit residual unit clauses
  proving that every activation marker is universal; functionality also proves
  its selected filler universal. Lean derives the unconditional CB semantics
  from those checked obligations and the anchored slot-preserving regular
  model. A new exact wire checks the source encoding, projected RBox/residual,
  cardinality-definition list, nominal roots, query labels, and full anchored
  cardinality certificate. Exact taxonomy cells can cite `regularNominal` or
  `regularCardinality`; Rust generation of these evidence forms remains to be
  connected before the complete production gate can use them automatically.
  The first cardinality wire is the same-signature specialization: marker
  and functionality-filler concepts are selected from the decoded source
  concept bounds. It is sound but not a complete evidence form when every
  source concept is constrained away from top.
  Add the fresh-signature construction needed for the general case.
  `CBSourceConceptRenaming` proves exact semantic transport for every source
  clause constructor and role chains. The fresh cardinality projection embeds
  source concepts with `Fin.succ`, reserves target concept zero as the universal
  marker and functionality filler, and pulls a checked target countermodel back
  to the exact source signature. Its bounds-checked wire verifies the original
  production source at the original concept bound and the anchored certificate
  at one additional concept. The exact taxonomy matrix accepts this as
  `regularFreshCardinality`. Theorems build without `sorryAx`; native Rust
  generation remains open.
  Add checked arbitrary-chain projection over an enlarged role signature.
  `CBSourceSignatureRenaming` proves simultaneous concept/role pullback for
  every exact source constructor and finite chain. A binary derivation tree
  composes renamed source-role atoms only through listed binary target rules;
  Lean proves this entails the original indexed chain semantics. The combined
  regular countermodel and bounds-checked wire preserve the exact production
  source while allowing fresh intermediate target roles, the fresh universal
  concept, nominals, functionality, and qualified at-most clauses together.
  Exact cells can cite `regularArbitraryChain`.
  Bind the arbitrary-chain regular countermodel to the exact typed production
  source. The new wrapper checks the countermodel over the canonical source and
  transports it through the source certificate's injective Skolem-function
  allocation, so negative evidence no longer assumes identity allocation.
  Extend the regular source and Rust adapter with guarded qualified minimum and
  maximum clauses. Lean derives their exact cardinality semantics from checked
  HT definitions, including an injective minimum-witness family. The native
  checker accepts an OWL-derived mixed-cardinality source with sparse
  nonidentity allocation and rejects a forged allocation target.
  Add the canonical finite binary compiler and prove it conservative in the
  other direction. Every model of the original finite chain family extends to
  the compiled signature by interpreting each fresh path role as relational
  composition, while the existing derivation theorem proves every compiled
  model satisfies the source chains. The Rust frontend now applies this exact
  right-associated construction, retains the generated binary rules through
  preprocessing, preserves legacy binary RBox rows, and carries longer source
  chains in an explicit `chain-n` row. Short malformed chains fail closed.
  Focused Rust tests check the exact generated rule family and retention.
  Connect this strongest regular evidence form to the native producer. Rust
  recovers the typed source directly from the independently checked production
  certificate, requires every repeated embedded source binding to agree,
  applies the proved canonical binary compiler, and runs the total HT
  countermodel search on the exact enlarged projection. Certificate-only
  signature floors preserve unused fresh names without changing the clause set.
  The exact taxonomy matrix now inserts accepted `regularArbitraryChain`
  candidates after its bounded and blocked finite attempts. A dedicated Lean
  executable checks the generated wire directly; cross-language tests cover an
  empty source, a genuine length-three role chain, one and two global
  functionality axioms, a core GCI, a native nominal root, and rejection of a
  forged nominal-root assignment. A certification-only
  exact definition multiset supports repeated universal markers without
  changing the optimized reasoner's historical lookup. Native production now
  seeds one checked root per source individual and publishes the corresponding
  anchored nominal assignment. This connects all constructors in the exact
  typed CB source to native regular countermodel generation. The integrated CB
  gate remains to be run before this certification layer can be called complete.
- Bind the mandatory CB certificate to the exact grouped taxonomy that the CLI
  serializes. The production document now carries the concept-name interner,
  one unique row per public subject, every positive cell, every unsatisfiable
  row, and the global inconsistency flag. Lean requires the grouped rows to be
  exactly the flattening of the checked positive and contradiction witnesses,
  proves every positive cell and unsatisfiable row sound, proves a reported
  global inconsistency refutes every source model, and accepts a reported
  consistency result only when the nested blocked saturation omits the empty
  clause and therefore constructs a typed source model. Certified mode fails closed
  on unsupported input clauses or output rows without retained witnesses, and
  serializes the checked row map after acceptance. It materializes direct-
  bottom roots and temporarily bypasses SCC-alias and nominal-label query
  shortcuts so these optimizations cannot escape the proof boundary; ordinary
  classification keeps all three optimizations. Negative taxonomy cells and a
  reported consistency result still require the global completeness layer, so
  this is an integrated development milestone rather than a release.
- Add the first exact production-state binding for the integrated CB model
  certificate. KM now exports both compact context-clause arenas, the active
  packed-term layout, deterministic retained IDs, queue state, edge watermarks,
  and truncation flags from the engine that reached the fixpoint. Lean decodes
  the raw `UInt32` terms independently and accepts only when every live context
  resolves to the exact source-bound retained clauses and terminal metadata
  already checked by the global closure document. It also reconstructs every
  incoming and outgoing edge from the certified Pred snapshots and requires
  exact agreement with the live endpoints, labels, pushed predicates, and edge
  watermarks. The native checker rejects malformed or substituted evidence.
  Mandatory CB Lean mode now retains that same production engine, combines its
  snapshot with the source-bound global-model certificate, invokes the native
  checker before extraction, and emits no classification when configuration,
  evidence, I/O, or checking fails. Automatic construction of the nested global
  certificate remains unreleased work before the complete CB gate can pass.
  Mandatory mode now also disables shared-closure pre-seeding and records every
  successful context-clause insertion in exact chronological order, including
  clauses later removed by redundancy. The Lean live-state checker resolves
  every event through the correct arena, checks its context and ordering domain,
  requires gap-free sequence numbers, and confirms that every terminal retained
  clause has an insertion event. This supplies the well-founded event stream
  from which the producer can reconstruct rule justifications using only earlier
  premises; ordinary runs retain sharing and allocate no history.
  KM now classifies each insertion seed as an indexed context-core assumption,
  an indexed normalized ontology fact, or a still-derived event. The live-state
  live-state wire rejects unknown origin tags, missing or spurious indexes, and
  any core or ontology claim whose indexed clause is not structurally exact.
  Lean exposes the accepted index equalities as reusable theorems for the
  chronological derivation checker. Head-filtered facts deliberately remain
  derived until their transformation receives separate checked evidence. The
  semantic seed theorem proves every accepted non-derived event in every model
  of the exact source ontology that satisfies the event's exact context core.
  It supplies the base case for induction over the chronological insertion
  stream without assuming the validity of any derived event.
  Add the chronological insertion-derivation theorem. A local derived event may
  cite only explicitly indexed earlier events from the identical context and
  then append a checked production-trace fragment. The fragment may contain
  source instantiations and intermediate Resolution, Paramodulation, Factor,
  reflexive-Inequality, or Join-3 steps that KM did not retain as live clauses.
  Lean proves by induction that a certified history makes every inserted clause
  valid under its exact context core. Inter-context arrivals are intentionally
  excluded until their evidence is bound to the checked Pred/r-Pred transfer.
  Add the executable chronological evidence wire and native
  `cb-live-insertion-derivation-check` checker. It folds over the exact live
  insertion stream, rejects evidence-length mismatches, future and
  cross-context references, malformed or failing trace fragments, omitted
  conclusions, and seed/local origin confusion, and constructs the certified
  history during decoding. This checker remains separate from mandatory CB
  publication until KM emits evidence for every derived event.
  KM can now emit a nested producer candidate with
  `KM_CB_DERIVATION_CANDIDATE`. It emits checker-ready empty evidence for every
  exact seed and the deliberately unsupported `unproved` tag for each remaining
  derived event. The native checker therefore rejects incomplete candidates,
  while the artifact gives rule reconstruction a length-exact per-run worklist
  without weakening mandatory publication.
  The candidate producer now reuses the already source-bound production trace
  for each derived insertion that remains retained in its terminal context. It
  accepts a nested trace array only when the complete context count and every
  context id match the live snapshot, then copies the trace for independent
  Lean decoding. Removed events and retained events without a matching trace
  remain `unproved`; no structural JSON match is trusted as certification.
  Add checked evidence for insertions removed by redundancy. The producer
  copies the context's complete discarded-witness list and source-bound trace.
  Lean rechecks the trace, independently decodes every discarded clause and
  retained strengthening index, finds the exact live event clause, and proves
  it from that stronger terminal clause. Missing or forged deletion witnesses
  reject instead of falling back to a forward reference.
  Extend the live snapshot with the exact post-preprocessing
  normalized ontology, source and runtime symbol bounds, and each context's
  core, query concept, and nominal-ground identity. Lean independently decodes
  these compact engine values and requires exact equality with the nested
  source-bound production certificate. Generated global evidence can therefore
  use the live snapshot as its authoritative input, but cannot choose a
  different ontology, signature, or context identity.
  Record the production rule family at the clause-insertion boundary for every
  derived event. Hyper, local and arriving Pred, Succ, Eq, Factor, Join, and
  branch-decision insertions are distinguished without changing scheduling or
  the derived clause set. Seed classification remains structurally exact and
  cannot overwrite an explicit derived-rule origin. This is producer metadata,
  not trusted proof: generated justifications still require independent Lean
  reconstruction and checking.
  Version 5 adds exact Hyper provenance: the normalized ontology-clause index,
  its complete instantiated clause and substitution, and every selected local
  premise and matched predicate in source-body order. Lean independently
  rechecks the source instantiation, arena bounds, and positive-premise
  membership. The Rust producer now converts ordinary Hyper firings into local
  chronological Resolution traces that cite only earlier insertions in the same
  context. Firings affected by filtering or Nom transformation fail closed and
  retain the existing unsupported or externally checked fallback until those
  transformations receive dedicated evidence.
  Generate local evidence for two more production rules. Succ hypothesis
  insertions are emitted as explicit tautology steps. Factor insertions record
  the exact earlier source-clause id and the common, first, and second terms;
  Lean bounds-checks those terms and re-evaluates the production Factor step
  against the actual arena clause and inserted conclusion. The chronological
  producer emits the matching one-premise trace only when its independently
  reconstructed compact conclusion equals the live event clause.
  Paramodulation now records both exact source-clause ids, the oriented
  equality, and the rewritten literal. The candidate producer independently
  reconstructs the compact Eq conclusion, requires both sources to be earlier
  insertions in the same context, and emits a two-premise trace. Lean decodes
  the same arena clauses and packed terms and accepts the insertion only when
  its executable paramodulation rule reconstructs the exact live conclusion.
  Join now records exact consumer and provider ids for ordinary ground
  resolution, and exact consumer, provider, bridge, ground/general predicates,
  and individual term for nominal Join-3. Rust reconstructs each conclusion
  and requires chronological same-context sources before emitting a trace.
  Lean independently checks the two-premise Resolution or three-premise Join-3
  step against the decoded production arena and proves the accepted result.
  Pred-local and Pred-arrival insertions now retain the exact sender context
  and clause, edge label, transported payload, and ordered receiver-provider
  path. Rust independently reconstructs the sender substitution and each
  receiver resolution before emitting chronological cross-context evidence.
  Lean checks the same payload and provider path, proves sender validity under
  the sender core, applies the formal inter-context Pred-transfer theorem, and
  folds the receiver resolutions under the receiver core. Missing, future,
  cross-context, or structurally different sender/provider references reject.
  Ordinary runs do not allocate this provenance.
  Replace the remaining filtered-seed assumption with an executable local
  derivation. The producer starts from the exact indexed core assumption or
  empty-body ontology premise, resolves every statically empty head concept
  against its exact indexed direct-bottom clause, and records each reflexive
  inequality deletion. The existing Lean production-trace checker rechecks all
  source indexes and steps. Bare branch-decision insertions now reject at the
  live-state boundary: they are assumptions of the optional exhaustive split
  search, whose validity belongs to the later case-analysis routing certificate
  rather than to a single branch's local CB history.
  Promote the chronological insertion derivation from an optional diagnostic
  to the mandatory CB publication artifact. `KM_CB_CERT_BUNDLE` now contains
  the version-2 derivation document, including the production-bound global
  model, exact live state, and one checked evidence item for every insertion;
  `KM_CB_LEAN_CERT_CHECKER` is invoked on that complete document before stdout.
  The optional candidate path writes only an identical diagnostic copy.
  Bind terminal retained clauses directly to that checked chronological
  history. Live-state coverage now compares the decoded clause and context,
  not only compact arena ids, and Lean proves that every retained clause is
  context-valid by selecting its covered event and applying history soundness.
  This removes the local-only production trace as the semantic authority for
  inter-context arrivals and supplies the soundness premise needed by the
  integrated global closure and publication theorem.
  Add the first live CB taxonomy publication boundary. Every serialized
  positive `A ⊑ B` cell must name A's exact query context, whose core is checked
  to be exactly `A(x)`, and a retained `top → B(x)` clause. Lean obtains that
  clause's context validity from the certified chronological history and proves
  semantic subsumption for the exact source encoding. Unsatisfiable rows must
  likewise name A's exact query context and its retained empty clause; Lean
  proves that no source model can realize A. A native checker exposes both
  theorems. Exact public-payload binding and negative completeness evidence
  remain part of the integrated taxonomy layer.

- Add a bounds-checked executable CB Nom-allocation certificate. It records the
  complete grounded Hyper firing key and accepts only positive-width,
  consecutive, globally fresh and disjoint witness blocks with exact budget
  accounting and no truncation. This is the operational allocation premise for
  the finite-family Nom soundness theorem. The compositional capstone supplies
  simultaneous witnesses for every width-aligned firing obligation. The clause
  theorem proves these witnesses satisfy KM's exact residual head plus fresh
  equality disjunction. A constructive model-extension theorem interprets one
  consecutive block and proves every source clause below the block boundary
  remains valid. Each block now carries its body, residual head, and emitted
  clause; executable checking requires the exact complete equality disjunction
  and rejects an omitted block member. Prove that validity of the indexed
  counting premise, truth of all selected body matches, and exhaustive
  classification of its true head literals imply the exact escape obligation
  consumed by the Nom covering theorem. Concrete tuple-assignment and
  provider/head decoding remain unfinished. Each firing now indexes the
  verified normalized ontology, and
  decoding checks its duplicated source body/head against that exact premise.
  Lean transports source validity across the checked equivalence; forged source
  indexes are rejected.

- Add an exact source-indexed Skolem encoding from normalized ALC clauses to
  the nested-term first-order clauses consumed by CB certificates.
- Prove both model directions for the encoding. Any encoded term model
  restricts to an ALC model, while any nonempty ALC model extends to an encoded
  term model by choosing witnesses for existential-right clauses.
- Prove that atomic subsumption in the encoded CB semantics is equivalent to
  ALC good-type semantics, and construct a finite canonical countermodel for
  every failed encoded ALC subsumption.
- Extend the exact source-to-term bridge through role inclusions, inverse-role
  bridges, functionality, nominals, and arbitrary qualified at-most
  restrictions. Prove both atomic-subsumption and nonempty-domain
  satisfiability equivalence for this equational source language.
- Add arbitrary finite role chains to the same exact model bridge. Prove that
  their nested-term clauses are equivalent to path semantics, preserve and
  reflect subsumption and satisfiability when combined with the equational
  source, and that `R ∘ R ⊑ R` is exactly role transitivity.
- Add a typed, bounds-checked source wire for the normalized CB constructors and
  require exact equality between its verified encoding and the clause stream
  consumed by certificate checking.
- Add the joint source-taxonomy publication boundary. It rejects mismatched
  symbol tables or clause streams and proves that every checked matrix bit is
  exactly the semantic answer for the typed source ontology. Retain coordinate
  bounds in decoded taxonomy cells and finite countermodels so numeric queries
  cannot escape the source symbol table at the theorem boundary.
- Add a multi-core production-context trace checker and bounds-checked run wire.
  It binds every context to the exact typed source, checks the complete retained
  trace, proves all retained clauses under the context core, and requires every
  discarded clause to have a retained syntactic strengthening witness. This is
  the local sound-step and redundancy foundation; production rule coverage,
  closure, fairness, and Rust emission remain unreleased obligations.
- Add checked production steps for equality Factor and reflexive-inequality
  elimination, including semantic soundness proofs and rejection of a
  degenerate Factor witness. Record a rule-by-rule Rust-to-Lean coverage audit
  so the remaining Join-3, Nom, inter-context, and terminal obligations stay
  explicit.
- Add an exact executable production Join-3 step. The checker validates all
  three antecedent clauses, the canonical bridge equality, the source and
  consumer literals, the `x ↦ term` instance, and the complete conclusion.
  Prove the rule sound and reject a forged ground instance in a kernel-evaluated
  test. Rust evidence emission remains a separate production binding.
- Prove the semantic sender transformation used by ordinary Pred and nominal
  r-Pred: edge substitution plus the appended sender core converts contextual
  clause validity into ordinary payload validity. Also prove the exact
  hypothesis installed by Succ/r-Succ universally valid. Add an executable
  inter-context checker that binds each sender context and retained clause,
  records the exact destination context, checks its substitution, and requires
  the payload to equal that transfer modulo production sort/dedup semantics.
  Extend it through receiver arrival: require the transfer's exact destination,
  check every retained provider and discharged literal, reconstruct the exact
  resolution fold, and prove its result valid under the receiver core. Export
  the checked destination equality from the public soundness theorem. Reject
  forged providers and results. Edge eligibility and complete delivery remain
  production obligations.
- Prove the semantic antichain capstone for Pred arrivals: when every raw
  Cartesian result has a retained syntactic strengthening, receiver-core
  validity of the retained results covers every pruned result. Executable
  enumeration still has to establish that finite coverage premise.
- Add exact finite provider enumeration for Pred. Provider postings are
  recomputed from every retained receiver head, the Cartesian product is
  executable, and an iff theorem proves its members choose exactly one provider
  from every complete dimension. Ground remainders and generated-result
  disposition remain to be joined to the inter-context wire.
- Add the production ground-remainder planner and prove every accepted plan
  classifies each payload body literal as a complete nonempty provider
  dimension or a provider-free ground remainder. Reject a non-ground literal
  with no provider instead of silently treating it as residual.
- Add an executable exhaustive Pred-coverage document. For each
  transfer/receiver pair it recomputes every Cartesian selection, rejects an
  omitted or forged signature, reconstructs the raw resolution fold, and
  requires an accepted same-pair arrival that strengthens it. Prove every such
  raw result valid under the receiver core. Require the receiver to equal the
  transfer's recorded destination and require exactly one ordered coverage
  record for every accepted transfer, preventing whole-transfer omission or
  duplication. Test omitted selections, provider forgery, invalid strengthening
  indexes, and duplicated transfer coverage.
- Add an independent ordinary-Pred send enumerator over typed terminal
  snapshots. It checks the production-compatible head fragment and complete
  edge-body coverage for every retained-clause/edge pair. Prove membership is
  equivalent to bounded indexes plus production eligibility, so the finite
  enumeration omits and invents no eligible pair. Binding the snapshot and
  emitted transfer list to final Rust state remains unreleased work.
- Add a bounds-checked ordinary-Pred send-coverage document and standalone
  checker. It recomputes every non-ground sender's exact eligible signatures,
  including destination and backward substitution, requires all non-ground
  senders exactly once, and partitions all non-ground transfers exactly once
  in order. Reject omitted transfers and forged pushed-edge evidence. Terminal
  Rust snapshot binding and nominal r-Pred eligibility remain open.
- Add exact finite enumeration for the x-free nominal r-Pred sender path. It
  checks multi-edge body discharge per receiving source, announcement of every
  non-fresh individual, and the unique first minimum-labelled representative
  edge, then proves list membership equivalent to those production conditions.
  Add the x-containing per-edge branch with complete body coverage and
  individual announcement, and compose both mutually exclusive branches in
  the production clause-major order with an exact membership theorem.
- Separate source and runtime individual bounds in production traces. Require
  the runtime table to extend the source table, preserve all other symbol
  bounds, and decode contexts, substitutions, transfers, and arrivals against
  it. This makes fresh Nom constants representable while rejecting truncated
  runtime tables.
- Compose both root r-Pred branches with the executable send-coverage
  document. Require one snapshot for the designated ground context, decode its
  individual-labelled edges, recompute exact root backward substitutions, and
  partition every ground-context transfer. Ordinary and root partitions now
  cover the complete transfer list by sender class.
- Tighten Nom allocation to require the runtime individual count to equal the
  source count plus the exact allocated width, rejecting invented trailing
  identifiers. Bind each runtime table extension in Pred evidence to a checked
  allocation with identical source bounds, encoded ontology, and runtime count.
- Separate the unique nominal-ground designation from the calculus `root`
  flag in production context evidence. Query and top contexts are also roots in
  KM, so identifying the ground context from that flag was invalid. The schema
  now requires exactly the dedicated marker and proves that its context is a
  root.
- Add executable CB terminal-state evidence. Acceptance requires empty global
  and local work queues, no message or Nom truncation, every context exactly
  once, cleared dirty flags, complete Pred/Succ/r-Succ high-water marks,
  complete r-Succ successor-pair scans, and predecessor edge watermarks equal
  to the exact pushed-set lengths from Pred sender evidence.
- Add exact local-resolution closure evidence for every terminal production
  context. Lean independently enumerates every ordered retained-clause pair and
  every literal shared by the positive head and negative body, then requires a
  retained clause that syntactically strengthens each resolvent. Exact ordered
  signature comparison rejects omitted, duplicated, and invented candidates.
  A standalone checker and non-vacuous fixture exercise all four pairings of a
  mutually resolvable retained pair. Hyper, equality, Factor, Join-3, Succ, and
  production emission remain separate closure obligations.
- Add exact local Factor closure and terminal head-normalization evidence. Lean
  reproduces the ordered distinct-pair scan over equalities with a shared left
  side, applies reflexive equality/inequality and equality-complement filtering,
  and requires a retained strengthening for every non-tautological result. Prove
  both the filtering step and each accepted generated Factor candidate
  semantically sound. The nested certificate first rechecks terminal and local
  resolution closure. Non-vacuous tests reject omitted Factor candidates,
  retained reflexive inequalities, and equality-complement heads. Binding the
  special `owl:Nothing` literal filter remains part of source-to-Rust refinement
  rather than being trusted by this checker.
- Add a proof-carrying finite term-order boundary for the upcoming Eq closure.
  It independently collects every direct term in the verified source and all
  terminal retained contexts, then accepts only a duplicate-free permutation
  of exactly that universe. Lean proves rank bounds and rank injectivity on the
  complete production universe. Omission and duplication tests fail in the
  executable checker. This does not yet claim Eq closure or superposition
  completeness; those are the next layer built on this checked order.
- Extend the proof-carrying order through the exact finite production literal
  universe. Lean rejects omitted, invented, or duplicate literals and computes
  maximal head positions directly from the checked low-to-high permutation.
  An iff theorem exposes bounded index, literal identity, and domination of
  every other head literal. Runtime maximality masks are not trusted. Eq/Hyper
  candidate closure and the admissible-order completeness theorem remain open.
- Specify the exact direct-position rewrite performed by KM's Eq rule and prove
  that it preserves literal truth under the selected equality. Independently
  enumerate the terminal union of both production Eq scans from checked head
  maxima, including their equality and inequality suppression cases, with an
  exact membership theorem. Retained closure and the ordered-completeness
  connection remain part of the unreleased CB layer.
- Add the nested executable Eq-closure document and standalone checker. Lean
  reconstructs every indexed provider/target pair, maxima, direct rewrite,
  production suppression condition, normalized conclusion, and retained
  strengthening, then compares the complete generated list with independent
  enumeration. Prove each normalized candidate from validity of its retained
  premises. Rust emission and ordered-calculus completeness remain open.
- Strengthen the finite term-order certificate with executable admissibility
  conditions. Include every nested proper subterm in the production universe,
  require proper subterms to be smaller, and require unary contexts to preserve
  strict order whenever both applications occur. Prove these conditions,
  production-term trichotomy, and well-foundedness. The corresponding model
  theorem remains part of the unreleased CB certification layer.
- Expose the complete nested production closure on the public CB certification
  surface. `CBGlobalProductionClosure` uses exact context-index coverage to
  quantify over every production context and yields retained-strengthening
  closure for local Resolution, Factor, Eq, Hyper, Join-3, Succ, and r-Succ.
  The theorem reuses the global decoder's source, context-snapshot, runtime-
  bound, and order identity checks and has no `sorryAx`. Live emission of the
  complete nested document and deriving its model branch directly from that
  closure remain open.
- Strengthen the finite grounding completeness theorem with an explicit
  nonempty quotient-domain witness. Compose it with the global model document,
  typed source binding, and injective production Skolem allocation. A
  clash-free blocked saturation now yields a nonempty `TModel` of the exact
  production clause list from the same globally closed run, exposed as
  `certifiedCBClashFreeGlobalProductionModel` without `sorryAx`.
- Bridge production ground clauses to the propositional equality clauses used
  by the existing congruence-quotient completeness construction. Translate
  disequalities with the correct body/head polarity and prove exact
  satisfaction, whole-set model, and unsatisfiability equivalences. Production
  grounding and saturation refinement remain open.
- Extend finite equality grounding and the congruence-quotient completeness
  theorem through arbitrary role chains. Ground every finite path assignment,
  prove the quotient model satisfies each chain, and derive model existence for
  the complete typed CB source when its combined grounding is clash-free.
- Separate source individual names from the finite blocked grounding carrier.
  Prove semantic preservation under a name embedding and transport the quotient
  model back to the original source signature. Include every declared source
  constant in the checked production term universe, including unused names.
- Add an executable finite blocked-carrier certificate. Derive exact source-name
  embeddings from checked constant ranks and require a total bounded row-major
  existential-witness table. Prove every table coordinate is in range and every
  name embedding retrieves its original source constant.
- Add canonical executable numbering for every finite blocked ground atom and
  prove exact model transport through clause and clause-set encoding. Compose
  the checked source, carrier, name map, and witness table with the generic
  saturation checker. Exact premise equality plus a terminal set without the
  empty clause now yields a model of the original typed source, including role
  chains, through the congruence quotient.
- Lift the Nom covering theorem from one firing to a finite family with
  disjoint fresh-name blocks. Prove by a finite Boolean counterexample that
  independent one-firing witnesses cannot generally share one block. This
  isolates the exact remaining obligation in KM's cross-firing nominal-label
  interning. Prove that shared-name firings restrict one predecessor predicate
  with a common checked cover, and derive shared-block soundness from that
  invariant. Change KM to the certified alternative: allocate one stable,
  disjoint block per exact grounded Hyper firing. Exact replays reuse their
  block for termination; unrelated firings cannot share witnesses; budget or
  term-range exhaustion rejects the complete block and marks the run incomplete.
- Keep this as an unreleased CB proof milestone. A CB certification release
  still requires production-state refinement, the remaining SROIQ features,
  mandatory fail-closed checking, and one complete release gate.

## [0.3.206] – 2026-08-23

### Complete the production ELC certification layer

- Add one source-level ELC publication capstone covering inconsistency,
  ID-level taxonomy, and named taxonomy soundness and completeness. The same
  theorem now covers pure EL and direct/witness/residual-partitioned inputs.
- Use the partitioned source-normalization checker uniformly, treating pure EL
  as the empty-witness, empty-residual case. This removes the former artificial
  hypothesis that excluded pure production runs from the source-level theorem.
- Require duplicate-free public symbol tables at the executable decoder and
  reject forged name aliasing before publication.
- Add `KM_ELC_LEAN_REQUIRED=1` as an explicit fail-closed production boundary.
  Missing or rejecting checkers suppress all ELC output; accepted output is
  materialized directly from the checked named relation.
- Decline the positive-ABox rewrite under the ELC Lean boundary because its
  preceding identity rewrite is not part of the ELC source theorem. Native-ABox
  publication remains covered by the certified HT layer.
- Add a dedicated ELC release gate. It builds the full Lean development and
  native checker, rejects `sorryAx`, audits the capstone axioms, runs pure and
  residual certificate tampering tests, and exercises missing, rejecting, and
  accepting production checkers.

## [0.3.205] – 2026-08-23

### Consolidate certification documentation

- Replace the incremental proof diary in the project README with the current
  user interface, version-bound benchmark evidence, the exact exported HT
  certification boundary, its trusted-base qualification, and the unfinished
  ELC, CB, and routing obligations.
- Reserve certification releases for complete layers: HT, ELC, CB, routing,
  and the final integrated certification. Intermediate proof steps remain
  ordinary commits instead of separate releases.
- Replace the conditional HT publication capstones with an executable tagged
  dispatcher that checks production input, retained runs, and published output
  together for every certified HT family.

### Strengthen the certified HT blocking boundary

- Replace the fragmented abstract HT publication boundary with one executable,
  tagged Lean dispatcher for global decisions and complete taxonomies. Its four
  branches are ordinary, cardinality, native ABox, and native-ABox cardinality;
  each branch reruns the matching source normalization, retained production
  run or run matrix, and exact payload-binding checker. Production Rust now
  requires this dispatcher after its branch-specific checker and fails closed
  if it is absent. The public certification surface no longer needs an
  abstract production route or computed-outcome classifier to validate an
  executable publication.
- Audit the production entrypoints and add a four-family rejection regression.
  Ordinary, cardinality, native-ABox, and native-ABox-cardinality workers now
  all fail without publishing output when only the executable dispatcher
  rejects their otherwise accepted evidence. Raw `Ht` certificate constructors
  remain evidence-building APIs; `tableau_cli` publication is the certified
  boundary and cannot bypass the dispatcher.
- Bind native-ABox global and taxonomy publications to the exact retained
  production runs that generated them. Four executable Lean checkers cover
  ordinary and cardinality global decisions and complete taxonomy matrices.
  Each checker validates direct, mixed, or bundled source semantics, reruns the
  complete production-run checker, and requires exact equality between the
  source-derived terminal payload and the retained run or run matrix. KM now
  retains those runs through publication and fails closed if the corresponding
  source-bound checker is absent. Cross-language tests cover all six source and
  cardinality combinations and reject a detached taxonomy terminal.
- Add an executable cross-budget ordinary-frontier trace. Lean checks every
  combined state/address document at its exact `8 * 2^budget` schedule and
  proves that all rounds retain one ontology and finite vocabulary. Production
  Rust now preserves and checks this history across every ordinary global,
  refutation, taxonomy, equality-aware, and native-ABox iterative-deepening
  loop. Certified execution requires the trace checker and fails closed if a
  round is stale, skipped, reordered, or belongs to another problem. A real
  eight-node frontier passes at round zero and is rejected if replayed at the
  successor position.
- Add parallel cross-budget traces for single-root cardinality and multi-root
  native-ABox cardinality searches. Their Lean checkers enforce the exact
  doubling schedule while fixing concept, role, cardinality-definition,
  maximum-width, and, for native ABoxes, root-count dimensions. All five
  production cardinality loops retain and check the complete history; certified
  execution fails closed if the appropriate trace checker is unavailable.
  Cross-language regressions accept genuine initial single- and multi-root
  frontiers and reject either frontier when replayed at the next round.
- Bind ordinary finite, regular, and equality SAT terminals to their full
  preceding frontier trace in one executable Lean run checker. Lean requires
  exactly one terminal variant, reruns its full provenance checker, derives the
  terminal cap as `8 * 2^(start + frontier count)`, checks that the terminal
  state fits that cap, and matches its ontology and finite signature to the
  final frontier. Production SAT publication now requires this combined check.
  A real finite terminal is accepted with its genuine preceding frontier and
  rejected when that frontier's ontology is replaced.
- Strengthen every single-root and native-ABox cardinality frontier from an
  unscoped address map to a state-bound refinement document. The Lean decoder
  now checks the exact bounded distinct-equality state, active-node frontier,
  expanded minimum sites, ontology, cardinality definitions, and variable
  signature together with address injectivity. Doubling traces require this
  full logical problem to remain identical across retries. Production emits
  the new evidence directly; regressions accept a genuine two-budget history
  and reject a successor whose ontology was replaced.
- Bind first-class single-root cardinality SAT and UNSAT terminals to their
  full state-bearing retry histories. The executable Lean run checker validates
  the production-global terminal, derives its budget cap from the retry count,
  matches the ontology, definitions, and complete finite signature to the last
  frontier, and derives the terminal's model-theoretic semantics. KM now emits
  the exact closing tree and root state returned by the traced UNSAT search;
  it no longer launches a second cardinality search to construct that terminal.
- Bind joint native-ABox cardinality SAT and UNSAT terminals to their complete
  rooted, state-bearing retry histories. Lean checks the fixed root count,
  ontology, definitions, finite signature, derived terminal budget, and the
  model-theoretic validity of the accepted terminal. KM composes native-ABox
  UNSAT evidence from the exact closing tree returned by the traced search,
  avoiding a second search whose result could diverge from the recorded run.
- Bind joint native-ABox non-cardinality SAT and UNSAT terminals to their
  complete ordinary retry histories. Lean checks the fixed root count,
  ontology, finite signature, derived terminal budget, and model-theoretic
  validity. KM now composes the UNSAT publication from the exact equality
  state and closing tree returned by that run instead of starting another
  refutation search.
- Bind non-cardinality native-ABox taxonomy countermodels and refutations to
  their complete ordinary retry histories. Lean checks the exact query
  literals against the final frontier in addition to root count, ontology,
  finite signature, terminal budget, and model-theoretic validity. KM now
  publishes the equality state and closing tree returned by the deciding
  taxonomy run instead of rerunning the query search.
- Bind native-ABox cardinality taxonomy countermodels and refutations to their
  complete rooted, state-bearing cardinality retry histories. Lean checks the
  exact query literals against the final frontier together with root count,
  ontology, cardinality definitions, finite signature, maximum cardinality
  width, derived terminal budget, and model-theoretic validity. KM now
  publishes the exact equality state, closing tree, and depth returned by the
  deciding taxonomy run instead of launching a second refutation search.
- Compose all native-ABox cardinality taxonomy runs into one executable Lean
  run-matrix artifact. Lean derives the terminal taxonomy matrix from those
  runs, checks its complete concept and ordered-pair shape, exact query
  coordinates, shared ABox/ontology/cardinality problem, and every full run,
  then exposes the matrix semantics. Certified publication fails closed if
  this combined checker is absent or rejects the run-derived matrix.
- Compose the ordinary native-ABox taxonomy into the same single-artifact
  boundary. The terminal concept and ordered-pair matrix is now derived in
  Lean from the complete rooted ordinary runs, with matrix shape, exact query
  coordinates, shared ABox/ontology problem, and every production history
  checked together before publication.
- Bind every ontology-only cardinality taxonomy cell to the exact production
  run that decided it. KM retains every state-bearing retry frontier and now
  serializes the actual closing state, refutation tree, and depth instead of
  rerunning closed queries. Lean checks SAT and UNSAT terminals, the derived
  budget, query literals, ontology, definitions, finite signature, and final
  frontier identity. A run-derived matrix checker then verifies complete
  concept and ordered-pair coverage, exact coordinates, one shared problem,
  and every full run before exposing the complete taxonomy semantics.
- Bind every ontology-only ordinary taxonomy cell to the exact production run
  that decided it, including equality-free, regular, equality-aware, and
  anchored terminals. Closed cells now serialize the actual root state and
  refutation tree instead of rerunning the query. Lean derives the complete
  taxonomy from the retained runs and checks every query coordinate, shared
  ontology and vocabulary, retry frontier, terminal budget, and semantic
  result in one matrix artifact.
- Bind equality-free, regular equality-free, and equality-aware global UNSAT
  terminals to their complete ordinary retry histories. Lean separately checks
  the UNSAT evidence tag, the complete semantic certificate, the derived search
  budget, and problem identity across the final frontier. KM now serializes the
  exact closing tree and equality root state returned by each production run;
  these paths no longer rerun refutation search before publication.
- Add a native equality-free production-history checker parallel to the
  equality-aware checker. It proves that every exhausted Cartesian assignment
  round is accepted, the first rerun starts with an empty forbidden set, and
  each successor forbids exactly the preceding set union its complete learned
  option-pair set while retaining the same ontology and dimensions.
- Route global regular decisions and equality-free taxonomy cells through the
  checked history, reset it only when a checked frontier doubles the node
  budget, and require the trace checker at the top-level HT certification
  boundary. A stale rerun that fails to learn the prior union is rejected.

- Add a combined finite-production terminal wire and native Lean checker. It
  reconstructs the exact finite fold materialization from the blocked table
  and selected Cartesian assignment, requires the published finite certificate
  to have the same ontology and extensionally identical completion state, and
  reruns the complete finite semantic checker. The comparison intentionally
  ignores fact order and duplicates because HT states use membership semantics.
- Require both global and equality-free taxonomy finite-SAT publication to pass
  this provenance checker before their existing result checkers. Missing
  checker configuration fails closed. Regression coverage accepts the genuine
  cyclic fold and rejects a certificate with forged materialized edges.
- Include finite, regular, and equality production-terminal checkers in the
  top-level HT certification boundary and release gate, closing a configuration
  path that previously recognized only blocker-table and trace checkers.

- Tighten the final hypertableau global-decision boundary so every route now
  consumes its concrete finite-search family and derives the runtime in Lean.
  Regular and equality-aware family records join the cardinality and
  native-ABox families. An arbitrary evidence-shaped runtime can no longer be
  passed directly to the global route theorem; remaining producer obligations
  are visible as route-specific construction fields.
- Remove the regular route's caller-supplied fold-free result. When a blocked
  terminal has no unwitnessed sources, Lean reconstructs its exact finite
  state, proves the production SAT checker accepts it, and constructs the
  conclusive finite-model result itself.
- Construct and check the ordinary finite-model candidate for every regular
  blocker assignment inside Lean. The generic settled-search runtime now
  preserves the exact blocked leaf in its candidate interface. Only the
  regular-unravelling fallback remains a producer obligation after the finite
  fold checker rejects, matching KM's actual finite-first execution order.
- Restrict that regular fallback to a checker-accepted
  `FiniteRegularCertificate` for the exact ontology. The fallback can no
  longer return an unrelated refutation, frontier, or detached result; Lean
  constructs the sole permitted `regularSat` outcome from the checked package.
- Connect regular fallback evidence to the untrusted JSON boundary. The new
  typed decoder fixes the concept, role, and variable vocabulary, enforces the
  current doubling node budget and exact ontology, reruns the regular semantic
  checker, and returns the capstone fallback package only after all checks pass.
- Reconstruct equality fold certificates directly from decoded production
  assignments and prove that equality-only assignment acceptance is exactly
  the fold check used by finite equality terminals. A checker-accepted wire
  assignment now constructs `HasCheckedEqFoldModel` for the decoded ontology.
- Strengthen equality terminal evidence with exact state provenance. A terminal
  candidate must now prove that its fold certificate's base state is the
  terminal state being classified, in addition to exact ontology identity and
  checker acceptance; an unrelated checked model can no longer discharge the
  finite-search terminal field.
- Construct that terminal evidence directly from a decoded equality production
  table and a checker-accepted Cartesian assignment. The constructor reuses the
  decoded table's exact base certificate, making both terminal-state and
  ontology provenance definitional rather than producer assertions.
- Add a dedicated equality-production terminal wire and native Lean checker.
  It carries the exact blocked-state table and accepted Cartesian assignment,
  reconstructs the table's computed options, requires the assignment to belong
  to that product, and rechecks the materialized equality fold. A separately
  checked final SAT state is no longer sufficient terminal provenance.
- Connect acceptance of that executable terminal wire directly to the exact
  `CheckedEqualityTerminalCandidate` consumed by production search. The bridge
  carries the decoded dimensions, ontology, base state, accepted assignment,
  and fold-check result without an additional producer premise.
- Require Rust equality-SAT publication to pass the new terminal-provenance
  checker before consulting the existing materialized-model checker. Missing
  checker configuration or a terminal document whose assignment is not in the
  reconstructed Cartesian product now fails closed.
- Exercise both sides of the Rust boundary: a genuine cyclic equality terminal
  passes the native checker, while an out-of-range forged assignment is
  rejected before SAT publication.
- Tie ontology-only cardinality SAT terminals to the exact reached search leaf.
  `stopResult` can no longer return an arbitrary checked model of the same
  ontology; its certificate state must equal the leaf's equality state before
  it can be converted to the existing semantic model witness.
- Apply exact-leaf provenance to native-ABox cardinality SAT terminals as well.
  The candidate retains the named-root map, seed, separated-apart, proxy
  singleton, negative-role, ontology, and cardinality checks, and additionally
  proves that its distinct equality state is the reached production leaf.
- Construct both cardinality terminal candidates from checked production
  runtime fields. The decoded finite certificate is also the certificate used
  by `toConfig`, so equality with the reached logical state is definitional;
  producers retain only the independent semantic and ABox checker obligations.
- Tie regular-unravelling fallback certificates to the exact blocked leaf.
  The candidate now carries equality between its finite regular state and the
  leaf state, and every regular fallback callback is dependently indexed by
  that leaf. A regular model checked for another completion can no longer be
  reused at this terminal.
- Add an executable, extensional comparison between regular-certificate state
  and blocked finite state. The comparison ignores list order and duplicates,
  matching the membership semantics of hypertableau states, and proves exact
  equality of labels, edges, and existential obligations on acceptance.
- Remove the theorem-producing state-match callback from regular fallback wire
  decoding. The decoder now receives the concrete blocked-state certificate,
  executes the extensional comparison itself, and fails closed on any mismatch.
- Reconstruct the regular redirect function from the exact simultaneous fold
  assignment and check it extensionally over every finite node. Acceptance
  proves that the unravelling certificate uses precisely the search-selected
  redirect, including identity on sources absent from the assignment.
- Add a combined regular-production terminal wire and native checker. It joins
  the exact blocked table, selected Cartesian assignment, and regular model;
  acceptance proves blocker-table validity, assignment membership, state,
  redirect and ontology identity, and semantic certificate validity.
- Connect combined-terminal acceptance directly to the assignment-indexed
  regular fallback type consumed by exhaustive production search. The bridge
  introduces no separate provenance or semantic premise.
- Require regular SAT publication in both global and taxonomy search to pass
  this terminal checker before the existing model checker. Cross-language
  regression coverage accepts the genuine cyclic redirect and rejects an
  identity redirect forged for the same blocked state and assignment.
- Construct native-ABox cardinality search from the certified cardinality core
  while retaining exact named-individual initialization. Positive results now
  carry seeded roots, separated inequalities, singleton proxies, and negative
  roles; closure reuses the quotient-closed tree completeness theorem; and
  every remaining stop carries a root-tagged frontier address.
- Prove completeness of the quotient-closed cardinality refutation checker:
  every finite production closure, including equality-apart clashes, maximum
  merge branches, and minimum witness expansion, now constructs an accepted
  checked tree. Build evidence-carrying fixed-budget and cross-budget
  cardinality runtimes directly from the production control search.
- Connect the well-founded equality-aware finite search to evidence-carrying
  production results. Root closure constructs a canonical checked equality
  refutation, blocked terminals materialize only independently accepted folds,
  and node exhaustion retains an injective address frontier. The equality
  cross-budget capstone now constructs its runtime family from this search.
- Construct the complete regular fixed-budget runtime from exhaustive finite
  search and carry dependent construction evidence through accepted fold
  assignments and fold-free exhaustion. The cross-budget capstone now builds
  these nested runtimes from concrete search data instead of assuming an
  abstract runtime family.
- Make the accepted result type of every assignment-production runtime carry
  its checked outcome together with regular, equality, cardinality, or native
  ABox construction evidence. The current global route no longer accepts a
  separate per-budget classifier that could describe a runtime result after
  the fact; evidence now survives both finite learning loops by construction.
- Preserve the canonical rooted-address witness across exhaustive regular
  search settlement and translate every early closure or frontier directly
  into `RegularBudgetOutcomeConstruction`. A genuine blocked-open leaf remains
  visibly separate for the finite fold-assignment layer, instead of erasing
  the distinction behind an abstract fixed-budget classifier.
- Prove completeness of the equality-free rooted-address frontier serializer.
  Any injective complete address map now generates a canonical versioned wire
  document whose ordinary and scheduled checks succeed at the exact doubling
  budget. This removes producer-supplied checker acceptance from frontier
  construction.
- Connect exhaustive finite production search directly to checked regular
  outcomes. An empty-root closure constructs its finite refutation certificate;
  a frontier carrying the rooted-address refinement constructs its checked wire
  outcome; and only a blocked-open terminal enters fold learning. The remaining
  frontier obligation is the substantive correspondence between KM's creation
  metadata and `State.RootedAddressRefines`, not serialization correctness.
- Add an executable finite-state rooted-address refinement checker and prove
  both acceptance soundness and checker completeness. It checks address
  injectivity, the finite blocking-depth bound, and every occupied canonical
  existential slot against the exact edge and filler facts. Regular production
  settlement now consumes this Boolean check instead of trusting a semantic
  `RootedAddressRefines` premise.
- Add the combined state/address wire format and dedicated
  `ht-address-refinement-check` executable. Rust now snapshots each ordinary
  frontier's labels, edges, obligations, and rooted addresses and sends the
  combined untrusted document to Lean. The HT gate uses this checker in place
  of the address-only checker. Cross-language tests confirm acceptance of a
  valid cyclic frontier and rejection of duplicate addresses and of a state
  missing the role edge required by an occupied witness address.
- Prove completeness of the tagged cardinality-frontier serializer. Lean now
  encodes ordinary existential slots and minimum-definition child slots,
  proves decode/encode identity, constructs the canonical scheduled document,
  and derives both cardinality outcome and control-attempt frontiers from an
  injective tagged address map without a producer-supplied checker result.
- Construct equality-aware outcome and control frontiers from injective
  ordinary witness-address maps using the same canonical checked serializer;
  equality search no longer needs an independently asserted frontier-check
  result at this construction boundary.
- Replace the single-root cardinality frontier assumption for native ABoxes
  with a root-tagged address contract. Lean proves canonical encoding,
  scheduled-check completeness, extraction of the injective multi-root address
  map, and eventual rejection by the doubling schedule for every fixed finite
  root signature. Native-ABox search and production totality now carry the
  checked root count through every frontier round.
- Track the exact number of parentless query and named-individual roots in the
  Rust certificate search. KM serializes native cardinality addresses as
  `(root, path)` pairs, invokes a dedicated Lean checker, and fails closed when
  that checker is missing from a certified native-ABox run. A cross-language
  regression accepts three distinct empty-path roots and rejects a duplicated
  root/path pair. This fixes a completeness defect in which any named root
  after node zero was treated as malformed frontier metadata.
- Construct native-ABox frontier outcomes, scheduled control attempts, and
  fixed-budget control producers directly from injective root-tagged address
  maps. The production frontier predicate and its route-classification arm are
  now derived from those constructors instead of caller-supplied checker
  propositions.
- Replace the native-ABox arm's abstract computed-outcome classifier with a
  typed construction witness. Each frontier witness identifies the exact
  canonical rooted-address outcome that was produced; Lean derives the
  doubling classifier and source decision from that construction evidence.
- Apply the same typed outcome-construction boundary to regular, equality, and
  cardinality production routes. Every frontier arm now identifies the exact
  canonical outcome generated from its injective ordinary or tagged address
  map. The four assignment-production route families derive their scheduled
  frontier predicates and runtime decisions in Lean instead of storing an
  abstract conclusive/frontier classifier supplied by the caller.
- Add the concrete settled-search constructor missing between finite HT search
  and the two-level blocker runtime. A fixed-budget refutation or checked node
  frontier now terminates that outer attempt immediately; only a genuine
  blocked-open leaf enters simultaneous fold-assignment enumeration. The
  resulting runtime still proves accepted candidates conclusive and permits
  outer forbidden-pair growth only after exact assignment exhaustion.
- Construct that settlement from the exhaustive finite blocker-aware search
  itself. Lean now chooses among a semantic refutation, a typed blocked-open
  leaf, and a checked node frontier, packages the exact blocked state and
  predecessor provenance, and feeds it directly into both finite learning
  layers. Callers no longer provide a universal family of blocked terminals.
- Construct the production regular-UNSAT outcome from a semantic refutation at
  the empty global root. Lean serializes the exact root state, proves its lists
  empty, recursively constructs an accepted finite refutation tree, and
  returns KM's checked outcome without serializer or checker-success premises.
- Define a concrete, proof-indexed execution trace for KM's nested
  fixed-budget blocking loop. The trace records first-fresh simultaneous
  assignment selection, exact candidate acceptance or rejection, insertion of
  each rejected assignment, checked Cartesian exhaustion, and strict outer
  forbidden-pair expansion. This is the wire-decoder target that will replace
  the abstract terminating-producer premise at the production publication
  boundary; it uses no classically selected retry witness. Lean also proves
  that an expansion in this trace cannot originate from an accepted candidate:
  it necessarily follows complete Cartesian exhaustion and learns exactly the
  option-pair union exposed by that terminal state.
- Replace the selected fixed-budget settlement witness with terminating
  executable constructors for both finite learning layers. The inner
  constructor decreases the number of untried simultaneous assignments; the
  outer constructor decreases the number of unlearned blocker pairs. Add a
  bounded frontier executor that recursively constructs the exact checked
  doubling trace through any established conclusive budget.
- Extend the concrete trace through the checked frontier-doubling schedule.
  Its node universe is indexed by `Fin (8 * 2^budget)`, so every frontier step
  advances exactly one schedule index and a complete trace can end only in a
  conclusive checked outcome. Source-level publication theorems now consume
  such traces directly for regular, equality, cardinality, and native-ABox
  cardinality runs, independently of the abstract total-producer interface.
  Runtime-level publication wrappers now construct these traces themselves
  for all four production families through a proved conclusive budget and
  return the corresponding source semantics.
- Derive the conclusive budget internally for every production family. If all
  concrete runs were frontiers, their checked address injections would
  contradict the finite doubling bound. The regular, equality, cardinality,
  and native-ABox runtime theorems therefore require neither a caller-selected
  retry trace nor a caller-supplied terminal budget.
- Lift the concrete nested executor to production taxonomy cells. Lean now
  derives a conclusive budget for each positive or negative concept and
  subsumption query, constructs its full assignment, blocker-learning, and
  doubling trace, and eliminates the checked terminal into the cell decision.
  All four complete-assignment taxonomy route families now use this concrete
  interface: regular, cardinality, native ABox, and native-ABox cardinality.
- Route current global publication through the same concrete executor and add
  `HypertableauCertificationSurface` as the explicit production theorem
  surface. Its axiom audit covers exact global publication and all four exact
  taxonomy publication families; legacy producer lemmas are not exported as
  certification endpoints. The HT gate builds this surface explicitly.
- Remove the superseded retry-index scheduling and dimension fields from every
  current global and taxonomy route type. The certification surface now
  requires only source equivalence where applicable, the concrete nested
  runtime, and a checked classification of each outcome computed by that
  runtime. Legacy producer theorems remain outside the exported surface.
- Expand the HT release gate from a partial checker subset to all 29 HT
  executables declared by Lake. The gate now compares its checker inventory to
  the manifest and fails on drift, then builds and verifies every binary before
  running the cross-language publication tests.
- Add the executable equality-aware production-history wire and native checker.
  It rechecks every embedded equality/cardinality/native-ABox blocker document,
  requires an empty initial forbidden set, preserves exact source-problem
  metadata across reruns, and accepts each transition only when the next
  forbidden set equals the prior set union the exhausted option-pair set. A
  cross-language test accepts genuine evidence and rejects a duplicated stale
  rerun that learned nothing. Equality, cardinality, native-ABox, and taxonomy
  production searches now retain and check the complete history after every
  learned expansion. A checked node-budget increase resets both the forbidden
  set and its fixed-universe history before search resumes at the larger bound.
  Lean now reconstructs an inductive certificate for the complete accepted
  history, indexed by its expected forbidden set. This proves every rerun, not
  only the first one, starts from exactly the predecessor's forbidden set union
  its checked exhausted option pairs, beginning from the empty set.
- Construct the canonical finite SAT certificate directly from any decidable
  finite completion state and prove that decoding the certificate recovers
  exactly that state. If the concrete equality-free production terminal has no
  unwitnessed source, Lean derives witness completeness and checker acceptance
  without assuming that an external serializer preserved the state.
- Construct the complete equality-free outer learning runtime from the concrete
  terminal rebuilt at each forbidden-pair set. Lean proves that every exposed
  production blocker is fresh, accepted fold checks can only terminate, and
  assignment exhaustion either returns the fold-free result or expands by
  exactly the current blocker-pair union.
- Prove finite exhaustive correspondence for the concrete blocker-aware
  recursive successor selector, with the blocker recomputed at each state.
  Every fixed-budget production run now yields a refutation, an explicitly
  descended blocked terminal, or a node frontier. Fold-free terminals carry
  their accepted exact finite certificate immediately; only nonempty blocked
  terminals proceed to Cartesian fold learning.
- Define the executable finite production-blocking table that the Rust blocked
  leaf must expose. Its checker validates that every predecessor is strictly
  earlier, reconstructs each bounded ancestor chain, and recomputes the exact
  source-major blocker options from the finite state and forbidden-pair set.
  Acceptance proves both predecessor-forest order and complete option-table
  equality, including equality of the pair union used for outer expansion.
- Prove an explicitly computable implementation of the production-blocking
  reconstruction equivalent to the mathematical finite-set specification.
  The native `ht-production-blocking-check` decodes Rust's exact state,
  predecessor forest, forbidden pairs, and complete option table. Rust now
  retains that provenance in equality-free blocked leaves and requires checker
  acceptance before the regular decision route learns an exhausted option
  union. Cross-language tests accept the genuine table and reject a table with
  a blocker removed.
- Extend the production-blocking wire with every checker-rejected Cartesian
  fold assignment. Version 2 now accepts an expansion transition only when all
  exact options are nonempty and every assignment generated from them occurs
  in the rejected set. Lean derives `SourceExpansionControlled` for every
  emitted source, so forced witness expansion is justified by complete
  assignment rejection rather than by Rust loop control alone.
- Add the quotient-aware production-blocking wire used by equality,
  cardinality, native-ABox, and taxonomy search. Lean validates equality
  closure, reconstructs quotient-closed labels, obligations, edges, and full
  pairwise role signatures, recomputes the exact candidate table in each
  blocking mode, and checks complete Cartesian assignment exhaustion before
  KM may learn any blocker-pair union. All ten production learning loops are
  now checker-guarded. Equality and cardinality cross-language tests accept
  genuine runtime evidence and reject incomplete options or exhaustion.
  Accepted nonempty tables expose a pair absent from the prior forbidden set,
  proving that KM's exact pair-union update strictly grows the outer state.
- Validate the provenance of every rejected equality or cardinality blocker
  assignment on ontology-only and native-ABox production routes. Wire version 2 carries the
  exact cardinality definitions and markers needed to reconstruct each folded
  candidate. Native routes additionally carry the exact ABox, individual-root
  map, and apart relation. Lean replays the equality or cardinality quotient
  checker together with ABox seeding, distinctness, singleton-proxy, and
  negative-role checks before accepting outer learning. The semantic capstone
  constructs one joint ontology/ABox/cardinality model from every accepted
  native candidate. Cross-language tests accept genuine all-invalid products,
  reject a forged claim that a valid fold failed, and reject a forged ABox root
  map. This also fixes production blocker signature sizing for concepts that
  occur only in the native ABox.
- Preserve inactive bounded-domain nodes as roots when serializing equality
  predecessor forests. This removes a bound-versus-active-prefix panic exposed
  by the production checker and makes the finite-domain convention explicit.
- Reconstruct equality-free production blocker options from the concrete Lean
  state, parent relation, ancestor lists, and outer forbidden-pair set. Every
  listed source is proved unwitnessed, every option is a matching full pairwise
  ancestor, and blocked-terminal semantics derive option non-emptiness and
  fold-table totality.
- Make the Cartesian exhaustion continuation proof-indexed. It can run only
  with evidence that every assignment generated from the exact current option
  table belongs to the rejected set, eliminating unconstrained behavior on
  impossible exhaustion states.
- Add executable adapters for the remaining two-level control obligations:
  optional checker success can produce only a conclusive result, and every
  nonempty blocker table filtered against the outer blacklist exposes a fresh
  pair for exact expansion.
- Remove the single-direct-role-body restriction from the final fold-free
  regular outcome. A generated endpoint cover over a role-closed raw graph and
  identity redirect proves all cover edges raw, so the checker accepts the
  full guarded residual fragment.
- Lift the proved fold-free regular-checker completeness result into the actual
  checked equality-free round outcome. Under the concrete blocked-terminal and
  role-cover serializer invariants, KM's final empty-fold retry is necessarily
  a conclusive regular-SAT result instead of an unexplained no-growth failure.
- Replace the unified production-global proof boundary with a constructor-
  guarded complete-assignment route for regular, equality, cardinality, and
  native-ABox cardinality search. The capstone proves that every such route
  returns a source-level SAT or UNSAT theorem after finite assignment retries
  and checked frontier growth.
- Formalize Rust's source-major Cartesian blocker enumerator. Lean proves that
  exhausting every complete assignment places every available source/blocker
  pair in expansion control, while retaining assignment provenance and never
  treating a constituent pair as independently invalid. This justifies forced
  witness expansion only after the local blocker product is exhausted.
- Include pending existential obligations in ordinary and equality-quotient
  pairwise blocking signatures. Matching concept labels alone can fold nodes
  whose witness requirements differ, so KM now compares local obligations at
  both the blocked node and its parent. The proved finite signature bound and
  the executable frontier bound use the enlarged signature space.
- Prove that a blocked redirect preserves local concept and obligation facts
  when every selected fold preserves the complete local signature. This turns
  the runtime fold relation into the local invariant needed by regular-model
  certificate production.
- Prove the equality-free blocked-open producer theorem for residual clauses
  containing positive concept tests and at most one directed role edge, when
  that body role's endpoint cover is contained in the raw graph at redirected
  sources. Endpoint-cover groundings in this fragment pull back to the raw
  saturated completion state, so all cover roles no longer need the false
  premise that they already occur verbatim in the raw graph.
- Reject regular certificates outside that proved local fragment, including
  arbitrary multi-edge joins and any body-role cover edge absent from the raw
  redirected graph. Safe role-chain conclusions remain accepted when they
  satisfy that exact condition. Pairwise blocking does not preserve arbitrary
  joins, so unsafe cases now fail closed instead of relying on an invalid
  generalization.
- Learn exact complete fold assignments: at a fixed node budget, each failed
  simultaneous blocker assignment is attempted at most once. An individual
  fold pair remains available in other assignments. Lean composes this finite
  progress result with budget doubling without assuming that an unchecked fold
  is sound.
- Replace the equality-fold proof's role-free-body limitation with an exact
  executable conservativity check. Lean now proves that arbitrary residual
  bodies remain saturated whenever every closed role edge introduced by fold
  materialization was already present for each body role. The same refinement
  feeds cardinality-aware folds, with number restrictions checked on the final
  materialized quotient because copied edges can affect maximum bounds.
- Add a separately checked finite-model outcome to the regular HT decision
  envelope. A saturated blocked leaf is first tested as a finite materialized
  model by the ordinary Lean certificate checker. If that model is invalid,
  KM tries the regular-unravelling certificate; if blocking made that candidate
  invalid too, KM records the exact complete fold assignment and retries.
- Prove the finite-model outcome sound in the regular search semantics and
  carry it through normalized source transport and the unified production
  route. The runtime global-verdict extractor recognizes the new checked SAT
  form, while remaining fail-closed for ambiguous or query-only evidence.
- Apply the same finite-first search to equality-free taxonomy cells. Each
  concept or subsumption counterexample is checked as a finite model before KM
  attempts regular unravelling; rejection of either blocked candidate records
  its exact complete assignment and retries at the same node budget. Complete matrices
  continue to require the source-aware Lean taxonomy publication checker.
- Preserve exact blocker provenance in equality and cardinality open states,
  including native-ABox and taxonomy searches. If an independent Lean checker
  rejects a materialized quotient, KM rejects that complete assignment and
  tries the remaining Cartesian blocker assignments at the same budget. Only
  after exhausting them does it force witness expansion; a rejected fold-free
  candidate fails closed instead of repeating the same state at a doubled budget.
- Prove source-level learned-fold-plus-doubling theorems for equality,
  cardinality, and native-ABox searches. The unified production-global route
  now requires this two-level termination argument for every HT family, not
  only for equality-free regular search.
- Replace arbitrary retry histories with a constructor-guarded complete-
  assignment producer. Each attempt receives the exact rejected assignment
  set, and a rejection must expose a genuinely fresh assignment. Lean defines
  the retry recursion, derives strict growth and finite fixed-budget settlement,
  and proves complete taxonomy capstones for regular, equality, cardinality,
  native-ABox, and combined native-ABox-cardinality production routes.
- Strengthen that producer boundary so freshness alone is insufficient. Every
  rejected assignment now carries proof that it came from the source-major
  Cartesian product of the blocker options exposed by the current attempt.
  All four global-decision families and all four complete-taxonomy families use
  this generated-assignment interface, while retaining the finite-settlement
  and source-level decision theorems.
- Replace the remaining proof-supplied Cartesian producer at the production
  capstones with an executable runtime interface. Lean now computes the first
  generated assignment absent from the rejected set, proves that a selected
  assignment is generated and fresh, proves that `none` means exact product
  exhaustion, and invokes the forced-expansion continuation only in that case.
  Global and taxonomy routes consume these ordinary option, checker, and
  exhaustion functions directly.
- Model KM's second blocking-control layer explicitly. After the inner
  Cartesian assignment product settles, an exhausted state may rerun only by
  exposing a nonempty set containing at least one pair not already forbidden.
  Lean reduces these guarded expansion steps to strict finite-set growth and
  proves that the outer loop also terminates. All global and taxonomy HT
  capstones now require this two-level runtime, so a fold-free retry that adds
  no pair can no longer satisfy the completeness interface.
- Close exact publication for the current two-level routes. Lean now turns the
  global proof-carrying SAT/UNSAT verdict into one Boolean proved true exactly
  for source satisfiability and false exactly for source unsatisfiability. The
  four current taxonomy families likewise publish every concept and ordered
  subsumption cell with both positive and negative exactness, including
  cardinality and native-ABox semantics. These capstones are part of the
  default `ContextCalculus` build rather than detached declarations.
- Consolidate all ten Rust global and taxonomy assignment-exhaustion branches
  behind one transition matching the Lean outer-expansion constructor. The
  transition rejects an empty blocker family, inserts the full exposed pair
  set, and verifies strict growth before rerunning saturation. Repeating an
  exhausted product or reporting a blocked source without a blocker now fails
  at the common certification boundary instead of drifting by route.
- Derive nonempty blocker lists from a finite total fold relation instead of a
  free production assertion. Lean enumerates exactly the blockers related to
  each blocked source and proves every resulting option is nonempty. The outer
  runtime is also strengthened so accepted candidates can only be conclusive
  results, while an expansion can arise only after assignment exhaustion and
  must equal the complete pair union of that exhausted option list.

### Unify total production HT global decisions

- Put the regular, equality, cardinality, and native-ABox certificate searches
  behind one indexed Lean route type whose index is the exact source-level
  satisfiability proposition.
- Prove that every such route eventually returns either that proposition or
  its negation. Checked node-budget frontiers remain non-verdicts, including
  for the native-ABox route that was absent from the earlier unified theorem.
- Enforce the certification request before route dispatch. The rules-only
  consistency helper, Konclude bridge, and legacy tableau can no longer return
  an unchecked answer before or after the fast-HT Lean publication gate.
- Prove that a checked blocked regular model retaining the production query
  root is a countermodel for a rejected subsumption or a witness for concept
  satisfiability. This supplies the open-branch half of equality-free taxonomy
  completeness without treating a blocked finite graph as the model itself.
- Extend the mixed taxonomy wire with regular-unravelling cells, fixed shared
  vocabulary decoding, exact query-root checks, and ontology-permutation
  transport. Executable fixtures reject forged roots and omitted query labels.
- Make production KM emit regular countermodels for equality-free open taxonomy
  branches and widen their local signatures to the complete matrix signature.
  The real Rust-to-Lean matrix test now exercises and accepts this route.
- Repair the cardinality taxonomy decoder after exact-cardinality evidence was
  added to its shared certificate type. A clean checker rebuild now verifies
  the current structure instead of relying on a stale object file.
- Prove production taxonomy totality from the complete family of checked,
  iteratively deepened concept and ordered-subsumption searches. Checked
  frontiers remain non-verdicts, every positive and negative cell must
  terminate, and the resulting matrix is an exact `CompleteTaxonomyCertificate`.
- Extend production taxonomy totality to the two semantic families that cannot
  be reduced to an ordinary TBox matrix: first-class cardinality definitions
  and a complete native ABox, both separately and in combination. All four
  production families now terminate into their own exact complete taxonomy
  certificate, including checked negative cells.
- Prove exact publication-list theorems for ordinary cardinality, native-ABox,
  and combined native-ABox/cardinality taxonomies. Membership in each emitted
  unsatisfiable or subsumption list is equivalent to the corresponding joint
  semantic proposition; omission is backed by a checked countermodel.
- Connect the native-ABox wire polarity consumed by the Rust readout to Lean
  semantics. For both ordinary and cardinality-aware native matrices, a cell
  is marked positive exactly when its joint ABox/query problem is unsatisfiable.
- Lift that polarity theorem through every non-cardinality native source
  projection emitted by KM: direct clauses, mixed Skolem pairs, and bundled
  definers. The published bit now denotes the source query proposition rather
  than only the normalized target query.
- Prove the same source-level polarity equivalence for all three cardinality
  projection families, preserving the complete ABox, projected number
  restrictions, and query literals in one semantic statement.
- Replace lossy native taxonomy query decoding with exact decoding evidence.
  Every bounded query now carries a proof that its root, concept, subclass,
  and superclass coordinates are exactly those supplied by the wire. The old
  decoder is a projection of this stronger result, so accepted JSON and runtime
  behavior is unchanged while matrix-position proofs retain their indices.
- Strengthen complete native-ABox taxonomy matrices with proof-carrying
  row and column alignment. Every decoded concept cell is now tied to its
  declared concept, and every decoded subsumption cell to its declared
  subclass and superclass. Lean then carries the exact finite coordinates
  into each cell's semantic certificate; a full 3,440-job build confirms that
  all production source and cardinality routes respect the stronger boundary.
- Apply the same exact-coordinate boundary to native-ABox cardinality
  taxonomy decisions and matrices. Cardinality countermodels and finite
  refutations now retain their original wire coordinates, while complete
  matrices prove exact concept and ordered subsumption placement cell by cell.
- Carry exact taxonomy coordinates through direct and mixed native-ABox source
  projections. Both source decoders now return proof-aligned decisions, and
  their complete matrices prove that every source-semantic result occupies its
  declared concept or ordered subsumption cell. Countermodel and refutation
  branches retain the same coordinate evidence despite their different
  projection pipelines.
- Carry exact taxonomy coordinates through bundled native-ABox source
  projection. The evidence now survives embedded source-concept maps, bundle
  definers, role-inclusion paths, domain premises, and both model and
  refutation decoding. Complete bundle matrices certify each concept and
  ordered subsumption position explicitly.
- Carry exact taxonomy coordinates through the direct native-ABox cardinality
  source projection. The proof now binds projected number restrictions,
  complementary exact-cardinality pairs, source clauses, countermodels, and
  refutations to the declared concept and ordered subsumption cells.
- Carry exact taxonomy coordinates through the mixed native-ABox cardinality
  projection. Skolem-pair source semantics, projected number restrictions,
  complementary cardinality provenance, countermodels, and refutations now
  remain tied to their exact concept and ordered subsumption matrix cells.
- Carry exact taxonomy coordinates through the bundled native-ABox
  cardinality projection. The evidence spans embedded source concepts, bundle
  definers, role paths, domain premises, projected number restrictions,
  complementary-pair provenance, models, refutations, and every complete
  taxonomy matrix position.
- Compose exact source-taxonomy publication for all six production projection
  families. Every concept and ordered subsumption cell now carries both its
  exact matrix coordinates and an equivalence between the Boolean published by
  KM and source-level entailment, for direct, mixed, and bundled routes with
  and without cardinality.
- Close the total production-taxonomy publication endpoint for ordinary,
  cardinality, native-ABox, and combined native-ABox/cardinality searches.
  Every total route now constructs a complete Boolean taxonomy whose positive
  and negative cells are equivalent to their exact semantic propositions.
- Make every HT Lean checker interface enter the same fail-closed executable
  boundary. In particular, requesting a native-ABox matrix or source taxonomy
  checker alone can no longer fall through to unchecked HT publication. Require
  a global verdict checker for every non-ABox certified publication, and make
  each native taxonomy interface force complete matrix and source checking.
- Add a mandatory HT certification gate that builds the full Lean development,
  requires real checker executables, exercises all six Rust-to-Lean source
  taxonomy routes, and runs the publication and fail-closed integration suite.
- Correct the Lean mirror of the certified-input gate to match production
  native-ABox admission. Certified nominals are now accepted exactly when the
  checked native ABox represents them; unrepresented nominals still fail
  closed. The previous mirror incorrectly excluded every native-ABox input.
- Exhaustively compare the Rust certified-input admission function with that
  Lean predicate over all 128 combinations of projection loss, fences,
  inverse roles, number restrictions, role separation, nominals, and native
  ABox activation.
- Bind the global HT verdict and complete taxonomy to one source problem inside
  Lean. One joint document carries the source projection and native ABox once;
  the checker injects them into both the global evidence and every taxonomy
  cell before decoding. This covers direct, mixed Skolem-pair, and bundled
  projections, with and without cardinality. Production taxonomy publication
  now requires this joint checker in addition to all existing checks. The
  mandatory gate exercises all six routes and rejects independently forged
  source and ABox fields.
- Check every inconclusive production HT frontier in Lean before increasing
  its search bound. This covers ordinary, equality, cardinality, native-ABox,
  refutation, decision, and taxonomy searches. Checker rejection now reaches
  the caller as an error instead of being collapsed into an ordinary defer.
  This establishes the checked-frontier premise used by the total-route
  theorems; proving that every concrete blocked-open Rust candidate eventually
  serializes to an accepted terminal certificate remains the HT completion
  obligation.
- Make rejected equality-free blocker candidates drive finite search progress.
  Production now blacklists every rejected `(blocked, blocker)` fold and reruns
  at the same node budget, so it cannot resubmit the same invalid regular model
  after merely doubling the cap. Lean proves that fresh-fold learning terminates
  at each finite budget and composes those settled attempts with checked
  frontier doubling and source-model equivalence. The production-global regular
  route now requires this two-level learned-fold structure instead of an
  unexplained abstract sequence of round outcomes.

### Certify native-ABox cardinality taxonomies

- Define the joint semantics of one taxonomy query, the normalized ontology,
  first-class cardinality definitions, and the complete native ABox. Prove that
  checked finite quotient models witness positive cells and that closed
  distinct-cardinality trees refute negative cells from the exact combined
  ABox/query seed.
- Lift the cell theorem to complete named-concept and ordered-subsumption
  matrices, requiring exact query positions, unique named concepts, and one
  shared ABox, ontology, variable signature, and cardinality definition list.
- Add Rust production search and serialization for this joint route. Query root
  zero and named-individual roots one through N now participate in the same
  exhaustive cardinality-aware search; TBox-only evidence is never substituted.
- Compose the direct, mixed direct/Skolem-pair, and multi-filler bundle
  cardinality projections with every matrix cell and prove source-level
  SAT/UNSAT query semantics. The bundle theorem transports source clauses,
  bundle witnesses, the complete native ABox, projected cardinalities, and the
  exact query in one interpretation in both directions.
- Add dedicated normalized and format-dispatching source checker executables,
  publication gates, real SAT/UNSAT matrix tests, and rejection tests for
  forged bounds, missing Skolem pairs, inconsistent per-cell definitions, and
  forged bundle concept maps.

### Compose bundle source native-ABox taxonomy

- Prove both directions of query-preserving semantic transport across the
  finite multi-filler Skolem-bundle projection. The transported interpretation
  preserves the complete native ABox and the same query witness.
- Add a source-level SAT/UNSAT theorem for every bundle taxonomy cell and lift
  it to the complete named-concept and ordered-subsumption matrix.
- Require exact source round-tripping for each queried concept as well as every
  concept used by the ABox. This prevents generated bundle definers or forged
  source maps from justifying a source-level taxonomy answer.
- Extend the production Rust wrapper and native taxonomy checker with the
  bundle format. A real nonempty-bundle matrix passes the Lean checker, while a
  tampered query source map is rejected.

### Make the regular hypertableau model checker exact

- Prove that the executable endpoint-role cover scan accepts every finite
  `CoverClosed` witness, complementing its existing soundness theorem.
- Prove that the complete regular-model checker accepts every certificate
  satisfying its finite `Valid` invariant. Checker acceptance is now
  equivalent to that invariant, including role-rule authorization, guarded
  residual clauses, clash freedom, witness completion, blocker redirection,
  endpoint-role closure, and residual-clause discharge.
- Lift exactness through the decoded wire certificate. A mathematically valid
  decoded regular model cannot be rejected because the executable checker
  missed a case. The remaining totality obligation is to prove that Rust's
  blocked-open serializer always constructs this `Valid` invariant.
- Prove a conditional producer-refinement bridge: ordinary residual saturation,
  authorized role-rule partitioning, clash and witness invariants, blocker
  redirection, and a closed endpoint cover force checker acceptance when that
  cover is contained in the serialized completion graph. The proof audit later
  showed that literal containment is sufficient but not necessary for blocked
  sources, so this theorem is not claimed as the final production bridge.
- Keep raw blocked edges separate from redirected endpoint-cover edges. The
  serializer submits the exact enlarged cover to the independent Lean residual
  checker; rejection resumes iterative deepening. This restores cyclic regular
  models that were incorrectly rejected by the stronger literal-containment
  condition.
- Classify the concrete blocker-aware selector's empty result exactly. It is
  either a refutation, a clash-free and clause-saturated blocked-open terminal
  in which every unwitnessed source is marked blocked, or a finite-node
  frontier containing an unblocked unwitnessed obligation. There is no hidden
  fourth outcome that the producer could publish as SAT.
- Replace blocked outgoing-edge materialization with the exact redirected-
  witness invariant used by the regular unravelling. Given checked fold
  metadata, every obligation has a witness edge at its redirected endpoint.
  The serializer now retains the raw saturated graph instead of adding edges
  that could activate new residual-clause bodies.
- Compose those results with regular checker exactness in
  `HypertableauRegularProduction.lean`. Clash freedom, redirected witness
  completion, and saturation now follow from the concrete blocked runtime
  terminal and checked fold metadata; they are no longer independent
  serializer assumptions.
- Prove total checked equality-free iterative deepening with the correct SAT
  semantics. A conclusive open round now carries a regular-unravelling
  certificate, a closed round carries a finite refutation, and a checked
  full-address frontier is the only inconclusive result. The finite blocking
  bound proves that doubling cannot return frontiers forever.
- Construct that conclusive regular SAT outcome directly from the concrete
  blocked runtime terminal and serializer-refinement invariants, deriving
  checker acceptance instead of assuming it. Transport both eventual SAT and
  UNSAT outcomes through the checked model-equivalent normalization, so the
  total doubling theorem now states the correct result for the original source
  ontology rather than only its normalized target.
- Match redirected-witness refinement to the exact model invariant: a blocker
  must provide the selected witness edge and filler label, but need not retain
  a redundant copy of the blocked node's obligation. Make the Rust regular
  equality-free loop run its intermediate Lean checker too; if a finite fold is
  rejected, iterative deepening now resumes instead of publishing a doomed
  candidate.
- Lift equality-aware and cardinality-aware doubling through exact model
  equivalence to their original source ontologies. Add a unified certified HT
  route theorem: regular equality-free, finite equality-quotient, and
  cardinality-aware searches all yield the same source-level SAT-or-UNSAT proof
  object, with cardinality definitions preserved explicitly.
- Close the missing positive native-ABox cardinality branch. An accepted
  quotient now proves, in the same interpretation, the normalized TBox,
  cardinality definitions, named-individual assertions, explicit differences,
  singleton proxies, and negative role assertions. Compose this with exact
  native-ABox initialization, checked closed refutations, model-equivalent
  source normalization, and cardinality frontier doubling to obtain total
  source-level SAT-or-UNSAT semantics for native-ABox cardinality search.
- Apply the same fail-closed iterative-deepening boundary to every taxonomy
  countermodel branch. Equality-free, equality-aware, anchored-equality, and
  cardinality cells now run their source-aware model checker before the search
  accepts an open fold; checker rejection increases the node bound instead of
  allowing the eventual matrix publication step to fail after search stopped.
- Add the first complete native-ABox global decision wire for the
  non-cardinality equality route. Lean now checks singleton proxy extensions
  and negative role assertions in the exact quotient model, combines them with
  seed preservation and explicit difference separation for SAT, and uses the
  exact native initial state for UNSAT. Rust selects this joint wire whenever a
  native ABox is active, requires its dedicated checker at the publication
  boundary. The same joint wire now covers cardinality-aware SAT and UNSAT:
  every accepted quotient checks the cardinality definitions, exact frontend
  recognition obligations, singleton proxies, role assertions, and explicit
  differences in one interpretation. Native taxonomy remains deferred until
  its corresponding source-composed wire is connected.
- Remove the obsolete production coverage fence that predated the joint native
  ABox checker. Certified execution now admits a complete native ABox, while
  validation requires the proxy ownership relation to cover the nominal set
  exactly; an unrepresented nominal still fails closed.
- Compose native-ABox SAT and UNSAT evidence with the exact frontend source
  theory for direct, mixed Skolem-pair, and bundle/definer projections. The new
  source-decision checker proves the published verdict about the source theory
  itself, so independently valid projection and target documents can no longer
  be paired across different ontologies. The production supervisor requires
  this composed checker for non-cardinality native-ABox certification. Real
  Lean checker tests cover all three UNSAT projection forms, a generated SAT
  decision, and modified-source rejection.
- Extend the same source-composed publication boundary through frontend
  cardinality projection. Direct, mixed Skolem-pair, and bundle/definer
  documents now tie the source ontology, complementary-pair provenance,
  native ABox, normalized target, and finite SAT or UNSAT evidence together.
- Expose the cardinality certificate's concrete canonical quotient model, so
  ordinary cardinality satisfaction and exact complementary-pair recognition
  are proved in one interpretation rather than obtained from unrelated
  existential witnesses.
- Prove target-to-source bundle reconstruction preserves the native ABox and
  projected cardinality families simultaneously, including both concept
  renamings used for source concepts inside the generated-definer signature.
- Make certified KM require the source-decision checker for cardinality native
  ABoxes too. The checker tries cardinality formats first and rejects missing,
  mismatched, or incorrectly renamed exact-pair evidence before a verdict can
  be published.

### Certify native named-individual ABox projection

- Define the exact semantics of KM's native ABox payload: singleton nominal
  proxies, positive class assertions, different individuals, positive role
  assertions, and negative role assertions.
- Prove that the named-root seed state is realized exactly when the positive
  ABox facts and explicit inequalities hold, given the checked singleton and
  negative-role obligations.
- Prove any later distinct-equality HT state that retains the named-root labels,
  edges, and apart facts realizes the original seed. This permits derived facts
  without weakening the source ABox obligation.
- Prove each guarded negative-role clash clause is equivalent to absence of the
  corresponding ground role edge, then lift this result to the complete list
  appended to a projected TBox.
- Add a finite decoder matching `NativeAboxJson`. It checks completeness,
  identifier bounds, nonempty proxy sets, nominal membership, unique proxy
  ownership, and exact three-field role assertions.
- Extend `ht-projection-cert-check` to accept native-ABox documents and make KM
  serialize the production payload for this checker.
- Add a joint finite-state wire with an explicit root map and exact equality,
  label, edge, obligation, and apart state. The checker proves the concrete
  certificate state contains every native seed fact and rejects short root maps
  or omitted labels.
- Require that the checked native root map is injective. Lean now returns the
  injectivity proof as part of decoded evidence and rejects duplicate roots,
  preventing two source individuals from being silently represented by one
  finite node before equality reasoning accounts for such a merge.
- Make every independent HT certificate search initialize query root zero and
  one ordered root per native individual, with the exact proxy/assertion labels,
  positive role edges, and different-individual facts used by production HT.
  Invalid ABox indices now fail before evidence search. This removes the prior
  possibility of searching the TBox alone while the optimized graph used an
  ABox; publication remains gated until Lean composes this multi-root seed with
  the decision theorem.
- Define the semantic decision target for a normalized TBox together with its
  native ABox. Prove that a checked equality SAT state realizes its exact finite
  labels, edges, obligations, and quotient equalities, then compose this with
  the named-root seed into a model of the joint TBox/ABox problem.
- Add an executable apart-separation check and prove it excludes equality of
  every explicitly different pair. The joint wire now validates equality paths,
  rejects a terminal state that merges different individuals, and carries the
  resulting semantic proof into the native-ABox SAT composition theorem.
- State the exact semantic initialization contract needed by an ABox-aware
  equality refutation and prove that any checked refutation from such a state
  excludes a joint TBox/ABox model. Equality decision evidence now fails closed
  when native apart facts are present until its wire carries those facts; this
  prevents a SAT certificate from discarding `DifferentIndividuals`.
- Prove an executable exact-initial-state checker: labels and role edges are
  precisely the native ABox seed, obligations and equalities are empty, query
  root zero is reserved, and native roots are ordered nodes one through N.
  Compose this checker with the finite equality-refutation tree so an accepted
  untrusted payload proves the joint normalized TBox/native-ABox problem has no
  model. Keep the separate terminal-state checker permissive for soundly
  derived facts and use it to prove the corresponding joint SAT result.
- Reject zero-node native-ABox states before constructing quotient SAT evidence;
  the concrete HT search always contains query root zero, and the Lean wire now
  checks that production invariant explicitly.
- Add a dedicated Rust publisher for normalized TBox/native-ABox equality
  refutations. It emits the exact ordered multi-root state and apart facts and
  is accepted by the native Lean checker in a real Rust-to-Lean test. The
  ontology-only equality envelope remains fail closed on native apart facts,
  since its empty-root theorem is intentionally not reused for this joint
  semantic problem.
- Compose direct source projection and native-ABox refutation in one checked
  document. Lean decodes the source clauses against the same concept, role, and
  variable tables as the decision state, reconstructs all negative-role guard
  clauses at the shared variable width, checks the exact target ontology, and
  proves the original direct TBox plus native ABox has no model. A real
  Rust-to-Lean test accepts the complete document and rejects source omission.
- Extend the same single-document boundary to mixed direct/Skolem-pair sources.
  Lean quantifies over the source Skolem-function interpretation, reconstructs
  the existential target ontology, composes native negative-role guards, and
  proves source-plus-ABox unsatisfiability from the checked equality refutation.
  The production Rust evidence passes the native checker; deleting its Skolem
  pair is rejected.
- Prove the semantic preservation lemma required for bundle/RBox composition.
  A native ABox can be transported across a concept-signature extension when
  every ABox concept is a checked embedded source concept. Apply this to the
  concrete bundle construction: the target interpretation preserves native
  class, singleton, distinctness, positive-role, and negative-role semantics
  while satisfying the projected bundles and checked RBox/domain consequences.
- Complete the executable bundle/ABox composition. The combined decoder checks
  source bundles, function uniqueness, definer/source embedding injectivity,
  RBox paths, domain premises, the complete target ontology, and a target-to-
  source concept map. Every concept used by the ABox must map to its actual
  embedded source concept; arbitrary mappings for generated definers cannot
  justify ABox facts. Production Rust evidence passes Lean, while a forged ABox
  concept map is rejected.
- Test the real Rust-to-Lean path, including rejection of duplicate proxy
  ownership and missing nominal declarations. The test also caught and fixed
  the flat-JSON-triple wire representation before integration.
- Extend exact native-ABox initialization to distinct cardinality search. Every
  initial apart edge must now be justified by a decoded
  `DifferentIndividuals` fact; the checker rejects both a deleted source fact
  and an injected apart edge. A checked finite cardinality refutation tree from
  this state proves the normalized TBox, cardinality definitions, and native
  ABox jointly unsatisfiable.
- Add the corresponding Rust publisher and checker document. Cardinality
  certificate signature sizing now includes concepts and roles that occur only
  in the native ABox, fixing an omission exposed by the proof boundary. A real
  Rust-to-Lean test accepts an ABox-only at-most pigeonhole refutation with
  asserted distinct successors.
- Compose direct source clauses and frontend cardinality expansions with the
  exact native-ABox cardinality refutation. The combined decoder checks the
  direct target, definition values, exact-pair provenance, negative-role
  guards, and normalized ontology in one signature. Its Rust-to-Lean test
  accepts the genuine document and rejects a forged cardinality bound.
- Extend the same cardinality/native-ABox composition through mixed direct and
  Skolem-pair sources. Lean checks function uniqueness, reconstructs the exact
  existential target, validates cardinality provenance and ABox guards, and
  proves source-level unsatisfiability. The Rust-to-Lean test includes a live
  Skolem existential and rejects deletion of its source pair.
- Complete the bundle/RBox variant. Prove that one constructed target
  interpretation simultaneously preserves the checked native ABox and the
  renamed cardinality contract, rather than relying on unrelated existential
  models. The combined decoder validates bundle definers, role paths, domain
  premises, source-to-target ABox concepts, renamed cardinality definitions,
  exact-pair provenance, and the final ontology. Its Rust-to-Lean test exercises
  a generated definer and rejects a forged source cardinality filler.

Certified nominal/ABox routing remains closed until KM emits this joint seeded
state evidence with every TBox projection shape and the concrete search result.
No release is cut for this intermediate proof unit.

### Compose bundles, RBox evidence, and cardinality projection

- Prove the complete finite frontend cardinality family equivalent to an
  index-stable target contract: every definition remains directional and both
  members of each checked complementary pair are exact.
- Prove directional and exact cardinality semantics commute with concept
  renaming and compose with ontology renaming under a checked left inverse.
- Prove one satisfiability equivalence covering direct source clauses, all
  Skolem bundles, frontend cardinality expansions, and first-class target
  cardinality definitions in a shared interpretation.
- Extend that equivalence through checked role-inclusion/domain consequences
  and the target concept-table embedding used by production evidence.
- Add a combined finite wire that reuses the complete bundle/RBox decoder,
  checks cardinality definitions and disjoint complementary-pair indices over
  the source signature, and proves the resulting joint document sound.
- Make the native projection checker accept the combined document and make
  Rust emit it whenever complete bundle and cardinality evidence coexist.
- Resolve target cardinality marker/filler identifiers through the checked
  source name table; missing names fail closed instead of relying on numeric
  index coincidence.
- Exercise the real Rust-to-Lean path with valid evidence and reject an omitted
  target clause, a false RBox path, a missing source symbol, and forged
  exact-cardinality provenance.

No release is cut for this intermediate step. The next release requires the
complete executable source-to-HT projection boundary, including its combined
wire and production integration.

### Compose mixed Skolem-pair and cardinality projection

- Prove the mixed direct/Skolem-pair source semantics and all frontend
  cardinality families equivalent to their shared HT target in one finite
  interpretation.
- Add a combined wire that reuses the exact mixed projection decoder and checks
  cardinality definitions, disjoint pair indices, and exactness flags.
- Make Rust emit this document when mixed Skolem evidence and cardinality
  evidence coexist, instead of requiring an unavailable direct-only witness.
- Test the real Rust-to-Lean path with complete evidence and confirm that an
  omitted projected clause and forged exactness are rejected.

No release is cut for this intermediate step.

### Verify production bundle RBox evidence end to end

- Extend finite bundle evidence with concrete super-role paths and associated
  domain consequences.
- Preserve generated two-variable role-inclusion and role-domain clauses as
  explicit source premises instead of trusting Rust's closure result.
- Prove an arbitrary finite inclusion path entails its endpoint inclusion and
  compose that result with the complete bundle projection.
- Make the Lean wire verify every path edge, final domain premise, generated
  consequence, source symbol, and target clause extensionally.
- Connect Rust production evidence to the native checker and test a two-edge
  hierarchy against the real Lean executable. Complete evidence is accepted;
  omitted clauses and forged shortcut paths are rejected.

No release is cut for this intermediate step. It will be included in the next
major end-to-end certification milestone.

## [0.3.204] – 2026-08-21

### Compose bundle projection with role-domain consequences

- Define indexed domain-consequence evidence for every member of a finite
  Skolem-bundle family.
- Prove each generated `body → Domain(x)` clause follows from the matching
  projected existential, role inclusion, and role-domain premise in the same
  interpretation.
- Lift the proof to the complete finite list of domain extras emitted beside
  all bundles.
- Prove appending those justified extras preserves and reflects the model set
  of the complete bundle target ontology.

The executable wire still needs to reconstruct role-hierarchy paths and domain
premises from source clauses before production may use this theorem.
Cardinality replacement, nominal/ABox projection, the remaining HT audit, CB,
and routing certification remain unfinished.

## [0.3.203] – 2026-08-21

### Emit checked multi-filler bundle evidence from Rust

- Recognize only exact common-body multi-filler Skolem bundles with one role
  clause, at least two singleton filler clauses, unary `f(x)` wiring, and no
  bottom filler.
- Preserve the complete source concept table, direct clauses, function table,
  bundle bodies, fillers, roles, and generated definer names in `TInput`.
- Serialize production bundle evidence to the native Lean projection checker
  before checker-enabled HT publication.
- Add a real Rust-to-Lean test that accepts complete production evidence and
  rejects an omitted generated clause.
- Make concurrent projection checks use process-and-sequence-unique temporary
  filenames instead of racing on one process-wide path.
- Correct the nominal existential regression fixture to use the two
  singleton-head clauses emitted by sound normalization; disjunctive Skolem
  heads continue to defer and are never strengthened into conjunctions.

The complete release Rust suite passes 2,083 tests with 8 explicitly ignored.
Role-domain extras still make the exact bundle checker defer until their source
premises are wired. Cardinality replacement, nominal/ABox projection, the
remaining HT audit, CB, and routing certification remain unfinished.

## [0.3.202] – 2026-08-21

### Check multi-bundle projection documents

- Prove generic HT concept renaming preserves models under pullback and reflects
  models when the concept embedding has a left inverse.
- Transport the simultaneous fresh-definer theorem from its structural `Sum`
  signature to arbitrary production concept identifiers.
- Add a bundle projection wire with separate source and target concept tables,
  independently decoded direct clauses, bundles, fillers, definers, and target
  clauses.
- Check that every source concept and fresh definer maps injectively into the
  target table, rejecting definer collisions by computation.
- Check unique Skolem function keys and exact whole-target clause-set equality.
- Prove every accepted bundle document preserves and reflects satisfiability,
  and extend `ht-projection-cert-check` to dispatch this format.

Rust does not yet emit bundle documents, and role-domain extras are not yet part
of this wire. Cardinality replacement, nominal/ABox projection, the remaining
HT audit, CB, and routing certification remain unfinished.

## [0.3.201] – 2026-08-21

### Compose all fresh-definer Skolem bundles simultaneously

- Give every bundle a structurally fresh `Sum.inl` concept and embed every
  source concept under `Sum.inr`, making collisions impossible by type.
- Lift and restrict source literals, atoms, clauses, ontologies, and
  interpretations across the indexed signature.
- Construct all fresh definers simultaneously as their respective finite
  filler intersections.
- Prove source-to-target soundness for an arbitrary finite family of
  multi-filler bundles and untouched direct clauses.
- Prove target-to-source completeness with one shared interpretation for all
  uniquely keyed Skolem functions.
- Establish whole-ontology equisatisfiability for all generated existential
  and definer clauses together.

Executable mixed-wire decoding still needs to reconstruct this indexed bundle
family and combine it with role-domain evidence. Cardinality replacement,
nominal/ABox projection, the remaining HT audit, CB, and routing certification
remain unfinished.

## [0.3.200] – 2026-08-21

### Prove projected role-domain consequences redundant

- Define semantic role inclusion and role-domain conditions for HT
  interpretations.
- Prove ordinary two-variable inclusion and domain clauses equivalent to those
  semantic conditions when their variables are distinct.
- Prove a projected existential entails `body → Domain(x)` for its own role or
  any super-role carrying that domain.
- Lift the result to every finite domain-consequence list emitted beside one
  existential.
- Prove adding all such clauses preserves and reflects whole-ontology model
  satisfaction.

The mixed wire still needs to reconstruct role-closure/domain evidence and
admit these source-derived redundant target clauses. Whole-list fresh-definer
composition, cardinality replacement, nominal/ABox projection, the remaining
HT audit, CB, and routing certification remain unfinished.

## [0.3.199] – 2026-08-21

### Prove fresh-definer Skolem projection exact

- Model the production transformation that combines several singleton filler
  clauses for one Skolem witness through one fresh concept.
- Represent freshness structurally with `Option Concept`, separating the new
  definer from every source concept without a string-level assumption.
- Prove source concepts, roles, literals, atoms, clauses, and complete direct
  ontologies preserve and reflect satisfaction through lifting/restriction.
- Construct the fresh concept as the exact intersection of all source fillers
  for projection soundness.
- Recover a shared Skolem witness from the projected existential and use every
  checked definer implication to prove projection completeness.
- Establish `bundleProjection_sat_iff` for arbitrary finite filler lists plus
  untouched direct clauses.

Whole-list composition for several fresh definers, executable wire decoding,
and the production role-domain consequences remain to be connected. Cardinality
replacement, nominal/ABox projection, the remaining HT audit, CB, and routing
certification remain unfinished.

## [0.3.198] – 2026-08-21

### Connect production Skolem evidence to Lean

- Preserve a complete mixed source projection whenever every input clause is
  either direct or one half of an exact simple unary Skolem pair.
- Require each proved pair to contain exactly one singleton role head and one
  singleton filler head with a common body and exact `x`/`f(x)` wiring.
- Seed the pair variable table with `x = 0`, matching the converter's emitted
  existential node instead of relying on source occurrence order.
- Serialize mixed source evidence at the HT consumer boundary and invoke the
  native projection checker before checker-enabled publication.
- Add a real Rust-to-Lean integration test that accepts complete production
  evidence and rejects an omitted target clause.

Multiple filler clauses, filler definers, domain propagation, cardinality
replacement, nominal/ABox projection, the remaining HT audit, CB, and routing
certification remain unfinished and continue to defer from this certified
projection path.

## [0.3.197] – 2026-08-21

### Check mixed direct and Skolem HT projections

- Add a bounded mixed-projection wire with independent concept, role,
  function, and local-variable name resolution.
- Decode untouched clauses and common-body unary Skolem pairs into the finite
  semantic objects used by the whole-list theorem.
- Reject duplicate symbol tables, duplicate local-variable tables, reused
  Skolem functions, unknown names, omitted target clauses, and added or
  altered target clauses.
- Compare source-derived and actual HT ontologies extensionally, and prove
  equal clause sets have identical `Interp.models` semantics regardless of
  ordering or duplicate clauses.
- Extend `ht-projection-cert-check` to accept mixed documents while preserving
  compatibility with direct documents.

Rust does not yet produce mixed projection evidence, so checker-enabled HT
still defers on function-bearing source clauses. General multi-filler/definer
projection, cardinality replacement, nominal/ABox projection, the remaining
HT audit, CB, and routing certification remain unfinished.

## [0.3.196] – 2026-08-21

### Compose all HT Skolem pairs in one interpretation

- Strengthen unary witness refinement with an explicit preservation theorem:
  installing one function leaves every differently named function unchanged.
- Define finite Skolem-pair specifications and prove soundness for their whole
  projected target list.
- Prove completeness by installing finitely many uniquely named witnesses in
  one shared Skolem interpretation while preserving the pairs already handled.
- Combine untouched direct clauses and all Skolem pairs in
  `mixedSkolemProjection_sat_iff`, establishing whole-ontology
  equisatisfiability for this mixed projection fragment.
- Reject a disjunctive Skolem head in Rust instead of unsafely treating its
  alternative head atoms as conjunctive existential fillers.

The executable projection wire still needs to decode this mixed evidence and
compare its projected target with the exact production ontology. General
multi-filler/definer projection, cardinality replacement, nominal/ABox
projection, the remaining HT audit, CB, and routing certification remain
unfinished.

## [0.3.195] – 2026-08-21

### Prove the HT Skolem-pair projection exact

- Model the unary Skolem interpretation used by the frontend's two-clause
  existential encoding and the single HT existential clause produced from it.
- Prove soundness, completeness, and equisatisfiability for the exact
  common-body role/filler pair, including bodies with additional variables.
- Tighten the Rust converter to require identical bodies and the exact
  `R(x, f(x))` / `C(f(x))` wiring established by the theorem.
- Fix an unsafe converter case that could previously combine role and filler
  halves guarded by different bodies under the same function name.
- Add regression tests showing malformed pairs are dropped without emitting a
  partial existential. Every production HT route already rejects converted
  input with a nonzero dropped count.

The executable projection wire does not yet carry two-to-one Skolem-pair
evidence, so checker-enabled HT still defers on function-bearing source
clauses. Cardinality replacement, nominal/ABox projection, the remaining HT
fragment audit, CB, and automatic routing certification remain unfinished.

## [0.3.194] – 2026-08-21

### Check the direct source-to-HT projection in Lean

- Add a bounded direct-projection wire format that retains the complete source
  clause list, symbol-name tables, and first-occurrence local-variable tables.
- Resolve every concept, role, and variable name inside Lean; reject duplicate
  tables, unknown names, out-of-bound variables, omitted or added clauses, and
  altered concept, role, existential, or equality atoms.
- Prove that every decoded projection has exactly the target HT ontology and
  therefore has identical model semantics.
- Add the native `ht-projection-cert-check` executable and require it before any
  checker-enabled HT publication. A missing checker or missing source evidence
  now causes fail-closed deferral.
- Preserve direct function-free DL clauses in the Rust converter. Inputs using
  function elimination or bottom-head erasure carry no direct evidence and
  defer until those transformations receive separate proved constructors.
- Exercise ordinary, equality, cardinality-side, existential, role-chain, and
  transitive normalized inputs against the real projection checker.

The Skolem-to-existential, cardinality replacement, nominal/ABox, and remaining
converter transformations still need semantic projection certificates. CB and
automatic routing certification remain unfinished.

## [0.3.193] – 2026-08-21

### Make certified HT input coverage fail closed

- Preserve the converter's `dropped`, `fenced`, and inverse/cardinality role-
  separation fields at the HT consumer boundary instead of silently ignoring
  them.
- Reject certified HT publication when the clause projection omitted or fenced
  any source axiom, or when nominals or a native ABox remain outside the
  certified projection.
- Admit inverse-only inputs and inverse-plus-cardinality inputs only when the
  producer supplies the independently checked role-separation fact.
- Mirror the production gate in Lean and prove that every accepted summary has
  a complete projection, excludes unrepresented features, and satisfies the
  inverse/cardinality separation obligation.
- Add Rust regression tests for every accepted and rejected gate combination.

Full inverse-HT completeness, the remaining HT fragment audit, CB, and
automatic routing certification remain unfinished.

## [0.3.192] – 2026-08-21

### Derive certified HT global verdicts from accepted evidence

- Define the production-global Boolean represented by cardinality SAT and
  UNSAT evidence; query evidence has no global Boolean.
- Prove an accepted `true` document constructs a nonempty ontology/cardinality
  model and an accepted `false` document proves that no such model exists.
- Parse the checker-ready Rust envelope across plain, equality, cardinality,
  regular, normalized, and anchored global formats.
- Reject query evidence, ambiguous normalized payloads, and any disagreement
  between the recursive search Boolean and the certificate evidence before
  publishing the HT result.
- Add regression coverage for every supported global evidence shape and audit
  the Lean verdict theorem without `sorryAx`.

The remaining HT fragment audit, CB, and automatic routing certification remain
unfinished.

## [0.3.191] – 2026-08-21

### Connect checked Rust successors to production recursion

- Define one concrete successor predicate by case over the selected
  first-obstruction step.
- Reject successors for immediate equality-apart and concept clashes.
- Require every recursive clause, witness, minimum, or maximum successor to
  pass its exact field-transition checker, including the selected head atom or
  unequal maximum witness indices.
- Prove every concrete checked successor is an exact `ChildConfig` of the
  selected production step. This composes Rust mutation with the existing
  strict-growth, well-founded recursion, and parent-closure theorems.
- Audit the composition endpoint without `sorryAx`.

Concrete Rust recursive result construction, CB, and automatic routing remain
unfinished.

## [0.3.190] – 2026-08-21

### Prove concrete cardinality production transitions exact

- Check the logical portion of concrete successor states independently of
  cached representative functions, whose validity is checked separately.
- Model Rust's expanded-minimum `HashSet` extensionally: clause, witness, and
  maximum transitions preserve it, while a minimum transition inserts exactly
  the selected `(definition_id, source)` site.
- Check Rust's exact active-node updates for all four recursive transition
  families.
- Prove every checked clause assertion, ordinary witness, minimum expansion,
  and maximum merge successor equals its exact typed Lean production child.
- Audit all transition-correspondence endpoints without `sorryAx`.

Concrete Rust outcome construction, CB, and automatic routing remain
unfinished.

## [0.3.189] – 2026-08-21

### Check concrete cardinality production runtime fields

- Define the finite production fields corresponding to Rust's logical branch
  state: the checked distinct-equality certificate, `active_nodes`, and the
  branch-local expanded `(definition_id, source)` minimum sites.
- Check inactive-prefix freshness, duplicate expanded sites, minimum-definition
  kinds, and active-source bounds before constructing a typed production
  configuration.
- Prove the constructed configuration preserves the exact state, active prefix,
  and expanded-site membership, and expose the checked fields through a bounded
  JSON decoder.
- Audit the field-construction endpoints without `sorryAx`.

Concrete Rust transition/outcome correspondence, CB, and automatic routing
remain unfinished.

## [0.3.188] – 2026-08-21

### Compose checked SAT evidence with cardinality production search

- Import the independent finite equality/cardinality model checker into the
  production search layer.
- Define checked-frontier semantics: ordinary witness and minimum budget stops
  are always inconclusive; a selector-exhausted terminal is inconclusive unless
  accepted global model evidence exists.
- Prove finite production search returns one of three semantically distinct
  results: a quotient-closed refutation, a nonempty ontology/cardinality model
  derived from an accepted certificate, or an explicit descendant frontier.
- Prove rejected or absent model evidence at an exhausted terminal cannot
  produce SAT.
- Audit the checked-search endpoint without `sorryAx`.

Concrete Rust field and outcome construction, CB, and automatic routing remain
unfinished.

## [0.3.187] – 2026-08-21

### Prove total finite-budget cardinality control search

- Define the total first-obstruction outcome in production priority order:
  selected recursive step, ordinary-witness frontier, minimum-width frontier,
  or selector-exhausted terminal.
- Distinguish node-budget failure from logical terminality for both ordinary
  witnesses and minimum expansions.
- Prove the control function produces an outcome for every finite runtime
  configuration.
- Define reflexive-transitive descent through exact production child
  configurations.
- Lift the one-step control through the well-founded recursion kernel and prove
  every root either constructs a quotient-closed cardinality refutation or
  reaches an explicit frontier/terminal descendant.
- Audit the total-search endpoint without `sorryAx`.

Turning exhausted terminals into checked models, concrete Rust field
construction, CB, and automatic routing remain unfinished.

## [0.3.186] – 2026-08-21

### Compose the cardinality production recursion kernel

- Define the exact child-configuration predicate for each selected production
  obstruction: no children for immediate clashes, head-assertion children for
  clauses, one exact child for witness and minimum expansion, and every
  off-diagonal greedy merge child for maximum restrictions.
- Prove every child configuration is a strict step in the common well-founded
  production relation by composing the four transition-specific growth
  theorems.
- Prove that semantic closure of every child configuration constructs a
  quotient-closed cardinality refutation of the parent configuration.
- Derive a well-founded induction principle over the exact production child
  relation. This is the recursion kernel for finite-budget outcome production.
- Audit all composition endpoints without `sorryAx`.

The executable first-obstruction decision and recursive outcome value,
concrete Rust field construction, CB, and automatic routing remain unfinished.

## [0.3.185] – 2026-08-21

### Certify maximum merge progress

- Prove every node in the deterministic greedy maximum witness prefix is below
  `active_nodes`, using its quotient-closed filler label.
- Prove merging two nodes from different equality classes strictly grows the
  complete equality-aware guarded-fact set.
- Construct each exact off-diagonal maximum matrix successor while preserving
  active count, expanded-minimum metadata, and inactive-prefix freshness.
- Use the proved pairwise quotient distinction of greedy witnesses to prove
  every unequal maximum merge child strictly grows the combined production
  progress set.
- Audit all maximum-growth endpoints without `sorryAx`.

All recursive transition families now have strict-growth proofs. Composing the
total recursive outcome, concrete Rust field construction, CB, and automatic
routing remain unfinished.

## [0.3.184] – 2026-08-21

### Certify ordinary witness progress

- Prove an existential obligation cannot originate at an inactive node under
  the checked inactive-prefix freshness invariant.
- Prove every selected quotient-unblocked witness source is below
  `active_nodes`.
- Construct the exact ordinary witness successor at node ID `active_nodes`,
  increment the active prefix by one, preserve indexed minimum metadata, and
  prove the enlarged inactive prefix remains fresh.
- Lift strict equality-aware guarded-fact growth through the combined
  cardinality progress measure and prove every selected witness child is a
  strict step in the well-founded production relation.
- Audit all witness endpoints without `sorryAx`.

Maximum growth, total recursive outcome production, concrete Rust field
construction, CB, and automatic routing remain unfinished.

## [0.3.183] – 2026-08-21

### Certify active-prefix clause recursion

- Replace the full-node-budget grounding domain in cardinality production with
  assignments into `Fin active_nodes`, lifted into the fixed finite node budget.
- Prove every enumerated and selected grounding uses only active IDs and that a
  selected grounding carries the exact quotient-closed body and absent-head
  premises.
- Prove closure of all selected head children closes the parent state.
- Switch every later first-obstruction constructor to exhaustion of this
  active-prefix clause selector.
- Construct exact clause successor configurations and prove they preserve the
  inactive-prefix invariant.
- Prove every selected head assertion strictly grows the production progress
  fact set and audit all endpoints without `sorryAx`.

Witness and maximum growth, total recursive outcome production, concrete Rust
field construction, CB, and automatic routing remain unfinished.

## [0.3.182] – 2026-08-21

### Establish the cardinality production termination measure

- Define the finite runtime configuration containing the distinct equality
  state, `active_nodes`, the indexed expanded-minimum set, and the checked
  inactive-prefix invariant.
- Define an extensional progress fact set matching Rust's release-mode measure:
  guarded labels, edges, obligations, equalities, directed apart pairs, and
  expanded minimum IDs.
- Prove the fact-set membership characterization and preservation of all old
  equality-aware guarded facts through minimum materialization.
- Construct the exact minimum successor configuration, including consecutive
  target IDs, enlarged active prefix, and insertion of the selected definition
  ID/source pair.
- Prove every selected minimum successor strictly grows the production progress
  fact set, including zero-width minimum restrictions where metadata insertion
  is the required progress witness.
- Prove strict growth over these finite fact sets is well-founded and audit all
  endpoints without `sorryAx`.

Clause, witness, and maximum growth, total recursive outcome production,
concrete Rust field construction, CB, and automatic routing remain unfinished.

## [0.3.181] – 2026-08-21

### Certify definition-indexed cardinality selection

- Represent production cardinality sites by stored definition ID and finite
  source ID, preserving distinct duplicate definition records.
- Mirror Rust's minimum expansion guard exactly: the same definition ID is
  suppressed at every equality-equivalent source recorded in the branch-local
  expanded-minimum set.
- Prove exact selector exhaustion, selected-rule closure, and active-source
  bounds for indexed minimum sites.
- Add the corresponding definition-indexed maximum scan and prove exact
  exhaustion, closure through every unequal merge child, and active-source
  bounds.
- Switch the composed first-obstruction layer from structural definitions to
  the indexed selectors used by production metadata.
- Audit all indexed selector endpoints without `sorryAx`.

The extensional progress measure, well-founded recursive outcome production,
concrete Rust field construction, CB, and automatic routing remain unfinished.

## [0.3.180] – 2026-08-21

### Compose cardinality first-obstruction closure

- Add a typed production-shaped first-obstruction layer covering equality/apart
  clash, quotient concept clash, clause branching, witness materialization,
  minimum materialization, and maximum merging in runtime priority order.
- Carry explicit exhaustion evidence for every earlier selector in each later
  constructor.
- Use Rust's exact `active_nodes` witness ID, consecutive minimum IDs, and
  deterministic greedy maximum prefix vector in recursive child states.
- Prove that immediate clashes or closure of every selected recursive child
  constructs a sound quotient-closed cardinality refutation of the parent.
- Add the module to the default Lean build and audit its endpoint without
  `sorryAx`.

Concrete Rust field construction, well-founded recursive outcome production,
CB, and automatic routing remain unfinished.

## [0.3.179] – 2026-08-21

### Certify active-source fidelity for cardinality scans

- Prove that an inactive node cannot carry a quotient-closed label under the
  checked active-prefix freshness invariant.
- Lift that result to the executable finite certificate and its checked
  quotient-closed label predicate.
- Prove that every selected production-order minimum source and maximum source
  lies below Rust's `active_nodes` boundary. This justifies the existing full
  finite-ID Lean scans against Rust's active-prefix loops.
- Audit all new active-source endpoints without `sorryAx`.

Exact recursive outcome production, concrete Rust field construction, CB, and
automatic routing remain unfinished.

## [0.3.178] – 2026-08-21

### Certify production-order maximum scanning

- Define the exact Rust maximum-site list: cardinality definitions in stored
  order, then finite source IDs in ascending order.
- Define and characterize the executable site predicate combining maximum
  kind, quotient-closed marker, and sufficient greedy representative width.
- Prove selector exhaustion equivalent to absence of every semantic violating
  maximum restriction.
- Prove a selected site and all unequal merge children construct a sound
  quotient-closed maximum refutation using the deterministic prefix vector.
- Replace the abstract maximum selector in the finite terminal
  characterization with the concrete production-order scan.
- Audit all production-order endpoints without `sorryAx`.

Exact recursive outcome production, concrete Rust field construction, CB, and
automatic routing remain unfinished.

## [0.3.177] – 2026-08-21

### Prove greedy maximum completeness

- Prove the greedy scan never removes a previously selected representative.
- Prove every qualifying target is equality-equivalent to some retained
  representative, including the branch where a candidate is skipped because
  its class was already represented.
- Construct an injective map from every semantic pairwise-distinct witness
  family into positions of the greedy representative list.
- Prove the exact equivalence between `bound + 1` greedy width and existence of
  a qualifying pairwise quotient-distinct witness vector.
- Audit all class-coverage and width-completeness endpoints without `sorryAx`.

Production-order scanning over definitions and sources, exact recursive outcome
production, concrete Rust field construction, CB, and automatic routing remain
unfinished.

## [0.3.176] – 2026-08-21

### Certify maximum width and truncation

- Define the exact dependent prefix vector used after Rust verifies that at
  least `bound + 1` greedy representatives exist.
- Prove every vector index denotes an element of the representative list and
  therefore a quotient-closed qualifying role successor with the required
  filler.
- Prove unequal vector indices remain quotient-distinct, including the reverse
  index-order case through symmetry of checked equality closure.
- Prove the resulting definition, source, and prefix vector satisfy the exact
  executable maximum-candidate predicate.
- Audit all truncation endpoints without `sorryAx`.

Completeness of greedy equality-class coverage, production-order scanning over
definitions and sources, exact recursive outcome production, concrete Rust
field construction, CB, and automatic routing remain unfinished.

## [0.3.175] – 2026-08-21

### Certify deterministic maximum representatives

- Formalize Rust's exact maximum candidate scan over ascending finite target
  IDs, with quotient-closed role and filler qualification.
- Formalize its left-to-right greedy selection that retains the first target
  from each equality class.
- Prove every selected representative came from the qualifying target list and
  therefore satisfies the required closed edge and filler facts.
- Prove selected representatives are pairwise quotient-distinct.
- Audit the deterministic selection theorems without `sorryAx`.

Certified width checking and truncation to the dependent `n+1` vector,
completeness of greedy class coverage, exact recursive outcome production,
concrete Rust field construction, CB, and automatic routing remain unfinished.

## [0.3.174] – 2026-08-21

### Preserve active-prefix freshness through assertion and merge

- Define the exact premise that every finite grounding maps variables into
  Rust's active-node prefix.
- Prove concept, role, existential, and equality head assertion preserves
  freshness of every inactive node.
- Prove maximum-induced equality merging between active witnesses cannot join
  an inactive node into the equality class, using induction over generated
  equivalence closure.
- Connect accepted finite `transitionB` and `mergeTransitionB` successor
  certificates to the preserved active-prefix invariant.
- Audit all preservation endpoints without `sorryAx`.

The active-prefix induction invariant now covers every recursive state-changing
constructor. Deterministic maximum witness selection, exact recursive outcome
production, concrete Rust field-construction correspondence, CB, and automatic
routing remain unfinished.

## [0.3.173] – 2026-08-21

### Preserve active-prefix freshness through allocation

- Define Rust's exact ordinary witness target at `active_nodes`.
- Prove ordinary witness materialization preserves inactive-prefix freshness
  while increasing the active prefix by one.
- Prove minimum materialization with the exact consecutive target vector
  preserves freshness while increasing the prefix by the restriction width,
  including labels, edges, equality isolation, obligations, and both
  directions of explicit `apart` facts.
- Connect accepted finite `minimumTransitionB` successor certificates to the
  enlarged semantic active-prefix invariant.
- Audit all preservation endpoints without `sorryAx`.

Field-level correspondence for ordinary witness state construction,
preservation through clause assertion and maximum merge, deterministic maximum
witness selection, exact recursive outcome production, CB, and automatic
routing remain unfinished.

## [0.3.172] – 2026-08-21

### Check the active-node prefix invariant

- Add an executable finite-certificate check matching Rust's `active_nodes`
  discipline: every inactive ID must be equality-fresh and absent from both
  directions of the explicit `apart` relation.
- Prove checker acceptance yields semantic inactive-prefix freshness and that
  the claimed active prefix fits within the finite node budget.
- Derive freshness of Rust's complete consecutive minimum-target vector
  directly from accepted wire-state data.
- Audit the checker and correspondence endpoints without `sorryAx`.

Proving Rust field construction preserves this checked invariant at every
recursive transition, deterministic maximum witness selection, exact recursive
outcome production, CB, and automatic routing remain unfinished.

## [0.3.171] – 2026-08-21

### Certify consecutive minimum targets

- Define the exact target vector allocated by Rust for a minimum expansion:
  `active_nodes + index` for every index below the restriction width.
- Prove the vector is in bounds and injective whenever
  `active_nodes + width ≤ node_budget`.
- State the active-prefix freshness invariant maintained by Rust's allocation
  discipline and prove it makes the complete consecutive vector fresh,
  including equality and directed `apart` constraints.
- Compose the concrete target vector with production-order minimum selection
  to construct a sound quotient-closed recursive branch.
- Audit the new construction without `sorryAx`.

Concrete wire-state preservation of the active-prefix invariant, deterministic
maximum witness selection, exact recursive outcome production, CB, and
automatic routing remain unfinished.

## [0.3.170] – 2026-08-21

### Certify production-order minimum selection

- Replace the abstract finite-set enumeration used for the correspondence
  argument with a finite-ID minimum candidate list that matches Rust's nested
  loop: cardinality definitions in stored order, then node IDs in ascending
  `0..node_count` order.
- Prove exact membership, exhaustive `none` correspondence, and sound
  quotient-closed minimum recursion for the concrete selector.
- Audit the production-order selector without `sorryAx`.

The active-node prefix and consecutive fresh-target construction, deterministic
maximum witness selection, exact recursive outcome production, concrete Rust
field construction, CB, and automatic routing remain unfinished.

## [0.3.169] – 2026-08-21

### Connect quotient-closed cardinality checking to production

- Switch both the standalone distinct-cardinality wire and the production
  global cardinality document checker from the legacy raw-fact checker to the
  quotient-closed recursive checker.
- Strengthen checked closed outcomes to carry acceptance by that exact checker.
- Prove accepted ontology-UNSAT, subsumption, and unsatisfiable-concept
  documents have their stated semantics through the production wire boundary.
- Preserve the executable global SAT/closed outcome theorem and audit all new
  endpoints without `sorryAx`.

Exact recursive outcome production, concrete Rust field construction, CB, and
automatic routing remain unfinished.

## [0.3.168] – 2026-08-21

### Certify the quotient-closed cardinality refutation checker

- Add executable equality-closed label and edge checks and prove each exactly
  equivalent to its semantic quotient-closed relation.
- Add the full recursive distinct-cardinality checker used by the Rust search
  semantics: equality/apart and concept clashes, quotient-closed clause bodies,
  witness materialization, all maximum merge branches, and minimum expansion.
- Prove every accepted tree constructs a quotient-closed cardinality
  refutation and therefore rules out every realization satisfying the ontology
  and cardinality definitions.
- Audit the checker endpoint without `sorryAx`.

At this release, the production cardinality wire still invoked the legacy
checker. Release 0.3.169 switches that boundary to the quotient-closed checker.

## [0.3.167] – 2026-08-21

### Compose cardinality terminals with checked models

- Define the exact accepted cardinality-model obligation: positive finite node
  domain, exact ontology identity, and successful equality/cardinality check.
- Prove accepted evidence constructs a nonempty quotient model satisfying both
  the ontology and every cardinality definition.
- Add a typed bounded outcome separating quotient-closed refutation, checked
  model, and explicit frontier.
- Prove every bounded outcome is semantically conclusive or remains the exact
  frontier constructor.
- Compose runtime terminality with independently checked model evidence without
  treating terminality itself as SAT.
- Audit the composition without `sorryAx`.

Exact recursive outcome production, concrete minimum-target and maximum-
candidate ordering, checker correspondence for quotient-closed refutations,
concrete Rust field construction, CB, and automatic routing remain unfinished.

## [0.3.166] – 2026-08-21

### Certify cardinality terminal classification

- Define cardinality runtime terminality as simultaneous absence of an
  equality/apart clash, quotient concept clash, undischarged clause,
  unblocked unwitnessed obligation, expandable minimum, and violating maximum.
- Prove this semantic terminal predicate equivalent to exact exhaustion of all
  six executable selectors in Rust's runtime order.
- Add a direct constructor from the six exhausted selector results.
- Keep terminality distinct from SAT: blocked obligations and the quotient
  model still require independent executable certificate acceptance.
- Audit terminal classification without `sorryAx`.

Checked terminal-model composition, concrete minimum-target and maximum-
candidate ordering, checker correspondence for quotient-closed bodies,
concrete Rust field construction, CB, and automatic routing remain unfinished.

## [0.3.165] – 2026-08-21

### Certify quotient-closed maximum selection

- Add a finite dependent candidate space containing each maximum definition,
  source node, and full `bound + 1` witness vector.
- Check the exact Rust premises: maximum kind, quotient-closed marker,
  quotient-closed role and filler facts, and pairwise quotient-distinct
  witnesses.
- Prove exhaustive scan correspondence with semantic existence of a violating
  maximum restriction.
- Prove that a selected candidate plus every unequal merge child constructs a
  sound quotient-closed distinct-cardinality refutation.
- Audit the selector and dependent enumeration without `sorryAx`.

Terminal selection, concrete minimum-target and maximum-candidate ordering,
checker correspondence for quotient-closed bodies, concrete Rust field
construction, CB, and automatic routing remain unfinished.

## [0.3.164] – 2026-08-21

### Certify quotient-closed minimum selection

- Strengthen runtime minimum and maximum premises to use the quotient-closed
  labels and edges tested by Rust.
- Prove that realized equality states preserve quotient-closed labels and
  edges semantically.
- Prove minimum materialization sound when the active marker occurs on an
  equivalent node, including relocation of the generated source edges.
- Add the executable minimum candidate scan over definitions and finite nodes,
  with exact kind, closed marker, expansion-history, and blocking premises.
- Prove scan exhaustion equivalent to absence of every expandable minimum and
  prove selected minimum recursion constructs a sound closed-cardinality
  refutation.
- Audit the new selection and relocation theorems without `sorryAx`.

Concrete consecutive-target correspondence, maximum and terminal selection,
checker correspondence for quotient-closed bodies, concrete Rust field
construction, CB, and automatic routing remain unfinished.

## [0.3.163] – 2026-08-21

### Certify cardinality witness selection

- Add the executable distinct-fresh-node scan required by cardinality-created
  disequalities.
- Prove that scan exhaustion is equivalent to absence of every node fresh for
  labels, edges, obligations, equality, and both directions of `apart`.
- Compose the existing quotient-blocked unwitnessed-obligation selector with
  the distinct-fresh selector, matching Rust's fourth ordered runtime control.
- Prove that a selected obligation, selected target, and recursively closed
  child construct a sound quotient-closed distinct-cardinality refutation.
- Audit the new witness-control theorems without `sorryAx`.

Minimum, maximum, terminal selection, checker correspondence for quotient-
closed bodies, concrete Rust field construction, CB, and automatic routing
remain unfinished.

## [0.3.162] – 2026-08-21

### Certify quotient-closed cardinality clause selection

- Define the quotient-closed distinct-cardinality refutation relation matching
  Rust's `closed_holds` evaluation for every clause-body atom.
- Prove this stronger relation sound for equality, clash, branching, witness,
  equality/apart, minimum, and maximum rules.
- Prove every existing distinct-cardinality refutation embeds into the new
  quotient-closed relation.
- Mirror the third ordered Rust runtime control: exhaustive finite clause and
  assignment selection after both clash scans.
- Prove selected clause recursion sound and prove that scan exhaustion is
  equivalent to absence of a quotient-closed undischarged grounding.
- Audit the new semantic relation and selector theorems without `sorryAx`.

Witness, minimum, maximum, terminal selection, checker correspondence for the
stronger clause body, concrete Rust field construction, CB, and automatic
routing remain unfinished.

## [0.3.161] – 2026-08-21

### Begin exact cardinality runtime refinement

- Add an executable cardinality-runtime module and mirror Rust's first
  `apart.iter().find(...)` control over the exact serialized pair order.
- Prove that a selected equality/apart pair constructs a sound
  distinct-cardinality refutation.
- Prove that exhausting the finite list is equivalent to absence of every
  equality/apart clash represented by the runtime state.
- Lift the existing quotient concept-clash selector into the
  distinct-cardinality calculus, with selected and exhausted outcomes proved
  against cardinality semantics.
- Audit all new runtime theorems without `sorryAx`.

The ordered clause, existential-witness, minimum, maximum, and terminal
controls, concrete Rust field construction, CB, and automatic routing remain
unfinished.

## [0.3.160] – 2026-08-21

### Certify production equality SAT JSON acceptance

- Add wire-level soundness for the normalized finite equality certificate used
  as the first production SAT candidate.
- Add wire-level soundness for the normalized anchored equality certificate
  used as the production fallback after a finite quotient candidate is
  rejected.
- Prove that successful decode plus `Except.ok true` constructs the exact
  decoded source semantics in both cases.
- Preserve fail-closed behavior for malformed documents, normalization or
  preprocessing failures, and checker rejection.
- Audit both production-boundary theorems without `sorryAx`.

Concrete correspondence for Rust's construction of every emitted field,
cardinality runtime selection, CB, and automatic routing remain unfinished.

## [0.3.159] – 2026-08-21

### Compose equality termination with checked blocked models

- Define the equality-aware checked-fold model boundary over
  `FiniteEqFoldCertificate`.
- Prove that every accepted fold constructs a model of the exact unchanged
  ontology, regardless of the producer's proposed blocker pairs.
- Add a typed fixed-budget equality outcome whose frontier remains explicitly
  inconclusive.
- Compose globally terminating clash-first search with checked blocked
  terminals: the result is a quotient-closed refutation, an independently
  checked model, or an explicit node frontier.
- Derive semantic decision when the finite budget has no frontier.
- Audit the new composition theorems without `sorryAx`.

The runtime still must produce an accepted fold at every blocked terminal.
Cardinality runtime selection, CB, and automatic routing remain unfinished.

## [0.3.158] – 2026-08-21

### Prove global finite equality-runtime termination

- Define a finite extensional equality-state measure containing every ordinary
  HT fact and every ordered node-equivalence pair.
- Prove that every absent quotient-closed head assertion, including an equality
  merge, strictly grows this measure.
- Prove that fresh witness materialization strictly grows the same measure and
  preserves existing equality pairs.
- Derive a well-founded strict-growth relation and a generic finite exhaustive
  recursion theorem directly over equality states.
- Instantiate it for clash-first equality search: at every fixed node budget,
  search constructs a quotient-closed refutation or reaches a blocked/saturated
  terminal or explicit node frontier.
- Audit the new termination and recursion theorems without `sorryAx`.

Checked SAT-terminal composition, cardinality runtime selection, CB, and
automatic routing remain unfinished.

## [0.3.157] – 2026-08-21

### Certify equality-aware runtime control

- Define the concrete equality-aware clause-first successor enumerator with
  quotient-closed clause matching, quotient pairwise blocking, and fresh-node
  witness expansion.
- Prove every nonempty successor family has exactly the corresponding certified
  branch or witness transition shape.
- Classify every empty successor family as a zero-head refutation, a
  blocked/saturated terminal, or explicit finite-node exhaustion.
- Prove the full clash-first control theorem: every finite state refutes,
  advances through a certified transition, terminates, or reaches a frontier.
  Frontier exhaustion is never classified as satisfiable.
- Audit the new runtime-control theorems without `sorryAx`.

Global finite equality search termination and checked SAT-terminal composition,
cardinality runtime selection, CB, and automatic routing remain unfinished.

## [0.3.156] – 2026-08-21

### Connect bounded equality decisions to closed grounding

- Change the checked equality decision outcome's closed branch to require the
  production quotient-closed recursive checker.
- Re-prove closed-outcome inconsistency and the conclusive-outcome semantics
  through `checkClosed_ontology_unsatisfiable`.
- Remove the accidental decision-to-runtime import dependency and make the
  equality certificate dependency explicit, keeping the Lean module graph
  acyclic.
- Build all 3,400 Lean targets and audit the decision capstone without
  `sorryAx`.

Constructing the concrete equality-aware round outcome from Rust-compatible
selectors, cardinality runtime selection, CB, and automatic routing remain
unfinished.

## [0.3.155] – 2026-08-21

### Complete quotient-closed equality tree correspondence

- Prove that every finite semantic `ClosedEqRefutes` derivation constructs a
  production-accepted `checkClosed` tree, including canonical equality paths
  after every head transition.
- Prove the exact equivalence between finite quotient-closed refutation and an
  accepted recursive tree on canonical equality certificates.
- Update recursive equality wire representability to the production checker:
  every accepted quotient-closed tree and child state has an exact version-2
  JSON representation that decodes to the original typed evidence.
- Audit the new completeness and exactness theorems without `sorryAx`.

Equality finite-runtime termination and SAT composition, cardinality runtime
selection, CB, and automatic routing remain unfinished.

## [0.3.154] – 2026-08-21

### Integrate quotient-closed equality refutation checking

- Add a terminating executable equality refutation-tree checker whose clause
  branches evaluate concept, role, existential, and equality atoms modulo the
  certificate's checked equivalence relation.
- Prove mutually that every accepted tree and child vector constructs the
  quotient-closed recursive equality refutation relation.
- Derive ontology inconsistency, subsumption, and concept-unsatisfiability
  soundness for accepted quotient-closed trees.
- Switch the production equality UNSAT and query wire boundary to this checker,
  matching the Rust runtime's closed grounding behavior. Equality SAT and
  countermodel paths are unchanged.
- Audit the new checker and semantic wrappers without `sorryAx`, build the full
  Lean project, and pass all 47 Lean-integration Rust tests.

Exact recursive wire representability of the quotient-closed checker,
cardinality runtime selection, CB, and automatic routing remain unfinished.

## [0.3.153] – 2026-08-21

### Prove quotient-closed equality recursion sound

- Prove that every concept, role, existential, or equality atom holding modulo
  the complete node equivalence is true in every realization of the state.
- Define the recursive `ClosedEqRefutes` relation matching Rust's
  quotient-closed clause grounding, equality-aware head assertion, and fresh
  explicit-witness recursion.
- Prove the complete recursive relation sound for ontology inconsistency.
- Embed the older direct-premise equality refutation relation into the new
  quotient-closed relation.
- Prove that the concrete clash, clause, and witness selectors reconstruct the
  corresponding quotient-closed recursive constructors.
- Audit the new semantic and selector theorems without `sorryAx`.

Production refutation-checker integration for quotient-closed branches,
cardinality runtime selection, CB, and automatic routing remain unfinished.

## [0.3.152] – 2026-08-21

### Certify equality witness and quotient matching controls

- Add executable quotient-closed evaluation for concept, role, existential,
  and equality atoms over a validated finite equality certificate.
- Prove that this evaluator is equivalent to full semantic matching modulo the
  complete node equivalence and that its grounded clause scan equals the Rust
  equality runtime scan.
- Formalize the nearest-ancestor quotient pairwise blocker test and prove its
  exact finite-list semantics.
- Prove exhaustive unblocked-obligation and equality-fresh-node scans, then
  reconstruct the equality witness refutation rule whenever the selected
  recursive child closes.
- Audit the new correspondence theorems without `sorryAx`.

The quotient-closed branch relation and its recursive checker integration,
cardinality runtime selection, CB, and automatic routing remain unfinished.

## [0.3.151] – 2026-08-21

### Certify the first equality-aware runtime controls

- Define the exact finite quotient-clash scan used before equality-aware
  recursive expansion and prove that a selected clash yields an `EqRefutes`
  derivation.
- Prove that exhausting the clash scan is equivalent to closed clash freedom.
- Define the ontology-order and finite-assignment-order scan for clause bodies
  and heads interpreted modulo the complete node equivalence.
- Prove that exhausting this clause scan is equivalent to absence of any
  quotient-closed undischarged grounding.
- Audit all three selector theorems without `sorryAx`.

Equality-aware witness and blocking selection, cardinality runtime selection,
CB, and automatic routing remain unfinished.

## [0.3.150] – 2026-08-21

### Close equality-free finite runtime selection

- Prove a capstone theorem for the concrete clause-first equality-free runtime
  selector with no unchecked terminal-production premise.
- Derive strict finite-fact growth from every nonempty clause or witness
  successor family and combine exhaustive closed children through the formal HT
  refutation rules.
- Classify every empty successor family as an immediate refutation, a canonical
  model, or an explicit node-exhaustion frontier with a still-unwitnessed
  obligation and no fresh finite node.
- Keep finite-node exhaustion semantically inconclusive, matching iterative
  deepening; it is never interpreted as satisfiable.
- Audit the capstone without `sorryAx`.

Equality-aware and cardinality Rust transition-enumerator correspondence, CB,
and automatic routing remain unfinished.

## [0.3.149] – 2026-08-21

### Make the global cardinality outcome boundary executable

- Add a Boolean production-shape check to the version-2 cardinality document
  boundary. Global SAT requires no refutation payload; global UNSAT requires
  exactly one distinct-cardinality refutation and no ordinary fallback.
- Prove the Boolean shape check equivalent to the declarative production
  contract.
- Add `checkProductionGlobal` and prove that acceptance alone yields a decoded,
  semantically conclusive checked SAT or closed outcome. No caller-supplied
  shape proposition remains in this trust boundary.
- Confirm that cardinality taxonomy query documents already decode into total
  positive-or-negative concept and ordered subsumption decisions; no duplicate
  query correspondence layer was introduced.

The recursive Rust transition enumerator correspondence, CB, and automatic
routing remain unfinished.

## [0.3.148] – 2026-08-21

### Connect production cardinality documents to checked outcomes

- Define the exact global shape emitted by the Rust version-2 cardinality
  producer: SAT has no refutation payload; UNSAT has one distinct-cardinality
  refutation and no ordinary fallback payload.
- Prove that every successfully decoded and checker-accepted document of this
  shape constructs a typed checked SAT or checked closed bounded-search
  outcome, never a frontier.
- Compose that outcome with the existing semantic theorems, yielding a
  nonempty model for SAT and ontology inconsistency for UNSAT.
- Reject query evidence and mixed or missing global refutation payloads at this
  correspondence boundary. Audit both decoded and direct wire theorems without
  `sorryAx`.

Query-outcome correspondence, remaining HT runtime correspondence, CB, and
automatic routing remain unfinished.

## [0.3.147] – 2026-08-21

### Complete recursive distinct-cardinality wire representability

- Add a lossless bounded encoding for distinct-aware equality states, including
  every directed `apart` pair.
- Prove exact dependent-vector and row-by-row matrix decoding for recursive
  distinct-cardinality successor states and refutations.
- Prove that every checker-accepted finite distinct-cardinality refutation has
  a wire document that decodes to an accepted refutation at the same depth.
- Preserve checked branch, witness, minimum, and off-diagonal maximum
  successors exactly. Canonicalize only ignored maximum-rule diagonal cells.
- Audit the main theorem without `sorryAx`.

Exact Rust recursive outcome correspondence, remaining HT runtime
correspondence, CB, and automatic routing remain unfinished.

## [0.3.146] – 2026-08-21

### Complete recursive cardinality-refutation wire representability

- Prove that every checker-accepted finite equality/cardinality refutation has
  a bounded wire document that decodes to a checker-accepted refutation at the
  same declared depth.
- Preserve every checked branch, witness, minimum, and off-diagonal maximum
  successor through recursive decoding.
- Replace only maximum-rule diagonal cells with canonical depth-indexed trees.
  The executable checker intentionally ignores those cells, while their wire
  payloads must still be well-formed and depth-correct.
- Prove row-by-row decoding for dependent state/refutation matrices and audit
  the main theorem without `sorryAx`.

Distinct-cardinality wire completeness, exact Rust recursive outcome
correspondence, CB, and automatic routing remain unfinished.

## [0.3.145] – 2026-08-20

### Prove the cardinality-refutation wire data boundary

- Prove exact-length list decoding reconstructs every dependent finite vector.
- Prove bounds-checked node-id vectors reconstruct the original finite-node
  function used by minimum targets and maximum witnesses.
- Prove nested row and column decoding reconstructs every dependent square
  matrix used by maximum-rule child states and refutations.
- Add matching finite and wire canonical trees at every declared depth and
  prove exact decoding. These canonical cells replace semantically ignored
  maximum-rule diagonal payloads in the recursive completeness proof.

The complete recursive cardinality-tree theorem, distinct-cardinality wire
completeness, exact Rust recursive outcome correspondence, CB, and automatic
routing remain unfinished.

## [0.3.144] – 2026-08-20

### Prove equality-aware HT recursive wire completeness

- Add lossless bounded encoders for equality-certificate labels, role edges,
  existential obligations, asserted equalities, representative vectors, and
  complete representative paths.
- Prove the version-2 state decoder reconstructs every finite equality
  certificate exactly, including dependent finite functions.
- Replace the equality refutation decoder's opaque partial recursion with a
  total size-decreasing definition.
- Prove that every accepted finite equality-aware refutation tree has a
  version-2 wire tree that decodes to the exact original tree and every exact
  transitioned child certificate.

This closes recursive JSON representability for ordinary and equality-aware
finite HT refutations. Cardinality-layer external-format completeness, exact
Rust recursive outcome correspondence, CB, and automatic routing remain
unfinished.

## [0.3.143] – 2026-08-20

### Prove ordinary HT recursive wire completeness

- Replace the ordinary refutation-tree decoder's opaque partial recursion with
  a total size-decreasing definition. Its JSON behavior is unchanged, while
  every constructor equation is now available to proofs.
- Prove that every ordinary finite refutation tree accepted by the semantic
  checker has an external wire tree that decodes to that exact tree.
- Prove the branch case selects an ontology index that retrieves the checked
  clause, serializes the exact finite assignment, preserves child order and
  head arity, and reconstructs the original dependent child family.
- Prove the witness case recursively preserves the transitioned checker state
  while decoding against the same ontology.

This closes recursive JSON representability for ordinary finite HT
refutations. Equivalent external-format completeness for the equality and
cardinality tree layers remained unfinished in this release.

## [0.3.142] – 2026-08-20

### Prove lossless HT assignment encoding

- Encode every finite HT variable assignment as the ordered list of bounded
  node identifiers expected by the Rust JSON producer.
- Prove list-wide bound decoding reconstructs every finite node value.
- Prove the length-checked assignment decoder returns the exact original
  dependent function, including its finite-index transport.

Recursive refutation-tree encoding completeness remained unfinished in this
release.

## [0.3.141] – 2026-08-20

### Prove lossless HT source-language wire encoding

- Add canonical encoders for bounded HT literals, atoms, clauses, and complete
  ontology clause lists.
- Prove each encoder is a right inverse of the existing untrusted JSON decoder.
- Cover concept assertions, role assertions, existential obligations, and
  equality atoms without an admitted bound or coercion premise.
- Re-run the Rust producer against the real Lean executables for ordinary,
  equality-aware, cardinality, query, taxonomy, SAT, and UNSAT evidence. The
  deep pigeonhole regression also exercises minimum, maximum, and
  equality-apart recursion.

This proves that the complete finite HT source language represented by Lean is
losslessly expressible at the JSON boundary. Assignment and recursive-tree
encoding completeness remained unfinished in this release.

## [0.3.140] – 2026-08-20

### Close the ELC public taxonomy exactness contract

- Prove that every eligible public ELC subsumption row is equivalent to its
  semantic subsumption result when the row is either the distinguished bottom
  edge or the source class is satisfiable.
- Treat the bottom row as the complete public representation of an
  unsatisfiable class, while satisfiable classes retain all-and-only their
  semantic superclass rows.
- Lift the exact characterization through the V5 residual-source theory, so it
  applies to checked direct, canonical-witness, and compiled-residual inputs.
- Compose the result with the existing exact inconsistency theorem, trace and
  closure checks, normalization equivalences, and named-output agreement.

The checked ELC certificate now has a classifier-facing soundness and
completeness statement for its complete public result representation. HT Rust
recursive correspondence, CB, and automatic routing remain unfinished.

## [0.3.139] – 2026-08-20

### Prove distinct-cardinality HT checker completeness

- Encode every finite `DistinctCardinalityRefutes` derivation as an accepted
  executable refutation tree.
- Cover equality refutations, quotient clashes, transitive equality-apart
  contradictions, ordinary branches and witnesses, maximum merges, and
  minimum witness families.
- Construct the exact finite pairwise-apart extension introduced by a minimum
  rule and prove its transition checker accepts precisely that relation.
- Rebuild canonical equality evidence after assertions and merges while
  preserving the apart relation.
- Prove exact equivalence between semantic distinct-cardinality refutations and
  accepted canonicalized finite certificates.

This closes soundness and completeness of all finite HT refutation-tree
formats currently used by the ordinary, equality, cardinality, and
distinct-cardinality certificate layers. Exact correspondence with Rust
recursive outcomes and automatic routing remain unfinished.

## [0.3.138] – 2026-08-20

### Prove cardinality-aware HT refutation-tree completeness

- Encode every finite semantic `CardinalityEqRefutes` derivation as an
  executable checked cardinality refutation tree.
- Pad independently derived finite branch children to a common indexed depth
  without changing checker acceptance.
- Construct canonical checked equality closures for maximum-rule merges,
  minimum-rule witness families, and ordinary equality-head transitions.
- Prove exact equivalence between semantic cardinality refutations and accepted
  canonicalized finite certificates.
- Correct equality-apart closure checking to recognize transitive equality
  histories, with a regression covering a two-edge equality chain.

This closes the finite equality/cardinality refutation-tree format relative to
`CardinalityEqRefutes`. Completeness of the distinct-aware extension, exact
Rust recursive outcome correspondence, and automatic routing remain unfinished.

## [0.3.137] – 2026-08-20

### Prove equality-aware HT refutation-tree checker completeness

- Prove that every equality generated by a finite assertion history has an
  executable checked path, including reversed and concatenated paths.
- Construct a canonical representative for each finite equality class and a
  checked path from every node to its representative.
- Rebuild representative evidence after every equality-head transition while
  preserving the exact semantic state and transition payload.
- Encode every finite semantic `EqRefutes` derivation as an accepted
  `FiniteEqRefutationTree`, and combine this with checker soundness to prove an
  exact equivalence for canonicalized certificates.

This closes soundness and completeness of the finite equality-aware HT
refutation-tree certificate format relative to semantic `EqRefutes`. Exact
correspondence with all Rust recursive outcomes, cardinality recursion, and
automatic routing remain unfinished.

## [0.3.136] – 2026-08-20

### Prove finite HT refutation-tree checker completeness

- Encode every finite semantic `Refutes` derivation as a
  `FiniteRefutationTree` accepted by the executable Boolean checker.
- Preserve the exact ontology and list-backed branch state through concept,
  role, and existential head assertions and through fresh-witness
  materialization.
- Encode branch children in exact clause-head order, including zero-head
  closure, and prove the child checker accepts the complete family.
- Combine the new completeness direction with existing checker soundness to
  prove accepted finite trees are equivalent to semantic finite HT
  refutations for the certificate state.

This closes soundness and completeness of the finite equality-free HT
refutation-tree certificate format. Proving that every conclusive Rust recursive
run emits the corresponding tree, plus equality/cardinality recursion and
automatic routing, remains unfinished.

## [0.3.135] – 2026-08-20

### Certify clash-first HT runtime control

- Enumerate every node/concept pair in the finite branch state and execute the
  complementary-label clash predicate.
- Prove scan exhaustion is equivalent to semantic `HasClash` negation.
- Prove every selected clash closes the exact current state through
  `Refutes.clash`.
- Compose clash detection with the blocker-aware clause/witness selector in
  Rust's control-flow order: only a clash-free state can expand or reach an
  empty outcome.

This closes the first control branch of equality-free HT certificate recursion.
Checked empty-outcome production, full recursive-tree correspondence, and the
equality/cardinality variants remain certification tasks. It does not certify
the complete HT runtime or automatic routing.

## [0.3.134] – 2026-08-20

### Close the ordinary HT wire soundness boundary

- Prove an end-to-end fail-closed theorem for `WireCertificate.check`: every
  `.ok true` result exposes one bounded decoded payload whose advertised SAT,
  UNSAT, subsumption, or countermodel semantics holds.
- Keep decode errors and rejected Boolean checks outside the semantic evidence
  type, including malformed dimensions and out-of-range identifiers.
- Strengthen the native Rust-to-Lean cyclic blocked-leaf regression. Lean must
  accept the genuine materialized blocked model and reject the same candidate
  after removing the copied edge that witnesses the blocked existential.
- Correct the test invocation audit so the named regression actually executes;
  the verified run reports one test passed rather than relying on a zero-test
  filtered run.

This closes soundness of the ordinary HT JSON publication boundary, including
materialized blocked leaves. Exact runtime recursion completeness, regular and
equality/cardinality outcome composition, and automatic routing remain
certification tasks.

## [0.3.133] – 2026-08-20

### Certify HT empty outcomes and blocker-filtered selection

- Prove that an empty concrete successor list is exactly a zero-head
  refutation, a raw saturated terminal, or finite-node exhaustion with an
  outstanding existential. Node exhaustion is never accepted as a model.
- Add the blocker-aware obligation selector matching the runtime's
  `pairwise_blocked_by_ancestor` filtering shape.
- Prove blocker-aware scan exhaustion means every remaining unwitnessed source
  is reported blocked, while every selected unblocked obligation constructs
  the exact certified witness transition.
- Compose the blocker-aware clause/witness scans into a concrete transition
  function and prove all its nonempty results are `FirstObstructionStep`s.

The blocker Boolean remains untrusted. Accepting its terminal as satisfiable
still requires the independent checked fold, and exact Rust blocker production,
frontier production, and clash ordering remain runtime-correspondence tasks.
This does not certify the complete HT runtime or automatic routing.

## [0.3.132] – 2026-08-20

### Certify HT witness selection and concrete transitions

- Enumerate every finite role, filler, and source combination and prove that
  exhaustion is equivalent to the absence of an unwitnessed obligation.
- Select unused finite nodes and prove the selected node satisfies the semantic
  freshness predicate required by witness materialization.
- Compose clause-first and witness selection into one concrete `runtimeNext`
  function, and prove every nonempty successor family is exactly a
  `FirstObstructionStep`.
- Instantiate the finite HT decision theorem with this concrete selector, so
  transition validity, strict finite-fact growth, and child closure no longer
  remain abstract runtime premises.
- Prove that a selected empty-head grounding is a zero-child refutation, not an
  open terminal.

This closes the finite equality-free clause/witness transition enumerator.
Rust blocker filtering, frontier correspondence, clash ordering, checked leaf
production, equality/cardinality recursion, and the complete HT runtime remain
certification tasks. It does not certify automatic routing.

## [0.3.131] – 2026-08-20

### Certify finite HT clause-first runtime selection

- Define the proof-friendly executable first-match scan used to model runtime
  selection and prove its success and exhaustion properties.
- Enumerate every ontology clause and every assignment over the finite node
  universe, preserving clause order as the outer scan.
- Prove that scan exhaustion is equivalent to the absence of an undischarged
  clause grounding.
- Prove that every selected equality-free grounding constructs exactly the
  branch constructor of `FirstObstructionStep`, including body satisfaction,
  absent heads, ontology membership, and branchability.

This removes the abstract branch-selection obligation from HT runtime
correspondence. Existential witness selection, blocker-aware terminal handling,
and the complete runtime recursion remain certification tasks. It does not
certify the complete HT runtime or automatic router.

## [0.3.130] – 2026-08-20

### Certify anchored cardinality taxonomy countermodels

- Extend cardinality taxonomy cells with an optional bounded anchored
  equality/cardinality model. Positive cells retain the existing finite
  refutation evidence.
- Prove checker acceptance turns anchored positive/negative source labels into
  satisfiable-concept and non-subsumption countermodels for the same ontology
  and cardinality definitions.
- Pin anchored cell decoding to the taxonomy's exact concept, role, and
  variable dimensions. A rejected optional model falls back to the existing
  finite cell, so adding the candidate cannot remove prior certified coverage.
- Generate explicit slots from Rust equality-state edges, preserve multiplicity
  after quotient collapse, and add slot-zero coverage for regular blocker-fold
  edges.
- Exercise the Rust producer with a minimum-cardinality taxonomy and require
  the native Lean taxonomy checker to accept the complete generated matrix.

This closes checker-gated publication of anchored cardinality countermodels in
HT taxonomy cells. Complete runtime-transition correspondence and the
remaining HT runtime features remain certification tasks. It does not certify
the complete HT runtime or automatic router.

## [0.3.129] – 2026-08-20

### Bound and execute anchored cardinality certificates

- Add a versioned JSON container for the combined anchored equality and
  cardinality certificate. Decode the anchored core at the container's exact
  concept, role, and variable dimensions.
- Bounds-check every slot endpoint and role against the decoded regular node
  space, and bounds-check every cardinality definition before constructing any
  finite type.
- Expose the acceptance theorem that the decoded anchored interpretation
  satisfies both the equality-source ontology and all decoded cardinality
  definitions.
- Add `ht-anchored-cardinality-cert-check`, with fixtures showing acceptance of
  a valid empty model and fail-closed rejection of an out-of-range slot.

This closes bounded decoding and native execution for anchored cardinality
countermodels. Taxonomy-cell composition and Rust certificate production
remain certification tasks. It does not certify the complete HT runtime or
automatic router.

## [0.3.128] – 2026-08-20

### Check anchored equality and cardinality models together

- Add a combined finite certificate containing the anchored dense equality
  image, authorized path slots, and cardinality definitions.
- Check slot-zero coverage, maximum-role simplicity, authorized-key upper
  bounds, and one minimum witness assignment that simultaneously satisfies its
  edge, slot, filler-label, and nominal-anchor distinctness obligations.
- Prove Boolean acceptance constructs one anchored interpretation satisfying
  both the equality-source ontology and every cardinality definition. The
  checker does not combine unrelated ordinary and anchored models.
- Transport equality-source query labels through the dense class map into that
  same explicit-slot interpretation.
- Add executable regressions accepting repeated anonymous targets and rejecting
  repeated targets that collapse to one nominal root.

This closes the executable semantic checker beneath anchored cardinality
countermodels. Bounded JSON decoding, taxonomy-cell composition, and Rust
certificate production remain certification tasks. It does not certify the
complete HT runtime or automatic router.

## [0.3.127] – 2026-08-20

### Prove complete cardinality semantics for anchored HT models

- Prove positive concept satisfaction reflects the corresponding finite
  endpoint label, including nominal concepts represented by canonical roots.
- Relate every anchored direct role successor to an authorized finite
  `(target, slot)` key and prove a finite upper bound on those keys bounds the
  semantic successors. Nominal collapse can remove successors but cannot add
  keys.
- Prove the syntactic SROIQ simple-role criterion makes anchored role closure
  exact on maximum-cardinality roles.
- Combine anchor-safe minimum witnesses and authorized-key maxima into one
  theorem showing a single nominal-aware anchored interpretation satisfies all
  supplied cardinality definitions.

This closes the semantic minimum/maximum composition identified in v0.3.126.
An executable cardinality-tail checker, dense equality composition, and
taxonomy wire publication remain certification tasks. It does not certify the
complete HT runtime or automatic router.

## [0.3.126] – 2026-08-20

### Preserve cardinality witnesses under nominal anchoring

- Generalize the anchored ontology-model theorem from an unrestricted path
  relation to a supplied finite slot relation with checked slot-zero edge
  coverage.
- Define the exact safety condition for minimum-cardinality witnesses when
  nominal endpoints collapse to canonical roots. Repeated anonymous graph
  targets remain valid because distinct slots produce distinct paths, while
  repeated anchored targets are rejected.
- Prove that clash-free, nominal-coherent completion labels and anchor-safe
  selected witnesses construct the required number of distinct semantic role
  successors satisfying the filler.

This establishes the minimum-cardinality semantic foundation for anchored HT
countermodels. Maximum-cardinality transfer, executable checking, dense
equality composition, and taxonomy publication remain certification tasks. It
does not certify the complete HT runtime or automatic router.

## [0.3.125] – 2026-08-20

### Certify anchored equality countermodels in HT taxonomies

- Extend the mixed taxonomy wire with anchored equality evidence for
  satisfiable-concept and non-subsumption cells.
- Prove that an accepted dense equality image transports each asserted source
  label to the anchored model root, which supplies the positive and negative
  query facts needed by those countermodels.
- Decode anchored certificates directly against the shared taxonomy
  dimensions and ontology. The checker rejects mismatched dimensions, query
  positions, labels, class maps, and incomplete certificate premises.
- Let the Rust taxonomy producer emit anchored equality countermodels before
  falling back to finite quotient evidence, and exercise the complete mixed
  matrix through the native Lean checker.

This closes negative-cell publication for checker-accepted blocked equality
and nominal taxonomy branches. Cardinality-aware anchored taxonomy models and
the remaining runtime-to-transition correspondence are still certification
tasks. It does not certify the entire KM executable or automatic router.

## [0.3.124] – 2026-08-20

### Publish source-aware anchored equality SAT witnesses

- Compose the dense equality quotient and anchored-model checker with checked
  source-clause normalization and preprocessing evidence.
- Add version-5 support to the main native HT checker. Acceptance constructs a
  nonempty model of the original source ontology, not only the normalized
  runtime clauses.
- Let global equality decision search try this anchored witness when its exact
  finite quotient is not itself a checker-accepted model. A rejected witness
  remains inconclusive and iterative deepening continues.
- Exercise the Rust producer through both the specialized quotient checker and
  the main source-aware checker. The regression also rejects an incomplete
  normalization vector.

This closes global SAT publication for checker-accepted blocked equality and
nominal branches. HT taxonomy countermodels and cardinality-aware anchored
models remain separate certification tasks. It does not certify the entire KM
executable.

## [0.3.123] – 2026-08-20

### Certify dense equality quotients for anchored HT models

- Give the equality completion state and regular anchored model separate finite
  node spaces, connected by an executable class map.
- Prove checker acceptance identifies exactly the generated equality classes,
  maps onto every regular node, and transports exactly every source label,
  edge, and existential obligation.
- Add a bounded wire and native checker for the complete equality-backed
  anchored certificate. A valid two-node equality state compresses to one
  regular node; a forged class split is rejected.
- Generate dense quotient certificates from Rust union-find states, retain
  blocker folds independently from equality, and derive nominal roots from the
  quotient image. Certificate serialization now recognizes configured source
  nominals as well as runtime-expanded nominal metadata.
- Add end-to-end producer tests for cyclic blocking and nominal equality, each
  invoking the native Lean checker when configured.

This closes the representative-image publication gap identified in v0.3.122.
It certifies the finite equality-to-anchored-model boundary, not the entire KM
executable. The full Lean build passes 3,389 jobs. The complete locked release
suite passes, including the issue #3 nominal-equality regression.

## [0.3.122] – 2026-08-20

### Certify nominal-guarded equality heads in anchored HT models

- Define the clause-level condition under which finite endpoint equality lifts
  to equality in the anchored forest domain: either equality variable must be
  constrained by a checked positive nominal body atom.
- Prove nominal coherence makes that endpoint an anchor and canonical-root
  uniqueness then forces the two semantic values to coincide.
- Add executable guard detection and a dedicated anchored regular checker. It
  retains every saturation, cover, witness, clash, and RBox check while safely
  admitting guarded equality heads that the equality-free checker rejects.
- Add native-decision regressions showing a nominal-guarded equality clause is
  accepted and its unguarded counterpart is rejected. Existing complete-wire
  accepted and forged fixtures retain exit statuses 0 and 1.

This certifies the equality-head pattern needed for nominal clauses inside the
anchored model. Equality/nominal publication still requires checked evidence
that the regular certificate is the representative image of Rust's equality
state. The full Lean build passes 3,387 jobs. The locked serial release suite
passes 2,120 tests with 8 ignored.

## [0.3.121] – 2026-08-20

### Compose anchored HT with regular saturation and RBox certification

- Prove that anchored semantic atom matches project to the finite endpoint
  cover and that concept and existential heads lift back to anchored values.
- Prove normalized subrole, inverse-role, role-chain, and reflexive clauses in
  the anchored role closure, then combine them with residual cover discharge.
- Compose the existing regular certificate checker with nominal-label and
  redirected-witness checks. Acceptance now constructs an anchored
  nominal-aware model of the exact decoded ontology.
- Extend the bounded JSON wire and native checker to validate the complete
  regular certificate plus nominal roots. The accepted fixture exits 0 and a
  forged nominal root exits 1.

This closes the regular saturation and RBox composition gap from v0.3.120.
Publication for equality and nominals still requires a proof and checked wire
connecting Rust union-find representatives to canonical nominal roots. The
full Lean build passes 3,387 jobs. The locked serial release suite passes 2,120
tests with 8 ignored.

## [0.3.120] – 2026-08-20

### Check anchored HT premises through a bounded wire

- Add executable Boolean checks for clash freedom, exact positive and negative
  nominal-label coherence, and redirected existential witnesses.
- Prove checker acceptance derives the corresponding semantic premises of the
  anchored canonical-model theorem.
- Add a versioned bounded wire with one optional nominal root per concept;
  reject malformed lengths and out-of-range node, role, concept, redirect, and
  nominal-root identifiers.
- Add the native `ht-anchored-premises-check` executable and accepted/forged
  JSON fixtures. The valid document is accepted and a forged nominal root exits
  with rejection status 1.

This checker does not yet carry regular saturation, RBox cover evidence, or the
equality-closure proof connecting Rust's union-find representatives to nominal
roots. Those must be composed into one SAT certificate before publication.
The full Lean build passes 3,387 jobs. The locked serial release suite passes
2,120 tests with 8 ignored.

## [0.3.119] – 2026-08-20

### Prove the anchored nominal-aware HT interpretation

- Define direct edges on the canonical rooted forest so witnesses entering an
  anchor land on its unique root.
- Close those edges under checked subroles, inverse roles, role chains, and
  reflexive roles, and prove projection to the finite endpoint relation.
- State the exact nominal-label coherence and redirected-witness premises a
  certificate must check.
- Prove every finite label and saturated head atom is satisfied by the anchored
  interpretation, including negative nominals, equality heads, and existential
  witnesses.
- Prove the converse for guarded body atoms and compose both directions into a
  canonical-model theorem: clash freedom, nominal coherence, redirected
  witnesses, and anchored saturation imply that the interpretation models the
  ontology.

This completes the abstract semantic model theorem for the anchored domain.
The remaining executable milestone must decode and check the premises from
Rust's equality representatives, nominal carriers, blocker redirects, and
saturation evidence before equality/nominal regular SAT can publish.
The full Lean build passes 3,385 jobs. The locked serial release suite passes
2,120 tests with 8 ignored.

## [0.3.118] – 2026-08-20

### Prove canonical nominal roots for regular HT models

- Add a rooted-forest path domain for the equality/nominal-aware regular model.
- Preserve full path identity at anonymous endpoints while requiring every
  designated anchor endpoint to use one canonical root value.
- Prove any two anchored values with the same endpoint are equal and every
  successor entering an anchor is redirected to that root.
- Define the nominal concept interpretation by its selected root and prove each
  selected nominal has exactly one extension element.

These proofs establish the domain-identity layer needed before equality and
nominals can use regular HT SAT publication. They do not yet prove that Rust's
equality representatives and nominal carriers satisfy the anchor conditions,
or that the full anchored role interpretation models every source clause.
The full Lean build passes 3,385 jobs. The locked serial release suite remains
green with 2,120 passed and 8 ignored tests.

## [0.3.117] – 2026-08-20

### Compose regular HT decisions with source preprocessing

- Extend the source-aware HT certificate envelope with regular SAT and finite
  UNSAT decisions.
- Prove that either result transfers through checked trigger absorption,
  contrapositive extension, and body-equality normalization to the original
  source ontology.
- Switch the equality-free global certification API from finite folded SAT to
  the regular-model decision route. Publication remains fail closed through
  the main `ht-cert-check` executable.
- Teach the main checker to accept an unwrapped regular decision when no source
  transformation occurred and a source-wrapped decision otherwise.
- Add a Rust-to-Lean regression that emits a normalized regular decision and
  requires acceptance by the main checker.
- Fix a test-only checker-path ownership error exposed by the clean release
  rebuild.

The full Lean build passes 3,384 jobs. The locked serial release suite passes
2,120 tests with 8 ignored, including native Lean acceptance of regular SAT,
finite UNSAT, and source-wrapped regular evidence. Equality and cardinality
global decisions retain their existing certified paths; extending regular
models through those features remains separate work.

## [0.3.116] – 2026-08-20

### Certify the regular HT global decision envelope

- Add a versioned sum wire with exactly two global outcomes: regular SAT and
  finite UNSAT.
- Reject finite payloads carrying SAT, taxonomy, or query evidence under the
  UNSAT tag.
- Prove checker acceptance yields either a nonempty regular model of the exact
  normalized ontology or excludes every nonempty model of that ontology.
- Add `ht-regular-decision-cert-check` and checked SAT/UNSAT fixtures.
- Make Rust's exhaustive equality-free decision search emit both envelope
  branches and pass Rust-emitted SAT and UNSAT documents through Lean.

The next bridge composes this normalized-ontology decision with the existing
source body-equality normalization and preprocessing certificate. Production
publication is not switched until that composition is checked end to end.
The full Lean build passes 3,384 jobs. The locked release suite passes 2,119
tests with one test thread; the parallel harness has unrelated tests that race
through process-global environment variables.

## [0.3.115] – 2026-08-20

### Connect the Rust HT producer to regular-model evidence

- Partition exact subrole, inverse-role, binary-chain, and reflexive clauses
  into the normalized role-rule wire; reject unsupported residual heads.
- Serialize blocker redirects instead of claiming that finite node identity is
  the blocked model's domain identity.
- Supply outgoing finite witness edges for blocked obligations while retaining
  redirect-based path semantics.
- Compute the least finite endpoint-role cover to closure under every decoded
  role rule.
- Add cross-language regressions in which Lean accepts Rust-emitted cyclic and
  combined role-closure regular certificates.

The ordinary decision API is not switched in this release. It needs a checked
sum envelope so regular SAT and finite refutation evidence can share one
publication boundary without trusting Rust to select the semantic outcome.
The locked release suite passes 2,118 tests, including both native Lean
cross-language checks.

## [0.3.114] – 2026-08-20

### Expose native regular HT certificate checkers

- Add `ht-regular-cert-check` for the bounded regular graph wire.
- Add `ht-regular-cardinality-cert-check` for the regular graph, authorized
  witness slots, and cardinality-definition wire.
- Keep decoding and semantic checking inside Lean; malformed bounds and failed
  semantic checks return nonzero status.
- Add checked-in acceptance and malformed-redirect command-line fixtures.

These executables are the fail-closed acceptance targets for the Rust regular
certificate producer. The producer connection and equality/nominal-root
extension remain pending.

## [0.3.113] – 2026-08-20

### Add the bounded regular HT cardinality wire

- Add a versioned JSON wrapper carrying the bounded regular graph certificate,
  authorized `(source,role,target,slot)` tuples, and cardinality definitions.
- Check every slot source, role, and target ID against the decoded base bounds.
- Reuse the proved cardinality-definition decoder for marker, role, filler,
  kind, and bound fields.
- Prove `DecodedRegularCardinalityCertificate.check_models`: successful decode
  and checker acceptance yield one interpretation modeling the exact ontology
  and all decoded cardinality definitions.
- Add native acceptance and out-of-range slot rejection regressions.

The regular HT trust boundary now covers role closure, existential witnesses,
and cardinality on equality-free completion graphs. Equality and nominal roots,
then the Rust producer connection, remain.

The full Lean build passes across 3,383 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.112] – 2026-08-20

### Add the executable regular HT cardinality checker

- Check minimum restrictions by enumerating finite node witnesses and requiring
  exact authorized slots for every `Fin bound` index.
- Check maximum restrictions by enumerating selections from the finite slot
  list. Every selection of `bound + 1` authorized slots must repeat a
  `(target,slot)` key.
- Prove any hypothetical injective semantic family of authorized maximum keys
  maps back to a rejected slot selection, establishing `HasAtMost`.
- Combine the regular base checker, zero-slot coverage, minimum/maximum checks,
  and simple-role validation in one executable `check`.
- Prove `check_models`: acceptance yields one interpretation modeling the exact
  ontology and all decoded cardinality definitions.
- Add native regressions accepting compatible minimum-one/maximum-one
  restrictions and rejecting an activated maximum-zero violation.

The maximum proof uses standard `Classical.choice` to select a slot-list index
for each semantic membership witness. No `sorryAx` is present. The bounded
cardinality JSON wire remains next.

The full Lean build passes across 3,382 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.111] – 2026-08-20

### Prove regular HT cardinality and simple-role integration

- Define `SyntacticallySimple`: no subrole, inverse, chain, or reflexive rule
  can introduce an edge for a designated number-restricted role.
- Prove syntactic simplicity implies `SimpleExact`, so every regular semantic
  edge of that role is a direct authorized path edge.
- Add an executable Boolean simplicity test over decoded role-rule lists and
  prove its soundness.
- Add `FiniteRegularCardinalityCertificate` with explicit authorized witness
  slots and complete cardinality definitions.
- Prove certificate validity yields one regular interpretation that models both
  the exact decoded ontology and every minimum/maximum cardinality definition.

The cardinality validity contract is semantic in this release. The next step is
the explicit Boolean minimum-slot and maximum-key checker, followed by its wire
decoder.

The full Lean build passes across 3,382 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.110] – 2026-08-20

### Add the bounded regular HT JSON wire

- Add JSON wire types for regular graph facts, redirects, role-cover edges,
  subroles, inverse roles, chains, reflexivity, normalized role clauses, and
  residual clauses.
- Decode every node, concept, role, and variable ID through a checked `Fin`
  bound before constructing certificate data.
- Require a positive node count and exactly one in-range redirect target per
  finite node.
- Prove `DecodedRegularCertificate.check_models`, connecting decoded checker
  acceptance to the exact regular-unravelling model theorem.
- Add native decoder regressions for a valid certificate, malformed redirect
  length, and out-of-range IDs.

Cardinality slots and equality/nominal roots are not yet fields of this wire.
The Rust HT producer also does not emit this format yet.

The full Lean build passes across 3,381 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.109] – 2026-08-20

### Add the executable regular HT certificate checker

- Add `FiniteRegularCertificate`, containing finite labels, edges,
  obligations, redirects, role-cover tuples, normalized role rules and clauses,
  and guarded residual clauses.
- Implement explicit Boolean checks for role authorization, guarded bodies,
  liftable heads, clashes, existential witnesses, redirect compatibility,
  direct/subrole/inverse/chain/reflexive cover closure, and residual discharge
  over every finite variable assignment.
- Prove local cover closure contains the complete inductive endpoint role
  relation.
- Prove `check_sound` and `check_models`: checker acceptance constructs an
  infinite regular unravelling that models the certificate's exact decoded
  ontology.
- Add native executable regressions showing an empty certificate accepts and a
  certificate omitting a required direct cover edge rejects.

The checker deliberately uses explicit finite loops rather than a classical
decision instance. Cardinality slots, equality/nominal roots, JSON decoding,
and the Rust producer connection remain to be added to this regular wire.

The full Lean build passes across 3,380 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.108] – 2026-08-20

### Reduce regular HT saturation to a finite endpoint certificate

- Define `EndpointRole`, the finite-node projection of regular path-role
  closure, and prove every semantic regular role edge projects into it.
- Define endpoint truth and discharge for residual HT clauses. Prove endpoint
  discharge lifts to infinite paths when residual heads are concepts or
  existential obligations; normalized role heads remain covered by v0.3.107.
- Define a certificate-supplied finite role-edge cover. Prove any
  over-approximation of endpoint role closure is sound for residual body
  matching: extra body matches can only make certification more restrictive.
- Prove `regularUnravelling_models_partition_of_cover`. Its saturation inputs
  quantify only over finite completion-graph nodes and a finite role cover;
  infinite paths occur solely in the constructed semantic model.

The next executable step is a decoded list representation and Boolean checker
for cover closure, residual assignment discharge, redirect compatibility, and
authorized witness slots, followed by the Rust producer connection.

The full Lean build passes across 3,379 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.107] – 2026-08-20

### Remove normalized role clauses from HT saturation evidence

- Define a typed normalized role-clause syntax for subroles, inverse roles,
  binary chains/transitivity, and reflexivity, together with its exact
  translation into HT clauses.
- Prove every authorized normalized role clause is modeled directly by the
  regular unravelling relation, without finite-fold or path-saturation evidence.
- Lift the result over lists of role clauses.
- Prove `regularUnravelling_models_partition`: an ontology partitioned into
  authorized role clauses and guarded residual clauses is modeled when only the
  residual partition satisfies the regular path-saturation contract.

This narrows the executable certificate payload to concept propagation,
existential/cardinality closure, blocking compatibility, and equality/nominal
conditions. Role hierarchy and chain clauses are semantic by construction.

The full Lean build passes across 3,379 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.106] – 2026-08-20

### Construct the regular HT ontology model

- Define path-level syntactic truth for concepts, full regular roles,
  existential obligations, and equality.
- Define regular discharge and saturation contracts over assignments into the
  infinite path domain, including role matches introduced by subroles,
  inverses, chains/transitivity, and reflexivity.
- Prove every path-level atom in a discharged head is semantically true.
  Existential obligations obtain fresh authorized path witnesses through the
  redirected completion graph.
- Prove `regularUnravelling_models_of_saturated`: every clash-free,
  witness-complete regular saturation of a guarded ontology is a genuine model
  of that ontology.

This establishes the semantic model endpoint missing from finite-fold
acceptance. The remaining HT work is to derive path-level saturation, redirect
compatibility, role rules, simplicity, and authorized slots from an executable
Rust completion-graph certificate, then handle equality and nominal roots in
that wire connection.

The full Lean build passes across 3,379 jobs. Rust reasoning code remains
unchanged from v0.3.101's complete release suite.

## [0.3.105] – 2026-08-20

### Construct regular HT role closure

- Define the regular unravelling role relation as the least inductive closure
  of authorized direct path edges under unary subroles, inverse-role bridges,
  binary chains/transitivity, and reflexivity.
- Prove each normalized role-rule family holds in the resulting interpretation
  directly from its closure constructor.
- Define `SimpleExact`: role closure adds no non-direct edge for a designated
  number-restricted role.
- Prove direct minimum-cardinality models lift into regular role closure without
  an extra premise, while maximum cardinalities lift under `SimpleExact`.
- Lift this simplicity bridge across the complete cardinality-definition list.

The remaining role work is executable decoding and validation of regular role
rules and simple-role declarations from the Rust wire. The full HT ontology
model theorem must additionally transfer concept and existential clauses across
the unravelling and handle equality/nominal roots.

The full Lean build passes across 3,379 jobs, and the locked Rust release check
passes. Rust reasoning code remains unchanged from v0.3.101's complete release
suite.

## [0.3.104] – 2026-08-20

### Prove regular HT cardinality satisfaction

- Define the finite authorized-key predicate for one path endpoint and role.
- Prove a finite `HasAtMost n` bound on authorized keys transfers to all direct
  semantic successors of the corresponding unravelled path.
- Combine authorized minimum witnesses and maximum key bounds into
  `unravelling_modelsCardinalityDef`, which proves the regular interpretation
  satisfies one complete cardinality definition.
- Lift the result to `unravelling_modelsCardinalityDefs`, certifying the entire
  decoded cardinality side channel from finite per-definition closure
  obligations.

The remaining cardinality interaction is the SROIQ simplicity boundary: roles
used by number restrictions must not gain extra successors through complex role
closure. Equality/nominal roots and the full ontology model theorem also remain.

The full Lean build passes across 3,379 jobs, and the locked Rust release check
passes. Rust reasoning code remains unchanged from v0.3.101's complete release
suite.

## [0.3.103] – 2026-08-20

### Bound regular HT successor slots

- Refine the v0.3.102 path domain with an explicit slot-admissibility relation.
  A path step and its direct semantic role edge now exist only when the finite
  certificate authorizes that `(source, role, target, slot)` tuple.
- Require existential and minimum-cardinality witness theorems to exhibit the
  corresponding authorized slots.
- Prove semantic direct successors inject into finite `(target-node, slot)`
  keys. Unravelling therefore introduces no extra direct successors beyond the
  authorized key set, reducing maximum-cardinality preservation to a finite
  checker bound on that set.

This refinement prevents unrestricted slot replication from violating at-most
restrictions. The full role interpretation still needs regular role-hierarchy
closure and its separate simplicity argument for number-restricted roles.

The full Lean build passes across 3,379 jobs, and the locked Rust release check
passes. Rust reasoning code remains unchanged from v0.3.101's complete release
suite.

## [0.3.102] – 2026-08-20

### Construct the regular HT path domain

- Define the regular unravelling domain of a blocked completion graph as typed
  successor paths. A redirect map selects the blocker node whose finite outgoing
  edges are replayed at each blocked path endpoint.
- Include an explicit natural-number witness slot in every path step. Reusing a
  finite graph node therefore creates a new semantic value, and different
  cardinality slots remain distinct.
- Prove every redirected existential obligation obtains a satisfying direct
  successor at strictly greater path depth.
- Prove a `Fin n` family of completion-graph witnesses induces an injective
  family of `n` semantic successors satisfying the requested filler literal.

These results are the first constructive part of the regular/unravelled HT model
required after v0.3.101 ruled out finite-fold completeness. Role-hierarchy
closure, maximum-cardinality preservation, equality/nominal roots, and the full
ontology-model theorem remain.

The full Lean build passes across 3,379 jobs, and the locked Rust release check
passes. Rust reasoning code is unchanged from v0.3.101, whose complete release
suite passed with 2,068 tests and 8 intentional ignores.

## [0.3.101] – 2026-08-20

### Align equality-aware folds and expose the regular-model boundary

- Copy incoming blocker-class edges in the equality-aware and
  cardinality-aware Rust certificate producers. Their outgoing-only behavior
  did not match the bidirectional Lean fold introduced in v0.3.99.
- Add a Rust regression covering both producers on a cyclic blocked branch.
- Add a Lean counterexample proving that full pairwise-signature equality does
  not make one-round finite folding closed under a binary role chain. The base
  endpoint is valid, but the fold creates a new chain grounding whose required
  head edge is absent, and the exact checker rejects it.
- State the resulting architecture accurately: finite folded models remain a
  sound acceptance path, while complete SROIQ certification needs a checked
  regular/unravelled model because inverse roles with counting do not have the
  finite-model property.

The full Lean build passes across 3,378 jobs. The locked Rust release suite
passes with 2,068 tests, 8 intentional ignores, all integration suites, and the
native Lean HT publication checker enabled. This milestone removes a concrete
Rust/Lean mismatch and mechanically rules out an invalid finite-fold
completeness argument.

## [0.3.100] – 2026-08-20

### Resume HT search after certificate rejection

- Move the native Lean check for an open HT decision candidate inside iterative
  deepening. A rejected finite fold is now inconclusive and doubles the node
  budget instead of escaping the search as a terminal publication error.
- Apply the retry to equality-free, equality-aware, and cardinality-aware
  decisions. Taxonomy cells inherit the same behavior through those decision
  procedures.
- Keep the outer publication check, so accepted evidence is independently
  checked again before it becomes a public result.
- Use collision-resistant per-process candidate files and fail explicitly at a
  configured node cap or integer overflow.

The full Rust release suite passes with 2,066 unit tests, 8 intentional ignores,
all integration suites, and the native Lean HT publication checker enabled.
This change prevents a rejected blocked fold from becoming a final answer. It
does not prove that repeated deepening eventually produces accepted evidence;
multi-edge role-chain closure remains part of the HT completeness work.

## [0.3.99] – 2026-08-20

### Make certified HT folds bidirectional

- Fix a concrete completeness defect in blocked-model materialization: copy
  incoming as well as outgoing blocker edges to the blocked node. Outgoing-only
  folds cannot preserve reversed role clauses such as `R(x,y) → S(y,x)`.
- Apply the correction to equality-free and equality-aware Lean folds and to
  both Rust certificate producers.
- Generalize exact edge provenance and all existing role/concept fold-transfer
  theorems across incoming and outgoing copied premises.
- Prove reversed role implications remain valid after the bidirectional fold.
- Add a Rust regression requiring an incoming blocker edge to be materialized.

The full Rust release suite passes with 2,066 unit tests, all integration suites,
and the native Lean HT checker enabled. This closes the single-edge inverse-role
fold shape; multi-edge role chains and equality/cardinality heads remain.

## [0.3.98] – 2026-08-20

### Preserve guarded concept propagation across pairwise folds

- Prove closed labels and closed role edges are invariant under equality-class
  replacement.
- Define the finite fold-label compatibility contract and prove equal complete
  equality-aware pairwise blocking signatures imply it.
- Prove pairwise folds preserve both central normalized propagation shapes:
  `R(x,y) ∧ A(y) → B(x)` and `R(x,y) ∧ A(x) → B(y)`.
- Derive each copied-edge case from exact edge provenance, evaluate the premise
  at the blocker, and transport the resulting signed concept label through the
  blocker/blocked signature equality.

The remaining role-sensitive fold cases are multi-edge role chains, reversed
role heads/inverse context, and equality/cardinality heads. The common
single-edge concept and role propagation forms are now covered.

## [0.3.97] – 2026-08-20

### Preserve role implications across equality-aware folds

- Prove exact provenance for every materialized fold edge: it is either a base
  edge or was copied from a base edge through a specific supplied blocker pair
  whose source lies in the blocker's equality class.
- Use that provenance to prove every base closed-role implication remains valid
  after folding. When a premise edge is copied, the corresponding base
  conclusion is copied back through the same fold.
- Correct the README's stale ELC statement: wire-v5 checker-backed production
  already supports certified residual compilation, NF3 witnesses, and
  canonical-model composition, while unchecked repair output remains excluded.

This closes sub-role and same-orientation role-bridge transfer. Multi-edge role
chains, inverse orientations, concept guards adjacent to copied edges, and
equality/cardinality heads remain in the role-sensitive HT fold proof.

## [0.3.96] – 2026-08-20

### Prove role-free equality-fold acceptance

- Prove materialized folds preserve equality-closure validation, quotient clash
  freedom, witness completion, and every closed fact from the base endpoint.
- Define the role-free-body fragment and prove adding fold edges cannot create
  a new true body in that fragment.
- Prove saturation preservation and executable fold acceptance for every valid
  equality endpoint whose clause bodies are role-free.

The remaining blocked-search proof is now limited to normalized clauses whose
bodies contain role atoms. Added fold edges can activate those bodies, so their
saturation requires the full pairwise blocker signature rather than generic
edge monotonicity.

## [0.3.95] – 2026-08-20

### Characterize equality-aware blocked-fold acceptance exactly

- Prove an equality-aware fold is accepted exactly when its materialized
  endpoint has a valid equality closure, guarded clauses, quotient clash
  freedom, completed witnesses, and quotient saturation.
- Add a direct acceptance theorem exposing those five concrete obligations.
- Extend the equivalence through minimum and maximum cardinality definitions:
  cardinality-aware fold checking succeeds exactly when the endpoint contract
  holds and its quotient model satisfies every definition.

These results make the remaining completeness boundary explicit. They do not
assume or claim that every runtime blocker preserves saturation; that result
must be proved for KM's normalized clause grammar and concrete pairwise fold.

## [0.3.94] – 2026-08-20

### Prove cardinality-aware HT SAT-checker completeness

- Prove the finite equality-quotient checker complete for activated minimum
  cardinality restrictions by selecting raw representatives for semantic
  quotient witnesses.
- Prove it complete for maximum restrictions by showing every enumerated
  `(n + 1)`-tuple either misses the successor predicate or is non-injective in
  the equality quotient.
- Establish exact `checkCardinalityDef` and `checkCardinalityDefs` equivalences
  with their semantic quotient-model contracts.
- Combine these results with equality-aware SAT-checker exactness, proving
  `checkEqSatWithCardinality = true` exactly when the finite endpoint is valid
  and its quotient model satisfies every cardinality definition.

All new results avoid `sorry` and `admit`; their axiom reports contain only
standard Lean quotient/classical principles. Concrete blocked-fold acceptance,
especially saturation preservation after folding, remains the next HT
completeness obligation.

## [0.3.93] – 2026-08-20

### Prove equality-aware HT SAT-checker completeness

- Define the exact semantic endpoint contract for an equality certificate:
  checked equality closure, guarded clauses, quotient clash freedom, witness
  completion, and saturation modulo the node equivalence.
- Prove closed-clash detection complete when the supplied representative paths
  correctly describe the equality closure.
- Prove every endpoint satisfying that contract is accepted by `checkEqSat`.
- Combine this with the existing soundness direction as
  `checkEqSat = true ↔ Valid`.
- Audit the new results without `sorry` or `admit`; their axiom reports contain
  only standard Lean quotient/classical principles.

This establishes the executable acceptance target for equality-aware folds.
The next acceptance milestone extends exactness through cardinality definitions
and proves concrete blocked endpoints satisfy these contracts.

## [0.3.92] – 2026-08-20

### Prove finite HT SAT-checker completeness

- Prove the converse of the finite HT SAT checker's existing soundness theorem:
  every guarded, clash-free, witness-complete, saturated finite endpoint is
  accepted by `checkSat`.
- Package both directions as `checkSat = true ↔ Valid`, so the executable
  checker is exact for its stated endpoint invariant.
- Lift checker completeness to blocked finite folds and state the exact four
  concrete obligations sufficient for fold acceptance: guarded clauses, clash
  freedom, witnesses after materializing blocker edges, and saturation.
- Audit the theorems without `sorry` or `admit`; their axiom reports contain
  only standard Lean quotient/classical principles.

This converts blocked-fold acceptance from a one-way trust boundary into a
provable target. The next HT obligation is deriving these four endpoint facts
from every concrete certified blocker output, followed by the analogous
equality/cardinality acceptance guarantees.

## [0.3.91] – 2026-08-20

### Use total certified search for every HT taxonomy cell

- Add a certification-only taxonomy-query decision boundary for concept
  satisfiability and ordered subsumption cells.
- Dispatch each query to equality-free, equality-aware, or
  distinct-cardinality iterative search from its exact root labels.
- Construct positive cells from the returned checked finite model and negative
  cells from the returned exhaustive refutation. No taxonomy verdict is read
  from the optimized `consistent` probe.
- Feed those independently decided cells into the existing Lean theorem for a
  complete square taxonomy matrix. Publication still requires both native Lean
  checkers to accept the global and matrix evidence.
- Keep inverse roles, nominals, and native ABoxes outside the certified HT
  fragment. Default and benchmark routes remain unchanged.
- Validate the full Rust suite (2,066 passed, 8 ignored) and all six HT
  publication integrations against the native global and taxonomy Lean
  checkers.

This removes the last optimized-tableau verdict oracle from checker-gated HT
global consistency and complete taxonomy publication on the certified fragment.

## [0.3.90] – 2026-08-20

### Use total certified search as the HT global verdict boundary

- Add one certification-only global decision API that dispatches to the proved
  equality-free, equality-aware, or distinct-cardinality iterative search for
  the exact normalized clause set.
- Make the production Lean-certified HT route obtain both its consistency
  verdict and checker-ready evidence from that total decision API. It no longer
  asks the optimized tableau for a verdict and attempts to certify it afterward.
- Keep publication fail closed through the existing native Lean checker. The
  default classification route and all benchmark paths remain unchanged.
- Correct stale HT documentation: occupied canonical witness addresses and
  equality/cardinality frontier termination are already proved. Inverse roles,
  nominals, native ABoxes, and the taxonomy probe loop remain explicit
  certification obligations.
- Validate the full Rust suite (2,066 passed, 8 ignored) and all six HT
  publication integrations against the native global and taxonomy Lean
  checkers.

This connects the total sound-and-complete HT global decision search to the
runtime trust boundary for its certified fragment.

## [0.3.89] – 2026-08-20

### Prove checked distinct-cardinality HT search total

- Generalize the finite rooted-address and iterative-doubling theorem to an
  arbitrary finite witness-slot type.
- Give ordinary existential witnesses and minimum-cardinality witnesses
  distinct tagged slots. Minimum siblings retain their definition and witness
  indices, so the checked address document cannot collapse them.
- Add an executable Lean cardinality-frontier checker and make malformed,
  duplicate, or inconsistent runtime frontier evidence fail closed.
- Prove that checked cardinality frontiers cannot persist through KM's
  doubling schedule.
- Make certification-only blocking, labels, role reads, minimum expansion, and
  maximum merging equality-quotient aware. A blocked open state copies all
  quotient-visible blocker edges before the existing finite-model checker
  accepts it.
- Prove that acceptance of a finite equality fold by the cardinality checker
  yields a model of both the exact normalized ontology and its decoded
  distinct-cardinality definitions.
- Add native-checker regressions for distinct minimum siblings and a cyclic
  minimum-cardinality ontology.
- Validate all 3,378 Lean jobs and the full Rust suite: 2,066 library tests
  passed, 8 ignored benchmarks, and every integration suite passed.

This closes total sound and complete decision search for the checker-gated
distinct-cardinality HT fragment. The default classification route is
unchanged.

## [0.3.88] – 2026-08-20

### Prove equality-aware iterative-deepening totality

- Make certification-only equality frontiers retain the exact rooted witness
  addresses reconstructed from Rust's creation-parent metadata. Invalid or
  duplicate addresses now fail closed instead of entering another round.
- Extend Lean's checked equality outcome with the independently checked
  frontier document.
- Prove that equality-aware expanded paths cannot exceed the finite quotient
  pairwise-signature vocabulary.
- Prove that checked equality frontiers cannot persist through KM's doubling
  schedule. Some round therefore returns a checked SAT quotient model or a
  checked UNSAT refutation for the exact normalized ontology.
- Add a runtime regression checking the one-node equality frontier's exact
  rooted address.
- Validate all 3,377 Lean jobs and the full Rust suite: 2,064 library tests
  passed, 8 ignored benchmarks, and every integration suite passed.

Together with v0.3.87's checked equality fold, this closes total sound and
complete decision search for the certified equality-aware HT fragment.
Distinct-cardinality blocking and totality remain separate obligations.

## [0.3.87] – 2026-08-20

### Check equality-aware finite blocking folds

- Add an equality-quotient pairwise blocker to certification-only HT search.
  It compares equality-closed node labels, predecessor labels, and role sets in
  both predecessor directions.
- Track exact witness ancestry during equality search and stop expanding an
  unwitnessed obligation only when an ancestor has the same full quotient
  signature.
- Materialize every outgoing edge visible at the blocker's equality class at
  the blocked node. The ordinary executable Lean equality checker still checks
  all ontology groundings, clashes, equality closure, and witness obligations,
  so an incorrect proposed fold cannot publish SAT.
- Add `FiniteEqFoldCertificate` in Lean and prove that every accepted fold has
  a model of the exact unchanged ontology, without assuming that the supplied
  fold relation is valid.
- Add a cyclic existential regression that terminates through quotient-aware
  pairwise blocking and is accepted by the native Lean checker.
- Validate the release with all 3,377 Lean build jobs and the complete Rust
  suite: 2,064 library tests passed, 8 ignored benchmarks, and every integration
  suite passed, including the issue #3 soundness regression.

This closes checked finite-model folding for equality-aware HT search.
Cardinality-aware blocking still needs a stronger signature preserving apart
and number-restriction context before its frontier termination can be closed.

## [0.3.86] – 2026-08-20

### Bound equality-quotient blocking signatures

- Align Rust equality and distinct-cardinality clause satisfaction with Lean's
  existing closed-state semantics: concepts, roles, and existential obligations
  are now read modulo the complete node equivalence relation. Equality-free
  search and the already quotient-aware clash check remain unchanged.
- Add a regression where concept, role, obligation, and clash facts are visible
  through equality closure.
- Define Lean's full equality-quotient pairwise blocking signature from closed
  node and predecessor labels plus closed forward and backward role sets.
- Prove equal signatures preserve the full closed predecessor context.
- Prove every overlong equality-aware predecessor path repeats a quotient
  signature, and every path with injective signatures is bounded by the finite
  signature vocabulary.

These results establish the finite combinatorial depth bound needed by
equality-aware blocking. They do not yet prove that the concrete Rust fold
refines a sound equality/cardinality blocking rule, so equality/cardinality
frontier totality remains open.

## [0.3.85] – 2026-08-20

### Check equality and cardinality open-leaf models

- Preserve the exact active-node equality quotient when bounded equality or
  distinct-cardinality search reaches a saturated open leaf.
- Add certification-only equality and cardinality global decision APIs. They
  publish SAT only through the existing executable Lean quotient-model checks,
  publish UNSAT only through exhaustive checked refutations, and leave node
  frontiers inconclusive.
- Serialize open leaves with their active node count rather than the larger
  allocation budget, excluding unused blank nodes from the finite model.
- Prove in Lean that accepted equality SAT leaves have a nonempty model and
  accepted cardinality SAT leaves have a nonempty model satisfying the exact
  decoded cardinality definitions.
- Compose those SAT theorems with the existing checked-closure theorems into
  typed decision outcomes whose only inconclusive constructor is `frontier`.
- Test equality-free, equality, and cardinality SAT/UNSAT decision evidence
  through the native Lean checker.

This completes checked terminal semantics for bounded equality and cardinality
search. Total certification still requires proving that equality/cardinality
frontiers cannot persist under iterative deepening.

## [0.3.84] – 2026-08-20

### Separate bounded cardinality-aware HT outcomes

- Replace the distinct-cardinality refutation search's `Option` plus mutable
  node-cap flag with explicit closed, open-branch, and frontier outcomes.
- Preserve those outcomes through disjunctive heads, existential witnesses,
  minimum-cardinality expansion, and maximum-cardinality merge branches.
- Retry iterative deepening only after a genuine frontier and decline directly
  on an open branch.
- Add a Rust regression covering all three outcomes.
- Define the matching Lean outcome boundary and prove that a checked
  distinct-cardinality closure excludes every nonempty model of the exact
  ontology and cardinality definitions.

Open cardinality branches and frontiers remain deliberately inconclusive.
Their model extraction and equality-aware blocking termination are still open
certification obligations.

## [0.3.83] – 2026-08-20

### Separate bounded equality-aware HT outcomes

- Replace the equality-refutation search's ambiguous `Option` plus mutable
  node-cap flag with explicit closed, open-branch, and frontier outcomes.
- Propagate open branches and exhausted node budgets independently through
  disjunctive and existential recursion, so iterative deepening retries only a
  genuine frontier.
- Add a Rust regression covering all three outcomes.
- Define the matching typed Lean outcome boundary and prove that every checked
  closed equality refutation excludes a nonempty model of the exact ontology.
  The theorem deliberately leaves open branches and frontiers inconclusive.

This removes an unsafe control-flow ambiguity but does not yet certify total
equality-aware search. Equality-aware model extraction, blocking termination,
and cardinality-search totality remain subsequent milestones.

## [0.3.82] – 2026-08-20

### Complete the checked equality-free HT decision composition

- Define the exact checked outcome contract for each equality-free doubling
  round: finite SAT certificate, finite UNSAT refutation, or checked rooted
  address frontier.
- Prove SAT terminals have a nonempty model of the exact normalized ontology.
- Prove empty-root UNSAT terminals exclude every nonempty model of that
  ontology.
- Prove that any run returning one checked outcome per round must reach a
  conclusive round: assuming only frontiers contradicts the checked finite
  address bound for `8 * 2^round`.
- Return the semantics of the actual conclusive outcome, rather than using an
  unrelated classical SAT/UNSAT excluded-middle argument.

This completes the typed checked-decision composition for equality-free HT.
The next HT milestone extends total certification across equality and
cardinality search.

## [0.3.81] – 2026-08-20

### Check the concrete equality-free HT frontier refinement

- Add an executable Lean frontier checker for untrusted rooted witness paths.
- Decode natural-number role and concept identifiers into finite types, reject
  malformed counts, enforce the exact full-signature depth bound, and require
  pairwise-distinct rooted addresses.
- Prove that checker acceptance supplies the injective `WitnessAddress` map
  consumed by the iterative-deepening theorem.
- Compose the wire theorem with KM's `8 * 2^round` schedule, proving that a
  fixed-vocabulary sequence of full checked frontiers cannot persist forever.
- Serialize the concrete Rust frontier in that exact wire format and fail
  closed before returning a frontier if its capped exact cardinality check
  fails.
- Verify that Lean accepts a real cyclic frontier and rejects a duplicate
  address. The exact Rust cardinality routine is tested at four boundaries.

This closes the concrete outer-frontier refinement for equality-free HT.
Equality/cardinality HT and the remaining complete-runtime composition remain
separate certification milestones.

## [0.3.80] – 2026-08-20

### Bound equality-free HT iterative frontiers by rooted addresses

- Record every certification-only existential witness step as its parent,
  role, and signed filler literal.
- Reconstruct each full bounded frontier as pairwise-distinct rooted witness
  addresses. Malformed metadata and duplicate addresses fail closed instead
  of producing a verdict.
- Prove in Lean that injective concrete node addresses are bounded by the
  finite `WitnessAddress` universe.
- Prove that KM's node budgets `8 * 2^round` eventually exceed every such
  finite universe, so frontiers satisfying the concrete refinement condition
  cannot persist through every round.
- Test both the one-node frontier and a two-node cyclic prefix before pairwise
  blocking produces a finite checked model.

This establishes the outer cardinality argument used by the equality-free
decision loop. The remaining refinement work must connect the concrete Rust
frontier fields and blocking signatures to their typed Lean counterparts;
equality and cardinality certification remain separate.

## [0.3.79] – 2026-08-20

### Compose equality-free HT SAT and UNSAT evidence publication

- Add a certification-only equality-free decision API that runs the concrete
  first-obstruction search and returns a Boolean only with checker-ready
  evidence.
- Publish closed trees through the existing UNSAT refutation wire.
- Publish blocked open leaves by materializing their finite fold through the
  existing SAT wire.
- Keep `Frontier` strictly internal: mode 6 deepens, while an explicit
  diagnostic cap declines without a verdict.
- Reject equality and cardinality inputs at this equality-free boundary.
- Verify both sides through the native Lean checker: a cyclic existential
  ontology returns SAT with a checked finite model, and an empty-head ontology
  returns UNSAT with a checked refutation.

The remaining equality-free task is the concrete termination/refinement proof
for this loop. Equality and cardinality certification remain separate.

## [0.3.78] – 2026-08-20

### Add checked blocked terminals to equality-free HT evidence search

- Track existential creation predecessors in the certification-only
  equality-free refutation state.
- Detect ancestor blocking with the exact signed full pairwise signature used
  by Lean: node label, predecessor label, forward predecessor roles, and
  backward predecessor roles.
- Saturate all clause groundings before skipping blocked existential sources;
  continue any unblocked obligations instead of treating one blocked source as
  a terminal.
- Return blocked open leaves with their complete labels, edges, obligations,
  node count, and deduplicated `(blocked, blocker)` fold plan.
- Materialize each fold as ordinary finite edges and emit an untrusted SAT
  candidate for the existing Lean checker.
- Verify adversarial signature differences and a cyclic existential model. The
  native Lean checker accepts the three-node cycle with fold `(2, 1)`.

The standalone UNSAT API still declines on an open leaf. Total-route
composition must connect this checked open candidate to SAT publication and
prove that every non-frontier terminal is conclusive.

## [0.3.77] – 2026-08-20

### Derive the finite equality-free HT decision capstone

- Specialize exhaustive finite search to the exact clause-first
  `FirstObstructionStep` policy used by the Rust producer.
- Derive strict growth from absent head assertions and fresh witness creation,
  rather than accepting it as an external premise.
- Derive parent refutation from the semantic HT branch and witness
  constructors, rather than accepting child closure as an external premise.
- Conclude that the finite root is refuted or the exact ontology has a checked
  model.
- Add a regression demonstrating that the current standalone Rust refutation
  producer is still unblocked and therefore reaches a bounded frontier on a
  satisfiable existential cycle. This records the remaining runtime-totality
  gap instead of assuming iterative deepening alone closes it.

The next runtime milestone must enumerate the finite blocked search or extract
certified evidence from the blocked decision run.

## [0.3.76] – 2026-08-20

### Formalize the equality-free HT first-obstruction policy

- Define the exact transition policy used by the Rust refutation producer:
  choose an undischarged clause before an existential obligation, branch over
  every absent head, and materialize a witness only when no clause step exists.
- Prove that every such producer step is a semantic `ExhaustiveStep`.
- Prove that every child generated by either transition strictly grows the
  finite guarded-fact state, supplying the termination measure expected by the
  exhaustive-search theorem.

The remaining equality-free work is iterative-frontier termination and the
total SAT/UNSAT publication composition. Equality and cardinality remain
separate later milestones.

## [0.3.75] – 2026-08-20

### Separate bounded equality-free HT search outcomes

- Replace the equality-free UNSAT producer's ambiguous `Option` plus mutable
  node-cap side channel with explicit `Closed`, `Open`, and `Frontier` results.
- Propagate open branches and bounded frontiers distinctly through clause and
  witness recursion; only a frontier triggers iterative deepening.
- Test the three producer outcomes independently.
- Define the matching bounded-search outcome in Lean and prove that every
  conclusive result supplies either a refutation or a checked model, while the
  frontier remains explicitly inconclusive.

Equality and cardinality refutation producers retain their separate search
implementations and are not covered by this milestone.

## [0.3.74] – 2026-08-20

### Connect HT predecessor paths to the blocking-depth bound

- Check directly, before certified SAT publication, that every unblocked rooted
  predecessor path has pairwise-distinct full bidirectional blocking
  signatures.
- Keep this check certification-only and fail closed on a repeated signature.
- Prove in Lean that an injective signature map over a path of edge depth `d`
  implies `d` is strictly below the finite role-blocking signature cardinality.

This supplies the cardinality argument behind finite witness addresses without
computing the signature cardinality at runtime. Exact refinement of the UNSAT
transition enumerator remains the next equality-free HT task.

## [0.3.73] – 2026-08-20

### Compose exhaustive HT search with checked blocked models

- Define a checked-fold terminal proposition over the exact finite ontology.
- Prove that any accepted fold supplies a model of that unchanged ontology,
  independently of the producer's blocker choices.
- Prove a finite exhaustive-search capstone whose terminal leaves may carry
  checked blocked models: the root is refuted, or search reaches a leaf with an
  independently checked model.

This connects search totality to finite model folding without requiring blocked
raw states to be witness-complete. The concrete transition enumerator and the
strict blocking-depth premise still require runtime refinement.

## [0.3.72] – 2026-08-20

### Check rooted HT witness-address refinement

- Record each certified equality-free HT node as either a distinct root or the
  exact `(role, filler)` slot used for existential creation.
- Reconstruct rooted paths before certificate publication and fail closed on
  missing metadata, duplicate addresses, malformed roots, noncanonical child
  creation, or an occupied obligation slot lacking its exact edge and filler.
- Allocate this metadata only in `Ht::new_certified`; default and benchmark node
  layouts remain unchanged.
- Define the corresponding concrete-state lifting and address-refinement
  proposition in Lean, and prove that it establishes the finite
  `ObligationAddressInvariant` used by exhaustive equality-free HT search.

This does not yet complete blocked-search refinement. The next proof must relate
blocked obligations to finite model folding and show that every expandable
unwitnessed source lies strictly below the signature-depth bound.

## [0.3.71] – 2026-08-20

### Distinguish roots in finite HT node addresses

- Extend the finite blocked-address universe with an explicit finite root
  identity, so separate roots no longer share the same empty path.
- Prove that successor extension preserves the root identity and that an unused
  rooted extension is fresh.
- Generalize canonical obligation addressing and exhaustive equality-free HT
  transitions to the rooted universe.

The remaining Rust refinement must record each generated node's root and
canonical successor-slot path and check this correspondence before publishing
certified evidence.

## [0.3.70] – 2026-08-20

### Derive finite HT fresh supply from canonical obligation addresses

- Define equality-free witness slots as exact `(role, filler)` obligation keys
  and use them to form finite role-blocked node addresses.
- State the concrete address invariant: an obligation's canonical child is
  either unused or already connected to its source with the required label.
- Prove that any unwitnessed obligation under this invariant has a fresh finite
  child address.
- Discharge the abstract fresh-supply premise of exhaustive equality-free HT
  transitions directly from the address invariant.

The remaining runtime refinement must prove that Rust's equality-free
enumerator establishes and preserves this invariant. Cardinality successors
will require an additional finite ordinal in each witness slot.

## [0.3.69] – 2026-08-20

### Prove the finite blocked-address fresh-witness criterion

- Define the exact active-node set induced by labels, both role-edge endpoints,
  and existential obligations.
- Prove a node is fresh exactly when it is absent from that set, and prove a
  fresh target exists whenever active nodes do not fill the finite universe.
- Define extension of a role-blocked path by one finite successor slot and prove
  the extension remains within the signature depth bound.
- Prove that an unused obligation-specific extension is a valid fresh witness
  target.

The remaining tree invariant must show that an unwitnessed obligation's exact
extension is unused, or that an already-used extension discharges it.

## [0.3.68] – 2026-08-20

### Refine finite HT search to exact branch and witness transitions

- Define the exact finite guarded-fact representation of HT labels, role edges,
  and existential obligations, with both round-trip theorems.
- Prove that asserting an absent branchable head strictly grows this finite
  state and that materializing a fresh existential witness does the same.
- Define the two exact exhaustive transition shapes: one child per branchable
  head atom and one child for a fresh witness.
- Prove that refuting every enumerated child constructs the corresponding
  `Refutes` parent, then specialize finite-search completeness directly to the
  guarded-fact representation without an abstract decoder.
- Prove every equality-free undischarged or unwitnessed obstruction has one of
  these transition shapes when a fresh blocked address is available.

The remaining equality-free runtime premise is the concrete blocked-address
fresh supply and correspondence between Rust's enumeration and these exact
finite transitions.

## [0.3.67] – 2026-08-20

### Prove finite exhaustive HT search completeness

- Define strict finite-state growth by addition of branch facts and prove it is
  well-founded using the number of facts remaining in the finite vocabulary.
- Prove a generic exhaustive-search theorem: every such search closes its root
  or reaches an open terminal leaf.
- Specialize the theorem to guarded HT semantics. If the transition enumerator
  exposes every terminal obstruction and combines exhaustive closed children
  with `Refutes`, the root has a refutation or a reachable canonical model of
  the exact ontology.

The remaining runtime refinement must instantiate the transition assumptions
for Rust's concrete clash, head-branch, and fresh-witness updates.

## [0.3.66] – 2026-08-20

### Connect certified mode-6 expansion to the finite signature bound

- Prove that strictly increasing child identifiers plus refusal to expand an
  earlier-signature duplicate exclude every overlong all-expanded HT path.
- Add a fail-closed Rust check for those exact mode-6 predecessor and expansion
  invariants before SAT evidence is serialized.
- Disable cross-query SAT caches in `Ht::new_certified`; cache-only blockers do
  not provide the in-run witness required by the refinement theorem.
- Test both an accepted blocked leaf frontier and rejection of a retained child
  below a blocked node.

For equality-free ALC(H), where labels do not propagate from children back to
parents, the terminal check is also the expansion-time invariant. Inverse-role,
equality, and cardinality refinements still require their stronger dynamic or
indirect-blocking correspondence.

## [0.3.65] – 2026-08-20

### Derive a finite HT node universe from role-sensitive blocking

- Define blocked node addresses as finite successor-slot paths bounded by the
  complete pairwise blocking-signature vocabulary.
- Construct the corresponding `Fintype` instance and prove that its universal
  node set is finite.
- Connect the role-sensitive path bound to the finite-node premise used by the
  existing strict branch-progress theorem.

This closes the abstract finite-node step. A runtime refinement must still show
that certified Rust mode 6 represents each generated node by one of these
bounded addresses and preserves that representation across branch updates.

## [0.3.64] – 2026-08-20

### Remove artificial HT UNSAT evidence limits

- Replace eager assignment-vector construction and its one-million-assignment
  cutoff with lazy, exhaustive row-major enumeration using memory linear in the
  number of variables.
- Iteratively deepen the certified full-pairwise refutation node frontier only
  when search reaches it. A branch that is open without touching the frontier
  still declines immediately.
- Preserve `KM_HT_LEAN_UNSAT_NODES` as an explicit, fail-closed diagnostic
  limit for reproducible tests.
- Exercise a certified existential refutation requiring eleven nodes, beyond
  the historical default frontier of eight.

This removes implementation cutoffs from certified UNSAT evidence production.
It does not yet prove that every unsatisfiable input in the supported HT
fragment has a finite refutation accepted by the producer; connecting blocked
runtime search to that totality statement remains open.

## [0.3.63] – 2026-08-20

### Connect certified HT to finite role-sensitive blocking

- Define the full pairwise blocking signature in Lean: the blocked node's
  signed label, its predecessor's signed label, and the sets of roles connecting
  them in both directions.
- Prove that equal signatures preserve all four semantic components and yield a
  valid signed-label blocker.
- Prove that every predecessor path longer than the finite full-signature
  vocabulary contains an earlier exact pairwise blocker.
- Add certification-only Rust blocking mode 6, which uses the same full signed
  bidirectional signature and only direct blockers. It does not use mode 4's
  indirect inverse-role optimization, so every suppressed node has an explicit
  finite fold witness.
- Make `Ht::new_certified` select mode 6. SAT evidence materializes each direct
  blocker continuation as ordinary graph edges, after which the existing Lean
  checker still validates every witness and guarded grounding without trusting
  the blocker choice.
- Keep all default and benchmark blocking modes unchanged.

This connects certified SAT production to the finite role-sensitive blocking
vocabulary. A complete Rust refinement still needs checked exhaustive
obstruction enumeration for UNSAT branches; the independent refutation producer
retains its fail-closed node cap.

## [0.3.62] – 2026-08-20

### Prove the HT terminal-state model dichotomy

- Define the three exhaustive reasons a guarded HT branch is not a terminal
  open model: a complementary-label clash, an existential obligation without a
  witness, or a guarded clause grounding whose head is not discharged.
- Prove that absence of those obstructions yields clash freedom, witness
  completeness, and ontology saturation.
- Compose those properties with the canonical-model theorem, proving that an
  exhaustive obstruction-free terminal state models the exact ontology.
- Prove the terminal dichotomy: every state exposes one of the three next
  obstructions or its canonical interpretation is already a model.

Together with v0.3.60's finite blocking-signature depth and v0.3.61's finite
strict-progress traces, this completes the abstract finite-search termination
and terminal-model argument. The remaining HT totality work is a refinement
proof connecting Rust's role-sensitive blocking and obstruction enumeration to
this abstract search.

## [0.3.61] – 2026-08-20

### Prove finite progress for blocked HT evidence search

- Define the finite branch-fact vocabulary shared by ordinary,
  equality-aware, and cardinality-aware HT evidence search: signed labels,
  role edges, existential obligations, equalities, apartness facts, and
  minimum-expansion markers.
- Prove that no infinite sequence of strict monotone branch states exists once
  blocking bounds the node universe.
- Prove that the complete family of duplicate-free recursive progress traces is
  finite. This covers every branch-local search path, including first-class
  minimum and maximum cardinality steps.
- Enforce the formal strict-progress premise in release Rust builds at every
  recursive certificate transition. Certificate generation aborts if a clause
  branch, witness, equality, minimum, or maximum step recurses without adding a
  finite branch fact.

This establishes branch-local termination under a finite blocked node universe.
The remaining HT totality obligation is the runtime refinement showing that
blocking always supplies that finite universe and that every terminal search
state is either a checked model or a closed refutation.

## [0.3.60] – 2026-08-20

### Prove the finite HT blocking-signature bound

- Represent each finite HT node label as the complete set of signed concept
  literals used by equality and subset blocking.
- Prove by finite pigeonhole that every branch path longer than the number of
  possible signed labels contains an earlier exact-label blocker. Exact label
  repetition is a valid subset-blocking candidate, so this gives the finite
  depth bound for the certified finite signature.
- Prove that moving a blocked node's signed concept facts to that blocker
  preserves their truth in the canonical interpretation.
- Compose this bound with the existing fail-closed finite-fold boundary: role
  edges, existential witnesses, and guarded-clause saturation are still
  accepted only after the ordinary finite-model checker validates the fully
  materialized graph.

This release proves the abstract finite signature bound and concept-label
folding lemma. It does not yet claim that every Rust HT execution follows the
formal blocking transition or always emits finite evidence; that refinement is
the next termination milestone.

## [0.3.59] – 2026-08-20

### Certify complete HT taxonomies with cardinality definitions

- Define concept-status and subsumption decisions over the combined ontology
  and cardinality-definition semantics, then require one decision for every
  named concept and every ordered named pair.
- Add a bounds-checked taxonomy wire with one shared ontology and one shared
  cardinality-definition list. Query cells carry only their equality state,
  evidence, and optional ordinary or distinct-aware refutation tree, so no cell
  can substitute different bounds or axioms.
- Prove that every accepted finite matrix yields a complete cardinality-aware
  taxonomy. Missing rows, missing cells, duplicate named concepts, misplaced
  query evidence, malformed definitions, and rejected models all fail closed.
- Transfer the complete taxonomy through checked body-equality normalization
  and preprocessing equivalence while preserving the shared cardinality
  definitions.
- Extend the native taxonomy checker with direct version-5 and normalized
  version-6/7 documents.
- Make Rust produce the shared matrix from its per-query cardinality models and
  refutations, verify shared fields across all cells, and publish classification
  results only after both global and taxonomy Lean checkers accept them.
- Add native-decision malformed-matrix tests and an end-to-end normalized
  `tableau_cli` test using first-class cardinality side data.

This release certifies complete cardinality taxonomies when the finite HT
searches terminate and produce evidence. A general HT termination and total
evidence-production proof remains the next HT milestone.

## [0.3.58] – 2026-08-20

### Produce and check global HT cardinality certificates

- Add a Rust producer for finite distinct-aware cardinality refutations that
  composes ordinary clause branching and existential witnesses with minimum,
  maximum, equality, and equality/apart closure steps.
- Add positive equality-quotient cardinality evidence for satisfiable global
  searches. The same cardinality wrapper covers non-subsumption and
  satisfiable-concept evidence produced by the query APIs.
- Add a standalone cardinality checker and teach the general HT checker to
  recognize direct cardinality documents.
- Prove that checked cardinality evidence transfers through body-equality
  normalization and the certified preprocessing pipeline to the source
  ontology. Normalized cardinality documents use the existing version-3 and
  version-4 source-aware wrappers.
- Permit checker-gated publication of global HT consistency results with
  first-class cardinality side data. Complete taxonomy publication remains
  fail-closed until every cardinality query cell is composed into the checked
  taxonomy matrix.
- Test direct SAT evidence, a mixed branch/minimum/maximum/apart pigeonhole
  refutation, and an end-to-end normalized `tableau_cli` result against the
  native Lean checkers.

This release proves the soundness of accepted global cardinality certificates
and connects their production to the runtime. It does not yet prove HT search
termination or complete cardinality-taxonomy evidence production.

## [0.3.57] – 2026-08-20

### Compose cardinality refutations with ordinary HT rules

- Extend the distinct-aware cardinality semantics with equality refutations,
  explicit concept clashes, exhaustive clause branching, and existential
  witness materialization.
- Prove that assigning an existential witness to a fresh node preserves every
  previously recorded apart pair.
- Extend the finite checker with exact apart-preserving branch transitions and
  distinct-fresh witness checks.
- Extend the bounds-checked wire tree with equality, clash, branch, and witness
  nodes, allowing these rules to compose with minimum and maximum cardinality
  rules in one checked refutation.
- Add native tests for ordinary branch and witness recursion through the public
  distinct-aware wire checker.

This release certifies supplied mixed ordinary/cardinality HT refutations. It
does not yet prove HT termination or guarantee that the Rust reasoner produces
such evidence for every closed search.

## [0.3.56] – 2026-08-20

### Certify first-class HT cardinality evidence and pigeonhole closure

- Define exact arbitrary-domain semantics for HT minimum and maximum
  cardinality definitions without a unique-name assumption.
- Check positive SAT, non-subsumption, and satisfiable-concept evidence against
  the canonical equality quotient, including exhaustive finite assignments for
  each active cardinality definition.
- Prove the maximum rule sound: `n+1` qualifying successors under `≤n R.C`
  force an exhaustive equality-merge branch.
- Prove simultaneous `≥n R.C` witness materialization sound and preserve the
  injectivity of its fresh witness family.
- Add an explicit apart relation so minimum-witness distinctness survives later
  equality reasoning. Equality closure meeting an apart pair is a checked
  contradiction, not a unique-name assumption.
- Prove the general pigeonhole closure for active `≥n+1 R.C` and `≤n R.C`.
- Add finite, depth-indexed certificate checkers and bounds-checked JSON wire
  decoders for minimum, maximum, equality/apart, and cardinality refutation
  trees.
  The apart transition is compared extensionally over every finite node pair.
- Add native tests accepting a complete `≥2 R.C` plus `≤1 R.C` public wire
  certificate and rejecting missing apart information and malformed child
  matrices.

This release certifies cardinality evidence that is supplied to the Lean
checker. It does not yet prove HT termination or that the Rust reasoner always
emits a certificate; those remain requirements of the complete certification
objective.

## [0.3.55] – 2026-08-20

### Check role-chain and transitivity source axioms directly

- Restore every typed `R1∘R2⊑R` side-data entry as the exact clause
  `R1(x,y) ∧ R2(y,z) → R(x,z)` on the Lean-certified HT path.
- Restore every typed transitive-role entry as the exact clause
  `R(x,y) ∧ R(y,z) → R(x,z)`.
- Run these source clauses through ordinary HT branching instead of trusting
  the optimized role-automaton marker compilation. The existing Lean finite
  model and refutation checkers therefore verify the original role semantics
  directly for SAT, UNSAT, and complete-taxonomy evidence.
- Keep the optimized side-data implementation unchanged on the ordinary
  performance route. Only certification requests select the exact source-clause
  path.
- Add Rust reconstruction tests, a chain-dependent refutation accepted by the
  native Lean checker, and an end-to-end complete-taxonomy test containing both
  a role chain and a transitivity axiom.

This release removes the role-chain/transitivity side-data exclusion from the
HT certificate gate. It certifies evidence that terminates and is emitted; a
general termination and evidence-production proof remains part of the complete
HT certification objective.

## [0.3.54] – 2026-08-20

### Check HT trigger absorption and contrapositives from the source ontology

- Add proof-producing wire decoders for the exact trigger-absorption pass. The
  checker requires one decision per source clause, checks retained clauses by
  equality, bounds-checks every identifier, and reconstructs absorbed clauses
  from a checked positive/negative head partition.
- Add proof-producing contrapositive decoding. Every appended clause carries a
  bounds-checked source-clause index and exact selected, left, and right literal
  split. Lean reconstructs the target and proves that its source belongs to the
  absorbed ontology.
- Compose trigger absorption, contrapositive extension, and equality-premise
  normalization in one executable source-equivalence checker. Truncated output,
  fabricated source indices, wrong partitions, wrong splits, and mismatched
  intermediate ontologies are rejected.
- Add individual and complete-taxonomy wire version 4. Both transfer accepted
  SAT, UNSAT, concept, subsumption, and complete-matrix evidence back to the
  original source ontology through the checked preprocessing equivalence.
- Make Rust retain and serialize exact preprocessing evidence. Rust-produced
  individual and complete-taxonomy documents pass their native Lean checkers;
  tampered contrapositive evidence is rejected.
- Keep certificate publication fail-closed when later clause-changing
  optimizations invalidate the recorded correspondence. `KM_HT_HARVEST` and
  the previously excluded inverse, nominal, native-ABox, chain, and unsupported
  cardinality paths remain outside this certificate route.

This release closes the source-correspondence gap for HT trigger absorption and
clash contrapositives. It does not prove that every HT search terminates or
produces finite evidence, and it does not certify the complete SROIQ runtime.

## [0.3.53] – 2026-08-19

### Cover interleaved HT trigger-absorption heads

- Generalize the trigger-absorption certificate so the original clause head
  may interleave positive and negative concept literals in any order, exactly
  as Rust preserves them.
- Require a checked permutation between the original head and its negative and
  positive partitions. The semantic proof uses this permutation in both
  directions, so it neither assumes nor trusts a physical reorder.
- Add a regression proof for the concrete interleaving `P₀ ∨ ¬N ∨ P₂`, whose
  absorbed form is `N → P₀ ∨ P₂`.

This corrects an overly narrow proof-object shape in v0.3.52. The theorem was
sound for every certificate it admitted, but it did not cover every mixed-head
ordering accepted by Rust. Runtime preprocessing certification remains
fail-closed pending its executable correspondence checker.

## [0.3.52] – 2026-08-19

### Prove semantic preservation of HT clause preprocessing

- Prove that trigger absorption preserves clause satisfaction in both
  directions, including mixed positive and negative heads and all-negative
  heads that become clash clauses.
- Lift trigger absorption to an exact order-preserving ontology
  transformation whose clauses are either retained or carry an explicit
  absorption proof.
- Prove that every same-variable concept-clash contrapositive generated by HT
  follows from its source clause, and that appending any fully witnessed list
  of such clauses preserves the ontology's models.
- Compose trigger absorption, contrapositive extension, and the existing
  body-equality normalization into one model-equivalence theorem matching the
  preprocessing order in `Ht::new`.
- Audit the new declarations: they contain no `sorry` or `admit`, and Lean
  reports only its standard propositional, classical-choice, and quotient
  axioms.

This release establishes the semantic proof layer for HT preprocessing. The
runtime certificate remains fail-closed for these optional transformations
until an executable decoder checks Rust's exact preprocessing evidence. It
does not claim complete HT termination, evidence production, or full KM
certification.

## [0.3.51] – 2026-08-19

### Certify complete HT taxonomies against equality-bearing source clauses

- Define semantic transfer of concept-status and subsumption decisions across
  model-equivalent ontologies, then lift it to a complete named taxonomy.
- Add source-aware HT taxonomy wire version 3. It wraps either a plain
  version-1 matrix or a mixed equality-aware version-2 matrix with one checked
  equality-premise normalization witness per clause.
- Prove that every accepted concept and ordered-pair answer is exact for the
  source ontology. Missing cells, disconnected equality paths, and malformed
  nested payloads are rejected.
- Emit the source-aware matrix from Rust and make checker-gated publication
  read answers from the accepted nested payload. The public classification is
  still withheld whenever the native Lean checker rejects the document.
- Validate Rust-produced equality-body taxonomies with the native checker and
  retain end-to-end publication tests for plain and mixed matrices.

This closes the source-normalization gap for current individual and complete
HT certificates. It does not prove that HT terminates or produces evidence for
every SROIQ input. Blocking, inverse roles, nominals, native ABoxes, cardinality
side data, role-chain compilation, and preprocessing transformations still
need complete executable correspondence proofs.

## [0.3.50] – 2026-08-19

### Check HT equality-premise normalization from the source ontology

- Lift clause-level equality-premise normalization to ontology model
  equivalence, and prove transfer theorems for satisfiability, concept
  unsatisfiability, and subsumption.
- Add a proof-producing Lean decoder for representative maps and equality
  paths. It rejects paths that are disconnected, out of bounds, or unsupported
  by a positive equality premise, and checks the exact renamed target clause.
- Add HT certificate wire version 3. It nests an existing plain or
  equality-aware certificate for the normalized ontology together with the
  source clauses and their normalization evidence. The native checker now
  returns semantic evidence about the source ontology.
- Make Rust retain normalization paths while it eliminates equality premises,
  emit version 3 for individual HT results, and discard evidence if a later
  optimization replaces the clause set. A Rust-produced source certificate is
  accepted end to end by the native Lean checker.
- Require a nonempty domain for plain SAT wire evidence, closing an implicit
  empty-model edge case in version 1.

This release connects individual HT certificates across equality-premise
normalization. Taxonomy batches still certify their normalized ontology rather
than carrying one shared source-normalization wrapper. Complete HT
blocking/termination, inverse roles, nominals, native ABoxes, and the remaining
OWL features are unfinished. This release does not certify the complete HT
implementation or the full KM executable.

## [0.3.49] – 2026-08-19

### Prove and implement HT equality-premise normalization

- Define atom renaming and explicit paths through positive equality premises in
  Lean. A normalization certificate records the representative map, proves each
  variable reaches its representative, and proves every removed equality is
  collapsed.
- Prove that equality-premise elimination preserves clause satisfaction in
  both directions, then lift the result to model equivalence for complete
  ontologies. The theorems contain no `sorry` or `admit`; their axiom audit
  reports only Lean's standard `propext` and `Quot.sound` principles.
- Apply the same transformation before Rust constructs HT trigger indexes.
  Equality-only bodies now fire, transitive equality classes use one
  representative, and an equality-premise constraint with an empty head becomes
  the required global clash.
- Replace the fail-closed `x=x → A(x)` regression with a positive end-to-end
  test: Rust materializes `A`, and the native Lean taxonomy checker accepts the
  resulting complete matrix.

The semantic refinement theorem now covers the runtime transformation, but the
wire document still contains only the normalized ontology. Supplying the source
ontology and checkable equality paths in the wire format remains the next
connection milestone. Complete blocking/termination, inverse roles, nominals,
native ABoxes, and the remaining OWL features are still unfinished; this release
does not certify the entire HT implementation.

## [0.3.48] – 2026-08-19

### Certify complete mixed-equality HT taxonomies

- Define a heterogeneous covered-taxonomy certificate whose cells retain
  semantic decisions after either an equality-free finite checker or an
  equality-quotient checker accepts them. Prove that complete concept and
  ordered-pair coverage yields an exact named taxonomy.
- Add taxonomy wire version 2. Every row-major cell is explicitly tagged as a
  version-1 payload or equality-aware payload, while the ontology and named
  class vector remain shared and bounds checked. Missing, duplicated, or
  position-swapped cells are rejected.
- Extend the native taxonomy checker to dispatch unchanged version-1 documents
  and mixed version-2 documents.
- Emit version 2 from Rust only when equality-aware evidence occurs; pure
  equality-free output remains version 1. Checker-gated publication reads the
  accepted wrapped evidence and remains fail-closed on rejected matrices.
- Permit checker-gated taxonomy certification for equality-bearing clause sets
  without cardinality side data. Number-restriction side data, inverse roles,
  nominals, and native ABoxes remain outside this endpoint.

The native checker exposed an existing runtime completeness gap for an
unguarded equality body such as `x=x → A(x)`: the producer omits `A`, and the
checker rejects the resulting model. A regression test preserves this
fail-closed behavior. Equality-body triggering, complete blocking/termination,
and the remaining OWL features still require implementation and proof. This
release does not certify the entire HT implementation.

## [0.3.47] – 2026-08-19

### Certify equality-aware HT query decisions

- Prove that a checked equality-quotient model containing `A` and `¬B`
  refutes `A ⊑ B`, and that one containing `A` refutes concept
  unsatisfiability.
- Prove that equality-aware refutations rooted at exactly `{A, ¬B}` or `{A}`
  establish subsumption or concept unsatisfiability, respectively.
- Extend version-2 HT evidence with all four query outcomes: subsumption,
  non-subsumption, unsatisfiable concept, and satisfiable concept. Query IDs
  are bounds checked, query labels are checked, and every accepted outcome is
  connected to its semantic theorem.
- Emit version-2 query countermodels and refutations from Rust whenever the
  normalized clause set contains equality heads. Rust-produced quotient
  countermodels pass the native Lean checker.

This release certifies individual equality-aware HT query answers whenever the
bounded producer returns accepted evidence. Complete equality-aware taxonomy
batch publication, inverse roles, nominals, native ABoxes, and a proof that
every HT search terminates with evidence remain unfinished. It does not certify
the entire HT implementation.

## [0.3.46] – 2026-08-19

### Certify equality-aware HT finite models

- Define quotient-closed HT labels, edges, obligations, and atom matching. Prove
  that a guarded, clash-free, witness-complete, closed-saturated state constructs
  a model on the complete node-equivalence quotient.
- Add an executable equality-aware finite SAT checker. It validates equality
  closure, clashes across merged nodes, existential witnesses, and every finite
  grounding modulo equality. Acceptance proves satisfiability of the exact
  normalized ontology.
- Extend version-2 HT wire evidence with global SAT documents and require a
  positive node bound, so accepted OWL models have a nonempty domain.
- Emit version-2 SAT quotient evidence from Rust, including merge generators,
  representatives, and checked paths. A Rust-produced document passes the
  native Lean checker.

This release certifies bounded global SAT and UNSAT evidence for the guarded HT
fragment with equality. Equality-aware query countermodels and complete
taxonomy, inverse roles, nominals, native ABoxes, and a proof that every search
terminates with evidence remain unfinished. It does not certify the entire HT
implementation.

## [0.3.45] – 2026-08-19

### Connect equality-aware HT refutations to the runtime

- Add a bounds-checked version-2 JSON format for equality-aware HT
  refutations. Every branch child carries the exact successor graph, equality
  history, representative vector, and checked paths to representatives.
- Prove that an accepted version-2 empty-root document excludes every
  nonempty-domain model of its exact normalized ontology.
- Extend `ht-cert-check` to dispatch version 1 equality-free documents and
  version 2 equality-aware documents without weakening either checker. Add a
  dedicated `ht-eq-cert-check` executable for diagnostics.
- Extend the bounded Rust refutation producer with reversible equality merges,
  equality-aware body matching and clashes, deterministic state histories, and
  representative-path witnesses. Rust-produced equality certificates pass the
  native Lean checker.
- Permit equality/number inputs through the certified global-consistency gate.
  Publication still requires checker acceptance. Equality-aware SAT evidence,
  taxonomy evidence, inverse roles, nominals, and native ABoxes remain
  fail-closed.

This release connects certified equality-aware UNSAT evidence to the concrete
runtime. It does not certify all HT termination or completeness, and it does
not make the complete Rust executable formally verified.

## [0.3.44] – 2026-08-19

### Certify finite equality-aware HT refutations

- Refine semantic equality merges to a finite certificate containing the
  asserted equality history, a representative for every node, and an explicit
  equality-edge path from each node to its representative.
- Prove that the validated representative relation is exactly, in both
  directions, the reflexive, symmetric, transitive closure generated by the
  asserted equality history.
- Add an executable equality-aware refutation-tree checker. It accepts equality
  heads, validates every successor certificate against the exact asserted atom,
  detects clashes across complete equality classes, and enforces existential
  witness freshness modulo equality.
- Prove that every accepted finite tree is a semantic equality-aware HT
  refutation and therefore excludes every realizing model of the encoded
  ontology.
- Add native executable tests for transitive equality closure, equality-head
  branching, invalid representative paths, and stale equality successors.

This release certifies the finite Lean equality-refutation format. The shipped
Rust HT certificate producer and wire decoder remain equality-free and
fail-closed; connecting them to this format is a separate implementation
refinement milestone. Complete HT termination and completeness for all OWL 2
features also remain open.

## [0.3.43] – 2026-08-19

### Certify equality-aware HT refutations

- Define equality-aware HT states whose node relation is an explicit
  equivalence and whose realizations map equivalent nodes to the same domain
  element.
- Define equality assertion as the equivalence closure generated by the old
  relation and the new equality pair. Prove that this merge preserves every
  realizing interpretation that satisfies the equality head.
- Generalize model-preserving head assertion and exhaustive hyper-branching to
  all HT atoms, removing the semantic calculus restriction that excluded
  equality heads.
- Compose equality with fresh existential-witness materialization. Fresh nodes
  must be isolated equivalence classes, and the proof preserves both existing
  graph facts and the node quotient.
- Prove soundness of complete equality-aware refutation trees, including
  clashes between complementary labels carried by equivalent but syntactically
  distinct nodes.

This release closes the abstract semantic proof gap for HT equality merges.
Finite union-find certificate refinement, equality wire decoding, and Rust
publication remain fail-closed and are the next certification milestone.

## [0.3.42] – 2026-08-19

### Certify complete HT taxonomy matrices

- Define complete semantic HT taxonomy certificates and prove exact
  unsatisfiable-class and subsumption materialization from either-polarity
  decisions.
- Add finite and indexed certificate refinements that connect accepted finite
  refutations and countermodels to those semantic decisions.
- Add a versioned batch wire decoder with bounded identifiers, duplicate-free
  named classes, exact concept coverage, and an exact square row-major matrix
  covering every ordered named-class pair.
- Add the native `ht-taxonomy-cert-check` executable. It accepts a complete
  Rust-produced two-class matrix and rejects missing, duplicated, or
  position-mismatched cells.
- Add fail-closed Rust publication for the equality-free ALC(H) certificate
  fragment. Publication requires both global-consistency and taxonomy checker
  acceptance, and the returned taxonomy is derived directly from the accepted
  matrix.
- Add worker-boundary tests against the native Lean checkers and verify that a
  rejecting taxonomy checker suppresses all classification output.

This release certifies complete named taxonomy output whenever bounded HT
evidence exists for every matrix cell in the supported certificate fragment.
It does not prove HT termination or cover equality/cardinality, inverse roles,
nominals, native ABoxes, QO, CB, complete ELC residuals, or automatic routing.

## [0.3.41] – 2026-08-19

### Certify HT taxonomy countermodels

- Prove that a checked finite model carrying `A` and `¬B` at one node refutes
  `A ⊑ B`.
- Prove that a checked finite model carrying `A` refutes the claim that `A` is
  unsatisfiable.
- Extend the version-1 HT wire format with bounds-checked `non_subsumption` and
  `satisfiable_concept` evidence. The checker requires the declared query
  literals to occur in the accepted finite model.
- Extend the Rust producer to serialize retained terminal models for both query
  kinds and reject calls that do not match the model root.
- Validate all four individual taxonomy outcomes through the native Lean
  checker: subsumption, non-subsumption, unsatisfiable concept, and satisfiable
  concept.

This release certifies either polarity of an individual HT taxonomy query when
bounded refutation or finite-model evidence is available. A complete batch
taxonomy certificate remains the next milestone.

## [0.3.40] – 2026-08-19

### Certify individual HT taxonomy refutations

- Define semantic named-concept subsumption and concept-unsatisfiability
  judgments for the normalized hypertableau ontology.
- Prove that a checked refutation rooted at exactly `A` and `¬B` entails
  `A ⊑ B`, and that one rooted at exactly `A` proves `A` unsatisfiable.
- Extend the version-1 wire format with bounds-checked `subsumption` and
  `unsatisfiable_concept` evidence. The executable checker verifies the exact
  root labels and rejects query/root mismatches.
- Generalize the Rust bounded refutation producer to start from query labels
  and emit both evidence kinds. Rust-generated documents pass the native Lean
  checker; open branches still decline without evidence.

This release certifies individual HT taxonomy answers that have bounded closed
refutations. Batch taxonomy publication, complete HT termination, and
equality-dependent refutations remain outstanding.

## [0.3.39] – 2026-08-19

### Certify fresh existential witnesses in HT refutations

- Add a semantic `State.materializeWitness` operation and prove that an
  existential obligation can bind a completely fresh finite node to its model
  witness without invalidating any existing label, edge, or obligation.
- Extend abstract HT refutations with a witness step and preserve the global
  `Refutes.sound` theorem.
- Extend the finite checker with executable freshness checks, witness
  materialization, and a proved refinement to the semantic operation.
- Extend the version-1 JSON tree with bounds-checked witness nodes, roles, and
  fillers. Lean accepts a two-node role/filler contradiction and rejects reuse
  of a non-fresh node.
- Generalize the Rust producer to bounded multi-node search. It enumerates
  grounded clauses over active nodes, materializes unmet obligations, caps
  assignments at one million and nodes at eight by default, and declines on
  every open or capped branch.
- Validate the exact Rust-to-JSON-to-Lean-to-`tableau_cli` path and confirm that
  checker rejection suppresses publication.

This release certifies global HT inconsistency for finite refutations that fit
the producer bounds, including contradictions reached only after creating an
existential witness. It does not claim complete HT termination or equality
merging.

## [0.3.38] – 2026-08-19

### Certify one-node HT role and existential refutations

- Generalize the finite HT refutation producer from concept labels to the
  checker's complete monotone branch vocabulary: concept labels, role edges,
  and existential obligations.
- Evaluate every clause under the explicit one-node assignment, including
  equality tests in bodies, while continuing to reject equality heads that
  would require an uncertified node merge.
- Preserve fail-closed behavior: each recursive child adds one absent finite
  fact, every disjunct receives a child, and any open branch declines without
  publication.
- Pass the native Lean checker on one mixed tree whose first disjunct closes
  through a forced role edge and whose second closes through a forced
  existential obligation.
- Validate the production `tableau_cli` boundary and confirm checker rejection
  suppresses publication.

This release certifies global HT inconsistency whenever the exact normalized
ontology has a closed one-node refutation over concept, role, and existential
facts. Multi-node role refutations and equality-dependent branches remain
outstanding.

## [0.3.37] – 2026-08-19

### Certify concept-only HT inconsistency publication

- Add a Rust producer for exhaustive finite refutation trees over exact
  concept-only normalized HT clauses. Each recursive branch asserts one absent
  head literal; a clash or an empty-head clause closes it.
- Refuse evidence when any valuation remains open or any role, existential, or
  equality atom occurs. This keeps role-bearing and quotient-dependent UNSAT
  outside the certified runtime slice.
- Serialize the producer's tree in the version-1 HT wire format and require the
  native Lean checker before the worker can publish global inconsistency.
- Test exhaustive binary closure, open-branch refusal, non-concept refusal, the
  exact Rust-to-JSON-to-Lean path, and checker-gated `tableau_cli` publication.
- Validate the production example: `[] -> A | B`, `A -> []`, and `B -> []`
  emits two exhaustive children, is accepted by `ht-cert-check`, and publishes
  `consistent:false`.

This release certifies global HT inconsistency publication for the concept-only
fragment. Role-bearing UNSAT, equality/cardinality, inverse roles, nominals,
native ABoxes, termination correspondence, and taxonomy publication remain
outstanding.

## [0.3.36] – 2026-08-17

### Certify finite HT model folding

- Add a Lean finite-fold certificate that treats blocker pairs as untrusted
  model-construction hints, materializes copied blocker edges, and reruns the
  exhaustive finite SAT checker.
- Prove that accepted folds preserve the exact ontology and construct a model
  without assuming that any supplied blocker pair is valid.
- Add a native cyclic-existential reduction test whose incomplete blocked graph
  is rejected and whose materialized fold is accepted.
- Make the Rust HT producer reconstruct the exact default anywhere-subset
  blocker relation and emit the copied continuation edges as ordinary wire
  evidence. Other blocking modes remain fenced.
- Validate the cyclic Rust-to-JSON-to-Lean path: the terminal blocked node gains
  its folded self-loop and `ht-cert-check` accepts the resulting finite model.

This release certifies SAT model folding by validation, not by trusting the
Rust blocking algorithm. HT UNSAT and taxonomy publication remain outstanding.

## [0.3.35] – 2026-08-17

### Connect Rust HT SAT evidence to the Lean checker

- Serialize the exact normalized HT clauses and completed equality-free graph
  into the version-1 Lean certificate wire format.
- Gate checker-backed HT publication on successful execution of the native
  `ht-cert-check` executable. Producer failure, checker rejection, and
  unsupported evidence all defer without publishing a legacy fallback answer.
- Restrict the integrated endpoint to global SAT results for equality-free
  ALC(H). Taxonomy, UNSAT, QO, inverse, cardinality, nominal, and native-ABox
  results remain fenced.
- Add Rust tests for terminal-model serialization and equality rejection, plus
  an end-to-end Rust-to-JSON-to-Lean acceptance test during release validation.
- Confirm that Lean rejects a blocked existential completion graph that lacks
  its folded model edges. This keeps cyclic blocking outside the certified
  runtime slice until the blocking/model-folding theorem is complete.

This release certifies publication only when the emitted finite SAT model is
accepted by Lean. It does not certify HT taxonomy or UNSAT publication.

## [0.3.34] – 2026-08-17

### Certify the hypertableau JSON trust boundary

- Add a versioned JSON schema for finite HT SAT and UNSAT evidence, with
  separate node, concept, role, and variable signature bounds.
- Check every untrusted numeric id, assignment arity, ontology clause index,
  and refutation child count before constructing finite semantic objects.
- Dispatch decoded evidence only to the proved SAT or UNSAT checker and prove
  soundness of both decoded verdict forms.
- Add the standalone `ht-cert-check` executable, which fails closed on parsing,
  decoding, or semantic-checking errors.
- Add native end-to-end tests for accepted SAT and UNSAT documents, out-of-range
  concepts, missing branches, equality branches, and unsupported versions.
- Audit the decoded-verdict theorems with `#print axioms`; neither uses
  `sorryAx`.

Rust HT evidence emission is not enabled in this release. Blocking,
termination, equality/cardinality, nominals, taxonomy publication, CB, and
concrete routing remain outstanding.

## [0.3.33] – 2026-08-17

### Certify executable hypertableau UNSAT refutations

- Add mutually inductive finite refutation trees and child spines with an
  executable checker for clashes, ontology-clause membership, grounded bodies,
  legal branch heads, exact child order, and every recursive child.
- Prove checker acceptance constructs the abstract exhaustive `Refutes`
  judgment and therefore excludes every realization of the checked root.
- Prove that an accepted empty-root certificate over a nonempty node set
  excludes every nonempty-domain model of the exact encoded ontology.
- Reject equality branches until node merging has a certified quotient
  construction.
- Add native tests for an empty-head contradiction, exhaustive binary
  disjunction closure, a missing branch, and an unsupported equality branch.
- Audit all public UNSAT acceptance theorems with `#print axioms`; none uses
  `sorryAx`.

This release certifies the finite Lean UNSAT checker. Rust emission and a
serialized wire decoder remain outstanding, as do blocking, termination,
equality/cardinality, nominals, taxonomy publication, CB, and concrete routing.

## [0.3.32] – 2026-08-17

### Certify finite hypertableau SAT certificates

- Add an executable finite open-branch checker that validates guarded clause
  bodies, clash freedom, existential witnesses, and every finite clause
  grounding.
- Use a computable exhaustive assignment enumeration and prove that it contains
  every variable assignment, avoiding a classical decision procedure in the
  checker implementation.
- Prove that checker acceptance establishes the abstract saturation premises,
  constructs the canonical model of the exact encoded ontology, and therefore
  witnesses satisfiability.
- Add native reduction tests accepting a valid branch and rejecting a clash, a
  missing existential witness, and an undischarged grounding.
- Audit the public acceptance theorems with `#print axioms`; none uses
  `sorryAx`.

This is a finite exhaustive Lean checker. Rust does not yet emit this SAT
certificate, and the UNSAT refutation tree has no wire decoder yet. Blocking,
termination, equality/cardinality, nominals, taxonomy publication, CB, and
concrete routing remain outstanding.

## [0.3.31] – 2026-08-17

### Certify exhaustive hypertableau branch refutations

- Define monotone concept, role, and existential head assertion on HT states and
  prove that asserting a semantically true head preserves every realization.
- Define an exhaustive HT refutation tree whose internal nodes record a matched
  ontology clause and one refuting child for every legal head disjunct.
- Prove `Refutes.sound`: a complete refutation tree excludes every interpretation
  that both models the ontology and realizes the root branch.
- Keep equality heads outside this monotone tree; their node-merge semantics need
  a quotient-preservation theorem before Rust may certify cardinality branches.
- Audit the new public theorems with `#print axioms`; neither uses `sorryAx`.

Rust emission and executable checking of the tree, branch-state correspondence,
blocking and termination, SAT/taxonomy publication, equality/cardinality,
nominals, HT routing, CB, and concrete routing remain outstanding.

## [0.3.30] – 2026-08-17

### Certify the guarded hypertableau semantic core

- Add a Lean semantics for signed concept atoms, role atoms, existential
  obligations, equality, guarded clauses, completion states, and realization.
- Prove soundness of complementary-label clash detection, forced unit heads,
  disjunctive hyper-rule branching, and semantic existential witnesses.
- Construct the canonical interpretation of a clash-free branch and prove that
  every witness-complete, clause-saturated guarded branch models its ontology.
- Derive the refutational-completeness endpoint: an ontology with no model on
  the branch domain cannot have a clash-free, witness-complete, saturated open
  branch.
- Audit the public theorems with `#print axioms`; none uses `sorryAx`.

This milestone certifies the abstract guarded ALC(H) hypertableau core. Rust
state-transition correspondence, exhaustive search, blocking and termination,
taxonomy publication, cardinality and nominal extensions, HT routing, CB, and
the concrete router remain outstanding.

## [0.3.29] – 2026-08-17

### Close the remaining checker-backed ELC runtime trust boundaries

- Disable inverse-bridge preprocessing whenever a Lean certificate is
  requested, so the checked source theory is the exact input clause stream and
  never the output of an unproved rewrite.
- Keep inverse-bridge preprocessing for non-Lean certificate modes, preserving
  the existing optimized route without extending the certification claim.
- Verify through the real checker path that search-based repair output is never
  published by checker-backed execution: a rejected base-model certificate
  falls through before repair can contribute an answer.

The checker-backed ELC clause route now publishes only results covered by the
wire-v5 soundness and completeness theorems. OWL frontend translation,
inverse-bridge preprocessing outside that route, repair publication outside
that route, HT, CB, and concrete routing remain separate certification tasks.

## [0.3.28] – 2026-08-17

### Enable checker-backed residual ELC publication

- Partition the retained source clause stream exactly into direct EL clauses,
  canonical Skolem-witness pairs, and compiled residual clauses.
- Preserve duplicate source clauses while matching residuals as a multiset and
  fail closed if a rewritten Skolem function lacks either source half.
- Emit the canonical witness records and residual compilation evidence consumed
  by the wire-v5 Lean theorem, then publish only the taxonomy returned by an
  accepting Lean checker.
- Add an end-to-end regression that checks the native partition, complete
  certificate, production publication path, and adversarial pin/origin changes.

This certifies residual publication for the retained clause stream after the
current inverse-bridge preprocessing step. Certification of that preprocessing
step, repair mode, HT, CB, and concrete routing remains outstanding.

## [0.3.27] – 2026-08-17

### Prove end-to-end residual source semantics and public exactness

- Connect direct normalization, canonical witness rewrites, compiled residual
  evidence, finite residual truth, and the checked source partition into one
  model of the exact original raw clause stream.
- Prove exact source-level subsumption and inconsistency for accepted
  partitioned wire-v5 certificates, including a separate inconsistent-core
  argument that does not fabricate live canonical witnesses.
- Prove source-level soundness of public subsumptions and satisfiable-case
  completeness of numeric and named public taxonomy output.
- Add an executable signature-closure check and prove it equivalent to the
  finite canonical model's `SignatureClosed` premise. Malformed certificates
  can no longer rely on an incomplete active-concept domain.

Production still declines Lean-certified residual publication until Rust emits
the exact direct/witness/residual source partition consumed by these theorems.
Repair mode, HT, CB, and concrete routing remain uncertified.

## [0.3.26] – 2026-08-17

### Prove one global Skolem interpretation for residual publication

- Prove that every accepted canonical-witness record and every function-origin
  residual variable agrees with one shared function-to-witness interpretation.
- Reject conflicting or dead bindings semantically, then lift each accepted
  residual compilation into a whole-theory entry carrying its checked
  compilation evidence, compiled truth, and global pin compatibility.
- Prove that packaging the independently numbered residual entries preserves
  the exact raw residual-clause stream.

Production still declines Lean-certified residual publication until the
materialized direct, witness, and residual partitions are connected to the
public taxonomy theorem. Repair mode, HT, CB, and concrete routing remain
uncertified.

## [0.3.25] – 2026-08-17

### Check residual truth on the finite materialization

- Make wire-v5 acceptance exhaustively evaluate every compiled residual clause
  over the active-and-alive trace domain. Already inconsistent ELC cores remain
  valid without constructing a countermodel.
- Reject residual and canonical-witness function bindings that name dead nodes,
  disagree for one function, or omit the corresponding rewritten NF3/NF1
  clauses.
- Prove that accepted compiled clauses hold in the finite materialized canonical
  interpretation, and prove that their independently checked compilation
  evidence remains valid after restricting pins to that domain.
- Lift canonical NF3 witness refinement and complete three-way source partition
  composition from the abstract canonical model to the exact executable
  materialization.
- Add a native end-to-end mutation test: a structurally exact residual tautology
  passes, while a structurally exact clause false in the finite canonical model
  fails closed.

Production still declines Lean-certified residual publication until the checked
global function-binding table is connected to the whole-source composition
theorem. Repair mode, HT, CB, and concrete routing remain uncertified.

## [0.3.24] – 2026-08-17

### Prove exact residual reasoning on the executable finite domain

- Define the finite canonical domain as the active concepts that the checked
  trace does not label with bottom, with concept and role interpretation taken
  directly from the trace materialization.
- Prove that fixpoint closure makes this finite interpretation a model of every
  checked NF1–NF7 and reflexive axiom. The NF3 case proves that each required
  filler remains active and alive.
- Prove exact taxonomy and inconsistency theorems when the residual theory holds
  on this same finite interpretation. These are the semantic theorems needed by
  an exhaustive native residual-clause checker, rather than corollaries that
  assume truth in a separate abstract canonical model.

The executable wire does not yet invoke the finite residual-clause checker, so
production still declines Lean-certified residual publication. Repair mode,
HT, CB, and concrete routing remain uncertified.

## [0.3.23] – 2026-08-17

### Check exact source partitions and symbol origins

- Add wire version 5 with the complete residual-capable source ontology,
  direct-clause partition, canonical-witness records, and residual compilation
  entries. Lean rejects omitted source clauses, out-of-range fields, origin
  mismatches, and wire downgrades.
- Prove direct-only raw normalization preserves the exact shared term
  interpretation, avoiding an existential-choice mismatch with globally pinned
  residual functions.
- Prove arbitrary normalized models project to source models, including models
  whose conjunction auxiliaries were materialized independently.
- Prove exact concept-renaming invariance for models, named subsumption, and
  inconsistency under any origin map with a left inverse. The decoder constructs
  injectivity evidence from its checked, full-length, duplicate-free origin
  table, and the wire checks the normalized ontology against that renaming.
- Add an end-to-end native Rust-to-Lean v5 test. Exact source evidence passes;
  source omission and version downgrade mutations fail closed.

Production still declines Lean-certified residual publication. The next
plain-residual obligation is executable truth checking of every compiled clause
over the alive canonical domain, followed by the final semantic composition.
Repair mode, HT, CB, and concrete routing remain uncertified.

## [0.3.22] – 2026-08-17

### Compose all plain-residual source partitions

- Embed ordinary equality-free frontend clauses into the residual source
  language and prove that clause and ontology satisfaction are preserved in
  both directions.
- Lift the canonical NF3 witness refinement from one Skolem pair to any finite
  list of witness records under one shared pinned function interpretation.
- Compose directly normalized clauses, rewritten existential witness pairs,
  and independently compiled equality/disjunctive residual clauses. The main
  theorem proves satisfaction of the exact original source stream when the
  executable partition equality holds. Its axiom audit is
  `[propext, Quot.sound]`.

The next plain-residual obligation is checking this exact partition across the
source-symbol/normalization-symbol boundary in the executable wire. Production
still declines Lean-certified residual publication. Repair mode, HT, CB, and
concrete routing remain uncertified.

## [0.3.21] – 2026-08-17

### Prove canonical NF3 witness refinement

- Add `ELResidualWitness.lean` and prove the exact rewrite used by Rust:
  replacing `A ⊑ ∃R.B` with `A ⊑ ∃R.W` and `W ⊑ B` satisfies both
  original frontend Skolem clauses when the source function is pinned to the
  alive canonical `W` node.
- State the theorem over the signature-restricted canonical model used by the
  executable residual certificate. Its axiom audit is `[propext]`.
- Make Rust decline a residual certificate if any pin points outside the alive
  canonical domain. Add focused regression coverage for live and dead pins.

The remaining plain-residual obligation is whole-list executable rewrite
evidence and composition with the accepted residual clauses. Repair mode, HT,
CB, and concrete routing remain uncertified.

## [0.3.20] – 2026-08-17

### Check residual compilation evidence executable end to end

- Make residual term, atom, clause-list, and pin evidence computationally
  checkable in Lean and prove each Boolean check equivalent to the semantic
  `ResidualCompilationEvidence` contract.
- Extend certificate wire version 4 with bounded residual source clauses,
  independently numbered slot origins, compiled atoms, and exact witness pins.
  Preserve decoded evidence objects for later whole-ontology composition.
- Extend `elc-cert-check` with a standalone residual-compilation mode. A real
  Rust `compile_residual` payload passes the native Lean checker; independent
  pin and origin mutations fail closed.
- Retain source-variable names in Rust's compilation metadata and emit source
  and Skolem-function origins from separate namespaces.

The production route still declines Lean certification when residual clauses
are present. The remaining ELC obligation is certifying the NF3 witness rewrite
and composing accepted residual clauses with the canonical model. Repair mode,
HT, CB, and concrete routing remain uncertified.

## [0.3.19] – 2026-08-17

### Prove whole-theory residual compilation refinement

- Add `ELResidualCompilation.lean` and formalize the exact source residual
  language accepted by Rust, including concepts, roles, equality, ordinary
  variables, and one-level Skolem terms.
- Define proof-carrying compilation evidence for each term, atom, body, head,
  and pin, then prove compiled-clause satisfaction implies satisfaction of the
  original source clause under the pinned constant-function interpretation.
- Compose independently numbered per-clause variable tables into a whole
  residual theory with one shared Skolem-function interpretation. The
  principal theorem audits at `[propext, Quot.sound]`.
- Separate source-variable and Skolem-function namespaces in Rust's residual
  compiler. Previously equal strings in those two namespaces could alias one
  slot and incorrectly pin a universally quantified source variable. Add a
  focused regression test for this collision.

The executable wire still declines residual certificates until it can check
and construct this evidence from Rust output. Repair mode, HT, CB, and concrete
routing remain uncertified.

## [0.3.18] – 2026-08-17

### Prove canonical-model exactness with residual axioms

- Add `ELResidualCertificate.lean` and formalize the semantic contract of the
  plain ELC residual route: an exact ELC materialization remains sound after
  adding arbitrary residual axioms, and becomes complete when its canonical
  model satisfies those axioms.
- Prove exact named-class taxonomy and inconsistency theorems, both for the
  inductive ELC closure and for the executable `ClosedState`/`SoundState`
  materialization contract.
- Correct the canonical domain to match Rust: quantify only over live IDs in a
  signature-closed concept set, excluding role-only interned IDs. Prove this
  restricted canonical interpretation models every NF1–NF7 and reflexive axiom.
- Define the exact compiled residual language used by Rust, including concept,
  role, equality, and pinned canonical-witness variables.
- Add an independent finite checker and prove its Boolean acceptance equivalent
  to compiled-clause satisfaction. A kernel-evaluated example exercises it.
- Audit the principal exactness theorems at `[propext, Classical.choice,
  Quot.sound]`.

The remaining plain-residual obligation is to prove that Rust's residual
compiler and optimized join checker establish this finite semantic contract
for the original source clauses. Repair mode, HT, CB, and concrete routing
remain uncertified.

## [0.3.17] – 2026-08-17

### Connect Rust ELC normalization to the Lean checker

- Extend the ELC certificate wire to version 3 with the exact raw clause
  stream, finite variable signature, and one checked semantic origin for every
  interned symbol.
- Record each generated n-ary conjunction auxiliary as its sorted source-prefix
  identity. The decoder rejects out-of-bounds or duplicate origins, source
  concepts relabelled as auxiliaries, and auxiliary aliases.
- Reconstruct Rust's emitted normal ontology over the extended concept
  signature and run `certifyRawToNormal` inside the executable checker. The
  checker accepts only when this ontology equals the one computed from the raw
  stream, up to order and duplicate entries.
- Compose raw normalization with the existing trace, closure, Rust-state,
  public-output, symbol-table, and inconsistency checks. A mixed
  NF2/NF3/NF4 production certificate passes the native checker; independent
  mutations of its raw stream, normal forms, and origin table all fail closed.
- Add Rust regression coverage for the exact sorted conjunction-prefix IDs.

This closes the concrete raw-to-normal wire obligation for the pure ELC route.
Residual ELC modes, HT, CB, and concrete routing remain uncertified.

## [0.3.16] – 2026-08-17

### Prove whole-ontology raw-to-normal ELC equivalence

- Add a collision-free embedding of every direct NF1–NF7 clause into the
  extended concept signature and prove clause satisfaction unchanged under
  source projection.
- Add `SourceOntologyNormalEvidence`, which flattens a complete reconstructed
  source ontology into one normal-form ontology while sharing conjunction
  auxiliaries by structural prefix identity.
- Implement fail-closed `certifySourceOntologyNormal` for direct clauses,
  binary and n-ary subclass conjunctions, and binary and n-ary bottom chains.
- Prove `SourceOntologyNormalEvidence.models_iff` for the entire source list,
  not only pointwise axioms. Its axiom audit is `[propext, Quot.sound]`.
- Compose raw-list and source-normal certificates as `RawToNormalCertificate`
  and prove `models_iff`: the exact raw stream is satisfiable under a shared
  term interpretation exactly when the generated NF1–NF7 ontology models the
  source interpretation. Its additional `Classical.choice` axiom constructs
  existential witnesses.
- Add a kernel-evaluated mixed example spanning an n-ary NF2 chain, NF3
  existential pairing, and NF4 existential elimination.

The remaining ELC normalization obligation is connecting this certificate to
the concrete Rust symbol table and emitted wire ontology. HT, CB, and concrete
routing remain uncertified.

## [0.3.15] – 2026-08-17

### Certify exact conjunction-prefix expansion and remove name collisions

- Prove that every binary or n-ary subclass and bottom conjunction is
  equisatisfiable with its complete NF2 prefix chain while preserving the
  interpretation of every source concept and role.
- Add proof-producing `certifyNaryConjunction`, which accepts only the exact
  deterministic chain and fails closed on missing, reordered, or altered NF2
  clauses. `NaryConjunctionCertificate.sat_iff` has the axiom audit
  `[propext, Quot.sound]`.
- Replace Rust and Python's slash-joined `__conj__` names with byte-length-
  prefixed components. Slash joining was not injective: prefixes `["a/b","c"]`
  and `["a","b/c"]` produced the same internal concept and could contaminate
  otherwise unrelated completion chains.
- Add a Rust regression covering the collision witness and UTF-8 byte lengths,
  plus Lean acceptance and tamper-rejection examples.

Whole-ontology normal-form assembly and the raw-to-wire certificate connection
remain open. HT, CB, and concrete routing remain uncertified.

## [0.3.14] – 2026-08-17

### Add proof-producing mixed raw ELC list assembly

- Add indexed evidence for the exact two raw clauses of an existential
  introduction, retaining body variables, role/filler order, and shared
  Skolem function ID.
- Implement `certifyRawExistentialPair` for both frontend clause orders with
  exact shape and variable-wiring checks.
- Add `RawELListEvidence` to compose direct clauses and adjacent existential
  pairs while exposing every used Skolem ID.
- Implement recursive `certifyRawELList`; malformed and orphaned halves and
  reused function IDs fail closed.
- Prove `RawELListCertificate.models_iff`: every accepted mixed raw list is
  equisatisfiable with its complete reconstructed source list under one shared
  term interpretation.
- Add kernel-evaluated acceptance tests for mixed and reverse-order lists and
  rejection tests for orphan halves and duplicate function IDs. The theorem's
  axiom audit is `propext`, `Classical.choice`, and `Quot.sound`.

The assembler currently relies on the frontend invariant that each existential
pair is adjacent. Connecting that invariant to Rust's emitted stream, adding
deterministic n-ary auxiliary-name validation, and certificate-wire integration
remain open. HT, CB, and concrete routing remain uncertified.

## [0.3.13] – 2026-08-17

### Prove shared existential-pair normalization exact

- Model a list of paired existential-introduction clauses whose entries share
  one raw term interpretation.
- Prove each pair depends only on its named Skolem function, so extending the
  interpretation at another globally distinct function ID preserves it.
- Construct a shared interpretation from all source existential witnesses by
  installing one choice function per entry.
- Prove `modelsRawExistentials_sat_iff`: under global Skolem-ID uniqueness, a
  shared interpretation satisfies every raw role/filler pair exactly when the
  source interpretation satisfies every reconstructed existential axiom.
- Audit the milestone theorem: its axioms are `propext`, `Classical.choice`,
  and `Quot.sound`; choice supplies the source existential witnesses.

This closes the semantic whole-list composition obligation for already paired
existential clauses. Executable discovery of pairs in an unordered raw list,
composition with direct-list evidence, deterministic n-ary auxiliary-name
validation, and certificate-wire integration remain open. HT, CB, and concrete
routing remain uncertified.

## [0.3.12] – 2026-08-17

### Prove proof-producing direct-list normalization exact

- Define raw-ontology semantics over one shared term interpretation and prove
  its cons decomposition.
- Add `RawDirectListEvidence`, indexed by the exact raw clause list and complete
  reconstructed source ontology.
- Prove `RawDirectListEvidence.models_iff`: a pointwise list certificate
  preserves and reflects models for the entire ontology.
- Implement recursive executable `certifyRawDirectList`; every clause must
  return a `RawDirectCertificate`, otherwise the complete list normalization
  fails closed.
- Add kernel-evaluated examples for a mixed subclass/restriction/role-chain
  list and rejection when a later clause has split concept variables.

This certifies whole-list assembly for direct single-clause forms. The next
ELC frontend obligation is adding globally unique existential-half pairs to
the same list certificate, followed by deterministic n-ary auxiliary-name
validation and certificate wire integration. HT, CB, and concrete routing
remain uncertified.

## [0.3.11] – 2026-08-17

### Add a proof-producing executable direct ELC normalizer

- Add `RawDirectEvidence`, indexed by the exact raw clause and reconstructed
  source axiom. Its constructors retain concept-body decoding equations and
  every required variable inequality and role-chain wiring fact.
- Prove `RawDirectEvidence.sat_iff` by dispatching each constructor to the
  direct raw semantic theorems from v0.3.10.
- Add `RawDirectCertificate`, which carries the source axiom, canonical raw
  clause, typed evidence, and an equality tying the actual input to that
  canonical clause. Prove every such certificate semantically exact.
- Implement proof-producing concept-head, bottom, and role-head normalizers,
  then compose them as total executable `certifyRawDirect`.
- Cover subclass and arbitrary conjunction bodies, bottom, all three
  existential-elimination layouts, role inclusion, reflexivity, and both role
  chain body orders. Malformed terms and collapsed or split variables return
  `none`.
- Add kernel-evaluated examples for accepted subclass, restriction, and both
  chain orders, plus rejection of a collapsed role implication.

This closes the semantic trust gap for successful single-clause direct raw
normalization without requiring inversion of a Rust-authored result. Remaining
ELC frontend work is proof-producing whole-list assembly, existential-half
pairing in that assembly, deterministic n-ary auxiliary-name validation, and
certificate wire integration. HT, CB, and concrete routing remain uncertified.

## [0.3.10] – 2026-08-17

### Prove direct raw ELC clause families semantically exact

- Prove that every body accepted by `allConceptsOn` has exactly the decoded
  conjunction semantics at its checked variable.
- Prove raw concept-head subclass clauses and empty-head bottom clauses
  equivalent to their reconstructed source axioms for arbitrary conjunction
  length.
- Prove raw existential-elimination clauses equivalent to `∃R.A ⊑ B` in
  role-first, concept-first, and top-filler/domain forms.
- Prove correctly wired raw role inclusions, reflexive role facts, and connected
  three-variable role chains equivalent to their source semantics. Both role
  chain body orders are covered.
- Connect the executable empty-head recognizer branch directly to the bottom
  equivalence theorem.
- Refine existential-elimination recognition to return a typed shape that
  records atom order and checked source/target variables, preparing small
  constructor-specific inversion proofs instead of one brittle global split.

The concept-head and role-head recognizer branches still need their executable
inversion theorems before the whole `recognizeRawClause` result can be connected
to these family proofs. Whole-list pairing, deterministic n-ary auxiliary-name
validation, and certificate wire integration also remain open. HT, CB, and
concrete routing remain uncertified.

## [0.3.9] – 2026-08-17

### Prove raw Skolem-pair normalization exact

- Add a typed Lean model of the frontend's recursive raw terms, equality-free
  atoms, clauses, term interpretation, and universally quantified Horn
  semantics.
- Add executable raw-clause recognition for direct ELC forms, with explicit
  checks for concept-variable sharing, role orientation, distinct role
  endpoints, connected three-variable role chains, and both body atom orders
  for existential elimination.
- Add executable recognition of the two raw clauses that share a Skolem
  function for `A ⊑ ∃R.B`; reject mismatched body/source/argument variables,
  source concepts, function ids, and nested terms.
- Prove `rawExistentialPair_sat_iff`: the paired raw Skolem clauses are
  equisatisfiable with the reconstructed source existential axiom. The forward
  proof extracts the function value as a witness; the reverse proof extends an
  arbitrary raw interpretation with a choice function.
- Harden both Rust `to_nf` and its zero-copy routing screen with the same
  variable-distinctness and Skolem-argument checks. Malformed raw JSON now
  fails closed instead of being read as a stronger EL axiom.

The raw clauses are not yet carried in certificate wire version 2, so the
production checker does not yet invoke these recognizers. The direct raw-form
semantic bridge, deterministic n-ary auxiliary-name check, whole-list pairing,
and wire integration remain open. HT, CB, and concrete routing remain
uncertified.

## [0.3.8] – 2026-08-17

### Prove n-ary ELC conjunction expansion conservative

- Extend `ELNormalization.lean` with the left-associated NF2 prefix-chain
  construction used for n-ary subclass and bottom axioms.
- Model fresh conjunction concepts in an extended signature, indexed by their
  exact source prefixes.
- Define source-model extension by interpreting each auxiliary as the
  intersection of its prefix, and define projection back to the original
  concept signature.
- Prove subclass and bottom expansion in both directions: every generated-chain
  model projects to a source-axiom model, and every source model extends to a
  generated-chain model.
- Add an executable four-conjunct example pinning the exact three-clause NF2
  chain shape.

The remaining ELC frontend obligation is executable recognition of raw JSON
clauses, including variable wiring, Skolem role/filler pairing, deterministic
sorting and auxiliary-name validation, and equality with Rust's emitted normal
forms. HT, CB, and concrete routing remain uncertified.

## [0.3.7] – 2026-08-17

### Prove direct ELC frontend normalization exact

- Add `ELNormalization.lean`, a semantic source language for the EL axioms
  reconstructed from frontend Horn clauses. It represents conjunction bodies,
  bottom axioms, existential introduction and elimination, role inclusion,
  role chains, and reflexivity.
- Define `normalizeDirect` for every translation that introduces no auxiliary
  conjunction concept: top inclusion and NF1–NF7.
- Prove `normalizeDirect_sat_iff`: every successful direct translation
  preserves and reflects satisfaction in every interpretation.
- Prove `models_direct_iff`: pointwise successful direct normalization
  preserves and reflects models of a complete source-axiom list.

This establishes the semantic frontend boundary for direct forms. The
remaining ELC normalization proof must cover n-ary conjunction auxiliary
expansion and executable reconstruction of paired Skolem clauses from the raw
frontend JSON. HT, CB, and concrete routing remain uncertified.

## [0.3.6] – 2026-08-17

### Certify named ELC publication and inconsistency

- Extend the ELC wire certificate to version 2 with the complete finite symbol
  table, named public subsumptions, and the public inconsistency flag.
- Require the active context set to match every concept position in the
  normalized ontology, with `TOP` always active and `BOTTOM` excluded as a
  subject context. This prevents a certificate from proving a selected subset
  while silently omitting another taxonomy subject.
- Prove soundness and satisfiable-subject completeness for both ID-level and
  named public subsumptions. Prove the checked public inconsistency flag
  equivalent to semantic unsatisfiability.
- Make checker-enabled Rust publish directly from the verified named result,
  leaving no unchecked result conversion after checker acceptance.
- Initialize the Rust `TOP` completion context unconditionally. The public
  inconsistency test queried this context even when no normalized axiom had
  caused it to be initialized.
- Isolate checker stdout from the worker JSON protocol. Valid and tampered
  end-to-end tests confirm byte-valid JSON, equality with the ordinary pure ELC
  result, and fail-closed rejection of named-output, active-context, and
  consistency-flag alterations.

The remaining end-to-end ELC boundary is OWL/frontend-clause normalization.
Residual ELC modes, HT, CB, and concrete routing remain uncertified.

## [0.3.5] – 2026-08-17

### Certify pure ELC result materialization

- Extend the Rust certificate with the exact ID-level subsumption relation
  materialized by the public output loop.
- Check both directions between that relation and the certified Rust state
  after applying the public conventions: omit top and bottom subjects,
  reflexive pairs, and top objects; retain bottom objects for unsatisfiable
  classes.
- Prove `public_subsumption_sound`: every subsumption accepted for publication
  is semantically entailed by the normalized pure ELC ontology.
- Test a complete Rust-to-native-Lean run and rejection after injecting a
  forbidden public-output pair.
- Pin the optional `dhat` dependency to the available 0.3.3 release, repairing
  clean locked builds after crates.io stopped offering the locked 0.3.4 package.

This milestone certifies normalized ID-level output. OWL frontend translation,
ID-to-IRI presentation, residual ELC modes, HT, CB, and concrete routing remain
outside the certified boundary.

## [0.3.4] – 2026-08-17

### ELC Rust-to-Lean refinement path

- Add a deterministic Rust certificate reconstruction pass that records NF1–NF7
  derivations and compares the reconstructed formal closure with the optimized
  production state on every active concept context.
- Add a versioned JSON wire decoder with checked finite symbol ids and a native
  `elc-cert-check` executable.
- Include the active Rust contexts and complete Rust subsumption and edge stores
  in the certificate. Lean verifies both directions of state agreement, and
  `active_subsumption_exact` proves accepted active-context taxonomy answers
  semantically exact.
- Add fail-closed Rust invocation through `KM_ELC_LEAN_CERT_CHECKER`; checker
  rejection produces no reasoner output. `KM_ELC_LEAN_CERT_OUT` retains a
  certificate for inspection.
- Replace exhaustive irrelevant symbol-tuple enumeration with a premise-driven
  closure checker. The representative NF1–NF7 smoke certificate fell from about
  30 seconds to 0.07 seconds end to end on the workstation.

## [0.3.3] – 2026-08-17

### Prove executable ELC certificate exactness

`checkClosedTrace` exhaustively checks initialization and closure under every
pure ELC rule over the finite interned concept and role signature.
`checkClosedTrace_closed` proves that acceptance constructs the v0.4.0
`ClosedState` contract. `checkedTrace_exact` combines this result with the
v0.3.2 proof-trace soundness theorem and proves that an accepted certificate's
taxonomy and inconsistency readouts are semantically exact.

The default Lean build includes executable positive and negative checker
examples and contains no `sorry` or `admit`. The remaining ELC refinement work
is to serialize the Rust worker's normal forms and completed state into this
certificate, invoke the checker fail closed, and prove the wire translation.

## [0.3.2] – 2026-08-17

### Verify executable ELC proof traces

`ContextCalculus/ELCompletionCertificate.lean` defines finite proof steps for
every pure ELC rule, including initialization, NF1–NF7, reflexivity, and
backward bottom propagation. `checkTrace` is executable and accepts a step only
when all premises and the source normal form occur in the certificate.

`validStep_derivable` proves each accepted step semantically derivable.
`checkTrace_sound` lifts this result to complete traces, and
`checkedTrace_soundState` constructs the v0.4.0 `SoundState` contract for the
materialization represented by any accepted trace. The module is part of the
default Lean build and contains no `sorry` or `admit`.

This release does not yet provide the exhaustive finite closure checker or the
Rust certificate serialization and fail-closed invocation needed to establish
the `ClosedState` half and executable ELC refinement.

## [0.4.0] – 2026-08-17

### Prove the exact ELC materialization contract

`ContextCalculus/ELCompletionRefinement.lean` introduces the abstract view of
the Rust worker's completed `sub_super` and `edges` stores. `ClosedState` lists
the precise initialization and closure obligations for NF1–NF7, reflexive
roles, and backward bottom propagation. `SoundState` requires every stored
subsumption and edge to have a derivation in the v0.3.0 semantic calculus.

`ClosedState.sub_complete` and `ClosedState.edge_complete` prove by mutual
induction that a closed state contains every derivable fact. Combined with
`SoundState`, `sub_iff_of_exact` and `edge_iff_of_exact` prove extensional
equality with the semantic closure. `entails_iff_materialized` then proves the
materialized taxonomy exact, including unsatisfiable subjects, and
`unsat_iff_materialized` proves the materialized `TOP ⊑ BOTTOM` test equivalent
to semantic ontology inconsistency.

The module is `sorry`-free and part of the default Lean target. The remaining
ELC executable-refinement obligation is concrete: prove that
`elcomplete.rs`'s final indexed state satisfies `ClosedState` and `SoundState`,
including the normal-form recognizer, queue execution, batched NF4 schedule,
certificate modes, and output conversion. This release does not claim that
remaining step, nor HT, CB, or concrete routing certification.

## [0.3.0] – 2026-08-17

### Certify the full pure ELC calculus and fail-closed composition

`ContextCalculus/ELCompletion.lean` formalizes every pure normal form accepted
by the Rust ELC worker: NF1–NF7 and reflexive roles. Its closure includes
explicit top and bottom, conjunction, existential introduction and
elimination, backward bottom propagation, role hierarchy, role-chain
composition, and reflexivity. `sub_sound` and `edge_sound` prove every closure
fact valid in every interpretation of those normal forms.

The canonical interpretation contains exactly the contexts not labelled
bottom. `canon_models` proves that this nonempty alive-context interpretation
models every accepted axiom. `top_bottom_sound` and `top_bottom_complete`
justify the worker's `TOP ⊑ BOTTOM` inconsistency criterion, and
`subsumption_complete` proves that every named-class entailment is represented
either directly or by the stronger result that its subject is unsatisfiable.

`ContextCalculus/Certification.lean` formalizes the supervisor boundary as
four outcomes: publish, defer, error, and timeout. It proves soundness and
completeness composition for sequential portfolios, faithful and live races,
and profile-based routers. Non-publication outcomes are fail-closed by type.

The complete default Lean target builds successfully with no `sorry`. The new
ELC soundness and canonical-model theorems use no axioms; the semantic
subsumption capstone uses Lean's standard classical quotient axioms. This
release does not claim executable ELC certification: refinement of Rust's
normal-form recognizer, indexed worklist, output mapping, and certificate modes
remains open, as do HT, CB, and concrete routing refinement.

## [0.2.36] – 2026-08-15

### Partition two large production-bridge profiles

The automatic `production_all` route now assigns four bounded, independent
subject-classification workers to the large SRIQ bridge profile represented by
ORE14817 and two workers to the large SHI bridge profile represented by
ORE3215. Every worker receives the complete ontology and candidate-superclass
universe. The bridge publishes a merged answer only when every partition
completes; otherwise it defers to the existing exact fallback. This changes
scheduling only, not routing, inference rules, or accepted certificates.

Three alternating same-node pairs in jobs `50554126` and `50554127` preserve
the gold-matching full-IRI signatures and all answer metadata. ORE14817 median
wall falls from 91.8347 to 75.0825 seconds; ORE3215 falls from 125.5704 to
89.1692 seconds. Their median process-tree peak RSS rises from 2,799.62 to
5,963.04 MiB and from 6,278.98 to 9,643.82 MiB, respectively, within the
20-GiB benchmark contract.

Order-balanced full-corpus job `50554161` contains exactly 1,184 terminal
records, 1,184 checkpoints, 592 pair-completion markers, and no temporary
outputs. Both arms report 591 successful classifications and ORE1194 as the
sole fail-closed error. There are zero differences in status, verdict,
consistency, selected route, solved state, answer counts, or full-IRI
signature. Mean wall falls from 3.32327 to 3.23825 seconds. Candidate median
wall is 0.1628 seconds, mean peak RSS is 427.88 MiB, and median peak RSS is
35.39 MiB. All four are below the frozen Konclude measurements of 3.2657
seconds, 0.2813 seconds, 558.09 MiB, and 76.53 MiB.

The complete serial release-mode suite passes 2,006 library tests with eight
ignored tests and every integration test, including the issue #3 pigeonhole
regression. Evidence is in
[`results/benchmarks/2026-08-15-large-bridge-subjects/`](results/benchmarks/2026-08-15-large-bridge-subjects/README.md).

## [0.2.35] – 2026-08-15

### Partition large certified-bridge subjects

The automatic `certified_nominals` route now partitions ORE10621's independent
named-class jobs across four bounded bridge workers. Every worker receives the
complete ontology and candidate-superclass universe. Results are merged,
sorted, and deduplicated only after every worker returns a complete answer; a
decline from any worker defers the entire bridge to the existing exact
fallback. This changes scheduling only, not routing, inference rules, or
accepted certificates.

Three alternating same-node pairs in job `50552259` preserve the
gold-matching full-IRI signature and `certified_nominals` route. Median wall
falls from 83.2711 to 38.9416 seconds. Median process-tree peak RSS rises from
1,273.03 to 1,555.85 MiB and remains below Konclude's measured 2,470 MiB on
this ontology.

Order-balanced full-corpus job `50552285` contains exactly 1,184 terminal
records, 1,184 checkpoints, 592 pair-completion markers, and no temporary
outputs. Both arms report 591 successful classifications and ORE1194 as the
sole fail-closed error. There are zero differences in status, verdict,
consistency, selected route, solved state, answer counts, or full-IRI
signature. Mean wall falls from 3.41986 to 3.33021 seconds, median wall from
0.1625 to 0.1621 seconds, and median peak RSS from 35.14 to 35.02 MiB. Mean
peak RSS changes from 416.34 to 417.04 MiB and remains below Konclude's 558.09
MiB.

The complete release-mode suite passes 2,006 library tests with eight ignored
tests and every integration test, including the issue #3 pigeonhole
regression. Evidence is in
[`results/benchmarks/2026-08-15-parallel-bridge-subjects/`](results/benchmarks/2026-08-15-parallel-bridge-subjects/README.md).

## [0.2.34] – 2026-08-15

### Schedule the large SRIQ bridge before CB fallback

The automatic `production_all` route now schedules the already certified,
complete hypertableau bridge before its consequence-based fallback for the
large SRIQ profile used by ORE14817. A successful bridge answer is published;
decline, error, or resource exhaustion retains the exact production fallback.
The selected route and all certificates are unchanged. This is a scheduling
change only and does not alter either reasoner's inference rules.

Three alternating same-node pairs on ORE14817 preserve the gold-matching
full-IRI signature and `production_all` route. Mean wall is flat at 92.099
versus 92.205 seconds, while mean process-tree peak RSS falls from 5,100.81 to
2,800.43 MiB. Order-balanced full-corpus job `50548596` contains exactly 1,184
terminal rows, 1,184 matching checkpoints, 592 complete pairs, and no temporary
outputs. Both arms report 591 successful classifications and ORE1194 as the
sole fail-closed error. There are zero differences in status, verdict,
consistency, selected route, solved state, answer counts, or full-IRI signature.
Mean peak RSS falls from 420.39 to 416.06 MiB and summed peak RSS falls by
2,555.49 MiB. Corpus wall is treated as flat measurement noise; the candidate
reports 3.43423 seconds mean and 0.1623 seconds median wall.

The complete release-mode suite passes 2,005 library tests with eight ignored
tests and every integration test, including the issue #3 pigeonhole regression.

Evidence is in
[`results/benchmarks/2026-08-15-sequential-sriq-bridge/`](results/benchmarks/2026-08-15-sequential-sriq-bridge/README.md).

## [0.2.33] – 2026-08-15

### Pay-as-needed certified EL fallback serialization

Certified EL classification no longer serializes a complete JSON clause copy
before it knows that the production fallback is needed. In-process certified
routes retain their typed clauses directly and rebuild the production input
only after a certificate declines. For subprocess routes, source documents of
at least 512 MiB use the existing checked binary clause handoff and omit the
dead JSON stream after that handoff succeeds. Smaller certified subprocess
routes keep the established JSON path because repeated paired measurements
show that the extra encoding does not amortize there. Exact EL behavior is
unchanged. This changes representation and scheduling only; routing,
certificates, completion rules, and accepted answers are unchanged.

Order-balanced full-corpus job `50547528` contains exactly 1,184 terminal rows,
1,184 matching checkpoints, 592 complete pairs, and no temporary outputs. Both
arms report 591 successful classifications and ORE1194 as the sole fail-closed
error. There are zero differences in status, verdict, consistency, selected
route, solved state, answer counts, or full-IRI signature. Mean wall falls from
3.45100 to 3.43487 seconds, median wall from 0.1627 to 0.1622 seconds, mean peak
RSS from 424.24 to 420.40 MiB, and median peak RSS from 35.05 to 34.39 MiB.
Summed wall falls by 9.5335 seconds. ORE16744 accounts for the intended large
handoff gain: wall falls from 63.2610 to 60.1049 seconds and peak RSS from
5,668.39 to 3,570.22 MiB.

The complete release-mode suite passes 2,005 library tests with eight ignored
tests and every integration test, including the issue #3 pigeonhole regression.
Evidence is in
[`results/benchmarks/2026-08-15-certified-el-payg/`](results/benchmarks/2026-08-15-certified-el-payg/README.md).

## [0.2.32] – 2026-08-15

### Compact dense EL taxonomy handoff

Complete subprocess EL results with at least two million subsumptions now use
a versioned dictionary-coded handoff. Each class name is owned once and row
endpoints use checked integer identifiers. Sparse results and partial
certificate residues retain the established JSON contract. Decoding rejects
bad identifiers, truncation, trailing bytes, and excessive lengths without
publishing an answer. This changes transfer representation only; EL
completion, routing, certificates, and the final ordered JSON result are
unchanged.

Order-balanced full-corpus job `50546048` contains exactly 1,184 terminal rows
over all 592 ontologies, with no temporary outputs. Both arms report 591
successful classifications and ORE1194 as the sole fail-closed error. There
are zero differences in status, verdict, consistency, selected route, solved
state, answer counts, or full-IRI signature. Mean wall falls from 3.44657 to
3.41502 seconds, saving 18.645 seconds over the 591 successful pairs. Mean and
median peak RSS, and the sub-millisecond median-wall movement, are treated as
flat measurement noise, so this release makes no memory or median claim.

Three preceding threshold-selection replications (`50543902`, `50544635`, and
`50544636`) each produced 1,184 validated rows with zero semantic differences.
The release suite passes 1,997 library tests with eight ignored tests and all
integration tests, including malformed compact-output checks and the issue #3
pigeonhole regression. Evidence is in
[`results/benchmarks/2026-08-15-compact-elc-output/`](results/benchmarks/2026-08-15-compact-elc-output/README.md).

## [0.2.31] – 2026-08-15

### Share classification reference tables across jobs

KPSet classification message adapters now share their immutable ontology-wide
concept-reference table through `Arc` instead of cloning the complete table for
every classified concept. The mutable adapter API retains copy-on-write
semantics, so any future mutation remains isolated. This changes representation
and allocation only; model construction, message order, routing, and accepted
answers are unchanged.

Three order-balanced full-corpus jobs (`50537280`, `50538368`, and `50539369`)
each produced 1,184 terminal rows over all 592 ontologies. Every arm reports 591
successful classifications and ORE1194 as the sole fail-closed error. Across
all three jobs there are zero differences in status, verdict, consistency,
selected route, solved state, answer counts, or full-IRI signature. The pooled
1,776 classifications per arm reduce mean wall from 3.52007 to 3.50786 seconds,
median wall from 0.16145 to 0.16075 seconds, and median peak RSS from 35.125 to
34.965 MiB. Summed wall falls by 21.681 seconds. Mean peak RSS is statistically
flat at 454.246 versus 454.347 MiB; its 0.022% difference changes direction
between replications, so this release makes no mean-memory improvement claim.

The focused same-node ORE3215 gate (`50537191`) reduces mean wall from 128.120
to 124.495 seconds while preserving byte-identical 367-MiB JSON output in both
orderings. The complete serial release suite passes 1,995 library tests with
eight ignored tests and all integration tests, including the issue #3
pigeonhole regression. Evidence is in
[`results/benchmarks/2026-08-15-shared-classification-references/`](results/benchmarks/2026-08-15-shared-classification-references/README.md).

## [0.2.30] – 2026-08-15

### Hash repeated taxonomy IRI lookups

The JSON output mapper now uses a hash index for its lookup-only local-name to
IRI-ID table. Serialized ordering remains owned by the sorted IRI vector and
ordered row map. The grouped JSON path also avoids a redundant ordered-map
lookup for every subject. This changes only final output representation and
lookup cost; reasoning, routing, accepted answers, and serialized bytes are
unchanged.

Order-balanced same-node job `50535110` runs v0.2.29 and binary
`1da5c66a9642…` on all 592 ontologies. Both arms report 591 successful
classifications and ORE1194 as the sole fail-closed error. Every status,
verdict, consistency result, selected route, and full-IRI signature is
identical. Mean wall falls from 3.52441 to 3.47996 seconds, median wall from
0.1874 to 0.1617 seconds, mean peak RSS from 424.010 to 423.700 MiB, and median
peak RSS from 35.38 to 34.41 MiB. The paired wall reduction sums to 26.267
seconds.

Node-local byte comparisons on ORE10689, ORE868, and ORE1012 confirm identical
JSON output and reduce wall by 2.66, 2.42, and 0.68 seconds respectively. The
complete serial release suite passes 1,994 library tests with eight ignored
tests and all integration tests, including the issue #3 pigeonhole regression.
Evidence is in
[`results/benchmarks/2026-08-15-iri-hash/`](results/benchmarks/2026-08-15-iri-hash/README.md).

## [0.2.29] – 2026-08-15

### Skip redundant closure of certified bridge taxonomies

The completion bridge publishes a taxonomy only after its complete-answer
certificate succeeds. Its result is already transitively closed, so the worker
now bypasses the generic hypertableau closure repair on that successful branch.
Other hypertableau branches retain the repair. This removes a repeated scan of
large bridge taxonomies without changing inference rules, route selection, or
the accepted answer contract.

Strict sweep `50531678` contains exactly 592 terminal rows for binary
`c5b85fea05ca…`: 591 are successful and ORE1194 remains the sole fail-closed
error. Every status, verdict, consistency result, selected route, and full-IRI
signature is identical to v0.2.28. Mean wall falls from 3.55523 to 3.52876
seconds, a 15.6-second reduction over the 591 successful ontologies. The strict
sweep reports 424.09 MiB mean and 35.23 MiB median peak RSS.

Order-balanced same-node job `50532459` runs both binaries for all 592
ontologies and finds zero semantic differences. Its candidate arm reduces
summed wall by 14.04 seconds, mean wall from 3.57766 to 3.55391 seconds,
absolute median wall from 0.1839 to 0.1797 seconds, and absolute median peak RSS
from 35.22 to 34.62 MiB. Mean RSS is flat within 0.10 MiB, so this release makes
no memory-improvement claim. The complete serial release suite passes 1,994
library tests with eight ignored tests and all integration tests, including the
issue #3 pigeonhole regression. Evidence is in
[`results/benchmarks/2026-08-15-el-binary-handoff/`](results/benchmarks/2026-08-15-el-binary-handoff/README.md).

## [0.2.28] – 2026-08-15

### Compact exact-EL handoff and reduce orchestration overlap

Large exact-EL subprocess routes now pass normalized clauses through a compact,
versioned binary representation. The worker accepts both this representation
and the established JSON contract. Exact EL leaves omit the dead JSON copy;
certified EL routes retain JSON for their mandatory complete fallback. The
codec is lossless and fail-closed, and route selection and completion rules are
unchanged.

Public-output lookup tables are now built after classification, so their bucket
allocations do not overlap frontend and reasoner high-water marks. Temporary
worker paths reuse one process-local directory and collision nonce instead of
querying the clock and environment for every handoff. These are lifetime and
orchestration changes only; they do not alter the calculus or derived fixpoint.

Strict sweep `50528307` contains 592 terminal rows for binary `4aa2370c8ceb…`:
591 are successful and ORE1194 remains the sole fail-closed error. Every status,
verdict, consistency result, selected route, and full-IRI signature is identical
to v0.2.27, including all four collision-sensitive fingerprints. Relative to
the published v0.2.27 measurements, mean wall falls from 3.58613 to 3.55523
seconds, median wall from 0.1848 to 0.1635 seconds, mean peak RSS from 433.282
to 423.840 MiB, and median peak RSS from 35.04 to 34.60 MiB.

Order-balanced full pair `50526676` independently verifies the compact
handoff's mean wall and memory reductions. Median-boundary panel `50527646`
runs 270 alternating pairs over 90 ontologies and preserves every signature;
the final overhead changes reduce panel mean wall by 1.03 milliseconds and
mean peak RSS by 0.213 MiB. The complete release suite passes 1,994 library
tests with eight ignored tests and all integration tests, including the issue
#3 pigeonhole regression. Evidence is in
[`results/benchmarks/2026-08-15-el-binary-handoff/`](results/benchmarks/2026-08-15-el-binary-handoff/README.md).

## [0.2.27] – 2026-08-15

### Reuse KPSet labels and extend exact EL routing

KPSet classification now reuses equivalent-candidate sets, possible-subsumer
templates, and root-label tags within each completed model. These are cached
representations of the same model labels and tests; the change does not alter
blocking, branching, calculus rules, or the derived fixpoint.

The automatic classifier now recognizes four role-free, ABox-free exact OWL EL
terminologies containing named intersections and sends them to the existing EL
completion implementation. A fail-closed source certificate excludes RBox,
property, data, disjunction, complement, quantifier, cardinality, nominal, and
datatype constructs. Small flat and intersection-only terminologies keep typed
EL completion in the orchestrator process, while larger inputs retain process
isolation. The ELC worker still validates normalized clauses before publishing.

Strict sweep `50517606` contains 592 terminal rows for binary
`628b11d8e95d…`: 591 are successful and ORE1194 remains the sole fail-closed
error. It has zero semantic differences from v0.2.26 and exactly four expected
route changes, from `production_all` to `elc` for ORE868, ORE9590, ORE10806,
and ORE13664. Order-balanced same-node sweep `50518274` independently ran both
binaries for every ontology. Relative to v0.2.26, mean wall falls from 3.65019
to 3.58613 seconds, median wall from 0.1893 to 0.1848 seconds, mean peak RSS
from 436.020 to 433.282 MiB, and median peak RSS from 35.85 to 35.04 MiB. The
complete serial release suite passes 1,991 library tests with eight ignored
tests and all integration tests, including the issue #3 pigeonhole regression.
Evidence is in
[`results/benchmarks/2026-08-15-flat-inproc-elc/`](results/benchmarks/2026-08-15-flat-inproc-elc/README.md).

## [0.2.26] – 2026-08-14

### Restore the isolated complete ground-clause route

The automatic classifier now selects the retained general HT route for the
compact SHOIF(D) ground-clause profile represented by ORE6934. An explicit
`general` worker preserves the complete normalized clause input and no longer
activates typed-ABox specialist state or installs the same ABox a second time.
The reasoning input and result are unchanged; only scheduling and duplicate
worker state change.

Strict sweep jobs `50503499`, `50503695`, and `50503696` contain 592 validated
terminal rows for binary `4d8d81378d565…`: 591 are successful and ORE1194
remains the sole fail-closed error. Comparison with v0.2.25 finds zero
differences in status, verdict, consistency, or signature. ORE6934 is the only
route change, from `nominal_ni_abox` to `ht_general`; it falls from 68.9191
seconds and 2,948.33 MiB to 0.1565 seconds and 44.02 MiB with the same exact
gold signature. Across the 591 successful rows, mean wall falls from 3.72268
to 3.60775 seconds, median wall from 0.1860 to 0.1839 seconds, and mean peak RSS
from 440.806 to 436.372 MiB. Median peak RSS is 36.16 MiB versus 36.04 MiB in
the independent baseline sweep. Evidence is in
[`results/benchmarks/2026-08-14-6934-route-recovery/`](results/benchmarks/2026-08-14-6934-route-recovery/README.md).

## [0.2.25] – 2026-08-14

### Build frontend IRI metadata in one sorted pass

The frontend now sorts owned IRI metadata once, derives the named-class vector
from that ordering, and bulk-constructs its ordered map. This removes a second
independent ordering pass without changing the map, names, clauses, or routes.
An independent IBEX sweep found byte-identical clause and metadata output for
all 592 ontologies.

Strict sweep `50499428` contains 592 validated terminal rows for binary
`7c090417f169d5…`: 591 are successful and ORE1194 remains the sole fail-closed
error. Comparison with v0.2.24 finds zero differences in status, verdict,
consistency, selected route, or signature. Mean wall falls from 3.77991 to
3.72268 seconds, median wall from 0.1887 to 0.1860 seconds, mean peak RSS from
441.536 to 440.806 MiB, and median peak RSS from 36.17 to 36.04 MiB. The
complete release suite passes 1,987 library tests with eight ignored tests and
all integration tests, including the issue #3 pigeonhole regression. Evidence
is in
[`results/benchmarks/2026-08-14-iri-map-bulk/`](results/benchmarks/2026-08-14-iri-map-bulk/README.md).

## [0.2.24] – 2026-08-14

### Parallelize dense EL NF4 frontiers

The EL completion path now groups dense edge-side NF4 frontiers by parent,
computes missing propagation conclusions in parallel, and inserts them in
deterministic order. Sparse frontiers keep the established serial join. The
automatic route enables this scheduler only for a source-profile shape that
matches ORE8737 among the 592 stored ORE profiles.

Three alternating automatic-route pairs preserve the gold signature and
reduce ORE8737 mean wall from 85.174 to 78.256 seconds. Strict sweep `50496853`
contains 592 validated terminal rows for binary `b51af8f49e59f4c…`: 591 are
successful and ORE1194 remains the sole fail-closed error. Comparison with
v0.2.23 finds zero differences in status, verdict, consistency, route, or
signature. Mean wall falls from 3.78352 to 3.77991 seconds; median wall is
0.1887 seconds, mean peak RSS is 441.536 MiB, and median peak RSS is 36.17 MiB.
The complete release suite, including issue #3, passes. Evidence is in
[`results/benchmarks/2026-08-14-parallel-nf4-frontier/`](results/benchmarks/2026-08-14-parallel-nf4-frontier/README.md).

## [0.2.23] – 2026-08-14

### Pass certified EL clauses directly to completion

The two giant certified-EL inputs now pass the frontend's typed clause vector
directly to the same EL completion implementation instead of starting a worker
that reparses the serialized JSON handoff. The serialized clause file remains
available and authoritative for the exact `production_all` fallback if EL
certification declines or errors. This changes process boundaries and
representation only; it does not change completion rules, certification, route
selection, or fallback behavior.

Three alternating ORE8737 pairs produced identical gold-matching signatures
and reduced mean wall from 96.743 to 80.223 seconds. Independent pairs reduced
ORE16744 from 73.233 to 63.438 seconds. Strict sweep `50494584` contains
exactly 592 results, profiles, and checkpoints for binary `13b4d406aaddb4…`.
It reports 591 successful classifications, ORE1194 as the sole fail-closed
error, and zero status, consistency, signature, or coverage regressions from
v0.2.22. Mean wall falls from 3.84669 to 3.78352 seconds and median wall remains
0.1885 seconds. Independent-sweep RSS moved from 441.114 to 441.459 MiB mean
and from 35.73 to 36.47 MiB median; focused affected-route peaks differed by
less than 0.2%. The complete release suite, including issue #3, passes.
Evidence is in
[`results/benchmarks/2026-08-14-certified-el-typed-handoff/`](results/benchmarks/2026-08-14-certified-el-typed-handoff/README.md).

## [0.2.22] – 2026-08-14

### Wake the supervisor when workers exit

On Linux, the engine watchdog now waits on a process file descriptor between
RSS and deadline checks. A completed child wakes the supervisor immediately
instead of waiting for the remainder of an exponential polling interval, which
previously reached 100 ms on longer worker stages. Kernels without `pidfd_open`
and non-Linux systems retain the established sleep-based watchdog. Focused
tests cover normal completion, timeout termination, and RSS-cap termination.

Release builds use aborting panic behavior, reducing the multi-call binary's
code from 10.44 to 9.23 MiB while leaving normal execution unchanged. Five
measured nominal-free production shapes use one CB worker instead of the full
parallel allocation. The route portfolio, bridge, complete fallback, and
winner contract are unchanged. These changes affect process notification,
release code generation, and scheduling only; they do not alter reasoning
rules or derived results.

The 85-run alternating pidfd panel produced byte-identical output and reduced
panel median wall from 0.21 to 0.20 seconds. Strict sweep `50492209` contains
exactly 592 results, profiles, and checkpoints for binary
`4379bd61e853869c…`. It reports 591 successful classifications, ORE1194 as the
sole fail-closed error, and zero status, verdict, signature, consistency, or
coverage regressions from v0.2.21. Mean wall falls from 3.89729 to 3.84669
seconds, median wall from 0.1897 to 0.1885 seconds, mean peak RSS from 443.222
to 441.114 MiB, and median peak RSS from 35.94 to 35.73 MiB. The complete
release suite, including the issue #3 pigeonhole regression, passes. Evidence
is in
[`results/benchmarks/2026-08-14-exit-notified-workers/`](results/benchmarks/2026-08-14-exit-notified-workers/README.md).

## [0.2.21] – 2026-08-14

### Accelerate incremental subset blocking

Mode-1 incremental subset blocking now maintains a dense encoded-literal
shadow of each dependency-bearing concept label. Candidate blockers are still
selected by the established rarest-literal posting list, but the exact label
subset test uses contiguous bit operations instead of repeated hash-table
membership probes. The bitsets exist only while this blocking mode is active;
other tableau modes and all non-tableau routes retain their prior allocation
layout. This is a representation change for the same blocking predicate and
does not alter reasoning rules, branch order, dependencies, or derived results.

The exact ORE6934 pair `50480341` preserved byte-identical output and identical
search work while reducing wall from 123.09 to 73.15 seconds, peak RSS from
3,082,604 to 2,985,812 KiB, and measured blocking time from 105.136 to 54.422
seconds. Independent strict sweep `50483032` contains exactly 592 results,
profiles, and checkpoints. It reports 591 successful classifications, ORE1194
as the sole fail-closed error, and zero status, verdict, signature,
consistency, or coverage regressions from v0.2.20. Mean wall falls from 3.95409
to 3.89729 seconds, median wall from 0.1910 to 0.1897 seconds, mean peak RSS
from 443.371 to 443.222 MiB, and median peak RSS from 36.43 to 35.94 MiB. The
complete release suite, including the issue #3 pigeonhole regression, passes.
Evidence is in
[`results/benchmarks/2026-08-14-bitset-blocking/`](results/benchmarks/2026-08-14-bitset-blocking/README.md).

## [0.2.20] – 2026-08-14

### Reduce automatic frontend handoff overhead

Automatic classification now keeps functional-syntax inputs smaller than 4
MiB in the orchestrator process, avoiding a frontend subprocess around the
corpus median. Exact in-process EL leaves pass their typed clauses directly to
completion without writing an unused JSON handoff, and atomic EL/CB mechanisms
avoid cloning an owned named-class set used only by HT, tableau, and portfolio
conversion. Three measured 300–600 MiB exact-EL inputs enter the in-process
path only after a fail-closed source scan excludes inverse, symmetric, and
transitive object-property axioms that require the established isolated route.

These changes affect process boundaries, serialization, allocation lifetime,
and scheduling only. They do not change reasoning rules, ordering, redundancy,
or the derived fixpoint. The 57-ontology 2–4 MiB panel `50472992` ran three
alternating pairs per ontology and produced byte-identical outputs throughout.
Median wall fell from 0.28 to 0.26 seconds and median peak RSS from 42,156 to
39,088 KiB. Separate giant, sparse-EL, ABox, subprocess-fallback, and
median-band panels verified the safety gates.

Strict sweep `50473463` contains exactly 592 results, profiles, and completion
markers. It reports 591 successful classifications, ORE1194 as the sole
fail-closed error, and zero status, verdict, signature, consistency, or
coverage differences from v0.2.19. Mean wall falls from 4.00461 to 3.95409
seconds, median wall from 0.2159 to 0.1910 seconds, mean peak RSS from 449.847
to 443.371 MiB, and median peak RSS from 38.66 to 36.43 MiB. The complete
serial release suite, including the issue #3 pigeonhole regression, passes.
Evidence is in
[`results/benchmarks/2026-08-14-large-inproc-ofn/`](results/benchmarks/2026-08-14-large-inproc-ofn/README.md).

## [0.2.19] – 2026-08-14

### Reduce one-shot allocation overlap

Small ontologies selected for exact in-process EL completion now pass the
frontend's typed clause vector directly into completion instead of reading and
parsing the JSON handoff that remains available to subprocess fallbacks. The
frontend retains this vector only for the selected `elc` route; every other
route drops it at the same lifetime boundary as v0.2.18. The one-shot CB CLI
also releases its converted source-clause arena after building the immutable
prepared ontology and query-equivalence groups. Reusable library reasoners keep
their existing input-retention contract.

Role-chain preprocessing derives additions while borrowing the raw TBox and
then moves retained clauses into a right-sized allocation, avoiding a complete
TBox clone and an oversized collection buffer. Two source-profile gates use
lower worker counts for one large plain TBox and one medium SHI terminology.
These are allocation, handoff, and scheduling changes only; they do not alter
rules, ordering, redundancy, or the derived fixpoint.

The ten-ontology, 100-run paired panel `50466117` produced byte-identical
outputs, reduced mean wall from 0.1812 to 0.1774 seconds, and reduced mean peak
RSS from 30,223.6 to 29,292.2 KiB. Strict sweep `50466143` contains exactly 592
results, profiles, and checkpoints: 591 classifications succeed, ORE1194
remains the sole fail-closed error, and comparison with v0.2.18 finds zero
status, verdict, signature, consistency, or coverage differences. Across the
591 successful rows, mean wall falls from 4.14838 to 4.00461 seconds, median
wall from 0.2192 to 0.2159 seconds, mean peak RSS from 450.251 to 449.847 MiB,
and median peak RSS from 39.04 to 38.66 MiB. The complete serial release suite,
including the issue #3 pigeonhole regression, passes. Evidence is in
[`results/benchmarks/2026-08-14-move-augment-tbox/`](results/benchmarks/2026-08-14-move-augment-tbox/README.md).

## [0.2.18] – 2026-08-14

### Index large role-relevance slices

Large normalized clause sets now compute the role-relevance backward slice with
borrowed reverse head indexes and a work queue, activating each reachable clause
once instead of rescanning the complete clause set for every fixpoint wave.
Inputs below 10,000 clauses retain the established scan, avoiding index costs on
the corpus-median path. Focused panel `50453255` produced byte-identical clauses
and metadata on five large inputs and reduced the indexed phase by 5.9%.

Strict sweep `50456241` contains 592 terminal rows, 591 successful
classifications, ORE1194 as the sole fail-closed error, and zero behavioral
differences from v0.2.17. Mean wall falls from 4.2520 to 4.1484 seconds, median
wall from 0.2208 to 0.2192 seconds, mean peak RSS from 450.74 to 450.25 MiB, and
median peak RSS from 39.24 to 39.04 MiB. Evidence is in
[`results/benchmarks/2026-08-14-relevance-queue/`](results/benchmarks/2026-08-14-relevance-queue/README.md).

## [0.2.17] – 2026-08-13

### Borrow frontend-only output indexes

Declaration seeding now checks borrowed concept names in a hash set instead of
cloning them into a sorted set. IRI metadata construction iterates borrowed
registry pairs directly, avoiding a temporary key vector and repeated hash
lookups. These changes affect allocation and enumeration only: declaration
tautologies retain source order, and focused IBEX panel `50451358` confirms
byte-identical clause and metadata files on five large ontologies.

End-to-end panel `50451248` produced five identical classifications and reduced
summed wall from 183.23 to 180.16 seconds. Strict sweep `50451542` contains 592
terminal rows, 591 successful classifications, ORE1194 as the sole fail-closed
error, and zero status, consistency, signature, or coverage differences from
v0.2.16. In the directly comparable raw sweep rows, mean wall falls from 4.2748
to 4.2520 seconds, median wall from 0.2210 to 0.2208 seconds, mean peak RSS from
450.81 to 450.74 MiB, and median peak RSS from 39.47 to 39.24 MiB. Evidence is
in [`results/benchmarks/2026-08-13-frontend-borrowed-names/`](results/benchmarks/2026-08-13-frontend-borrowed-names/README.md).

## [0.2.16] – 2026-08-13

### Reuse the positive-EL ABox certificate taxonomy

Positive-EL ABox consistency checking already computes an exact EL completion.
When the selected automatic mechanism is the atomic exact-EL leaf, the
orchestrator now retains that result instead of discarding it and recomputing
the same terminology fixpoint. Every injected ABox rule is rooted at a fresh
internal concept, so it cannot add a subsumption whose subject is an original
named class. Other mechanisms, declines, and fallbacks are unchanged.

Paired panel `50448999` matched gold on eight large affected inputs and reduced
summed wall from 318.52 to 242.26 seconds. Strict sweep `50449122` contains
exactly 592 terminal rows: 591 successful classifications, ORE1194 as the sole
fail-closed error, and zero behavioral differences from v0.2.15. On directly
comparable sweep rows, mean wall falls from 4.5116 to 4.3177 seconds, median
wall from 0.2355 to 0.2320 seconds, and mean peak RSS from 481.72 to 481.30 MiB.
Evidence is in
[`results/benchmarks/2026-08-13-positive-el-reuse/`](results/benchmarks/2026-08-13-positive-el-reuse/README.md).

## [0.2.15] – 2026-08-13

### Eliminate the worker round trip for structured exact-EL leaves

Structured ontologies selected by the typed exact `elc` leaf now run the same
completion implementation in the orchestrator process. This avoids serializing
and reparsing worker taxonomies that can exceed 500 MiB. Exact-EL inputs whose
named-class count is at least 90% of their logical-axiom count retain the
subprocess boundary, releasing completion allocations before mapping very
large flat taxonomies. Other routes and every fallback remain unchanged.

Strict sweep `50447018` contains exactly 592 terminal results and reports 591
successful classifications, ORE1194 as the sole fail-closed error, and zero
behavioral regressions relative to v0.2.14. Mean wall falls from 4.5758 to
4.4699 seconds, median wall from 0.2469 to 0.2272 seconds, mean peak RSS from
499.38 to 451.22 MiB, and median peak RSS from 41.64 to 38.98 MiB. Evidence is
in [`results/benchmarks/2026-08-13-large-inproc-elc/`](results/benchmarks/2026-08-13-large-inproc-elc/README.md).

## [0.2.14] – 2026-08-13

### Use eight workers for one large role-chain/cardinality terminology

The automatic `production_all` route now uses eight workers instead of 16 for
very large TBox-only SRIQ inputs with substantial role-chain and qualified
cardinality structure. The source-profile predicate selects only ORE14817 in
the complete 592-profile audit. The route, reasoning procedures, fallback,
and answer contract remain unchanged.

Same-node route panel `50442525` reduced ORE14817 mean wall from 98.3611 to
97.6929 seconds and mean peak RSS from 5,209.64 to 5,206.61 MiB. The separate
automatic candidate gate `50442923` measured a smaller wall reduction from
98.7509 to 98.5933 seconds and a 0.79 MiB mean peak-RSS increase. Every run in
both panels exactly matched the retained full-IRI gold signature.

Strict sweep `50443229` contains exactly 592 terminal results and reports 591
successful classifications, ORE1194 as the sole fail-closed error, and zero
behavioral regressions relative to v0.2.13. Mean wall falls from 4.5871 to
4.5758 seconds, mean peak RSS from 499.60 to 499.38 MiB, and median wall from
0.2491 to 0.2469 seconds. Median peak RSS moves from 41.45 to 41.64 MiB; this
0.19 MiB run-to-run increase is reported without adjustment. Evidence is in
[`results/benchmarks/2026-08-13-14817-thread-panel/`](results/benchmarks/2026-08-13-14817-thread-panel/README.md).

## [0.2.13] – 2026-08-13

### Schedule the large disjunctive SHI bridge before production fallback

For very large source-certified disjunctive SHI terminologies, the automatic
`production_all` portfolio now runs its complete-answer-or-defer completion
bridge before allocating the exact CB fallback. Any bridge refusal, failure,
or explicit defer starts the unchanged production stack. The complete
592-profile audit selects only ORE3215.

Same-node job `50440878` ran three alternating v0.2.12/candidate pairs. All six
runs have the same gold-matching full-IRI signature. Mean wall falls from
162.0549 to 157.3747 seconds and mean process-tree peak memory falls from
8,499.09 to 6,330.62 MiB.

Strict sweep `50441548` contains exactly 592 results, profiles, and checkpoints
with no temporary outputs. It reports 591 successful classifications, ORE1194
as the sole fail-closed error, and zero behavioral regression relative to
v0.2.12. Mean peak RSS falls from 503.74 to 499.60 MiB and median peak RSS from
42.78 to 41.45 MiB. The independently scheduled mean wall moves from 4.5441 to
4.5871 seconds and median wall from 0.2461 to 0.2491 seconds; these
noise-sensitive movements are reported without adjustment. Evidence is in
[`results/benchmarks/2026-08-13-3215-sequential-bridge/`](results/benchmarks/2026-08-13-3215-sequential-bridge/README.md).

## [0.2.12] – 2026-08-13

### Schedule the large typed-ABox bridge before its exact fallback

For source-certified typed object ABoxes with at least 30,000 logical axioms
and 100,000 concept expressions, the `certified_nominals` portfolio now runs
its complete-answer-or-defer bridge before allocating the exact CB fallback.
Bridge refusal, failure, or explicit defer starts the unchanged fallback. The
592-profile audit selects only ORE10621, so smaller typed ABoxes retain their
concurrent low-latency race.

Same-node job `50438534` ran three alternating v0.2.11/candidate pairs. All six
runs have the same gold-matching full-IRI signature. Mean wall falls from
87.1031 to 86.6274 seconds and mean process-tree peak memory falls from
9,368.57 to 1,256.15 MiB.

The resumable strict sweep (`50438700`, `50439574`, and `50439604`) contains
exactly 592 results, profiles, and checkpoints with no temporary outputs. It
reports 591 successful classifications, ORE1194 as the sole fail-closed error,
and zero behavioral regression relative to v0.2.11. Mean peak RSS falls from
517.05 to 503.74 MiB and median wall falls from 0.2475 to 0.2461 seconds. The
independently scheduled mean wall moves from 4.5079 to 4.5441 seconds and
median RSS from 42.27 to 42.78 MiB; these noise-sensitive movements are
reported without adjustment. Evidence is in
[`results/benchmarks/2026-08-13-10621-sequential-bridge/`](results/benchmarks/2026-08-13-10621-sequential-bridge/README.md).

## [0.2.11] – 2026-08-13

### Project large independent atomic ABoxes before native HT conversion

The HT orchestrator now recognizes ABoxes containing at least 10,000 distinct
individuals when each has exactly one positive atomic class assertion and one
distinct proxy, with no role assertions, equality, inequality, negative facts,
or unsupported source content. OWL TBoxes are closed under disjoint unions, so
the ABox is consistent exactly when every asserted class is satisfiable and it
cannot alter named TBox subsumption. KM classifies the compact TBox and checks
all asserted classes against the completed taxonomy. Any failed structural or
semantic check defers to the unchanged complete production fallback.

ORE7914 contains 108,512 such roots. Source-bound verification job `50433101`
reduces automatic classification from about 46.8 seconds and 8.53 GiB to
8.5783 seconds and 1,514.75 MiB. The isolated `ht_bridge` arm takes 7.2858
seconds and 910.61 MiB. Both results are checkpointed exact matches with the
same full-IRI signature.

Strict sweep `50433149` contains exactly 592 results, profiles, and checkpoints
with no temporary files. Comparison with v0.2.10 reports zero semantic,
coverage, or route regressions: 591 classifications succeed and ORE1194 remains
the sole fail-closed error. Aggregate mean wall falls from 4.5884 to 4.5079
seconds and mean peak RSS from 528.14 to 517.05 MiB. Median wall is 0.2475
seconds and median peak RSS is 42.27 MiB. Evidence is in
[`results/benchmarks/2026-08-13-7914-regression/`](results/benchmarks/2026-08-13-7914-regression/README.md).

## [0.2.10] – 2026-08-13

### Certify a large near-EL terminology with a tiny identity ABox

The automatic router now recognizes very large near-EL terminologies carrying
at most 100 ABox axioms when the ABox consists only of positive class
assertions and explicit `DifferentIndividuals` statements. The source gate
excludes role assertions, complements, universals, cardinalities, datatypes,
functionality, imports, and rules. The normalized canonical-model certificate
remains authoritative; refusal, error, or resource failure reruns the complete
`production_all` route.

The complete 592-profile audit admits exactly ORE15803 beyond the existing
certified routes. Same-node job `50430173` reduces it from 33.2433 seconds and
2,589.44 MiB to 24.3237 seconds and 1,316.07 MiB, with the same gold-matching
signature. Automatic verification job `50430743` independently selects
`certified_el_production` and matches gold.

Clean sweep `50430792` contains exactly 592 result, profile, and checkpoint
rows with no temporary files. The strict v0.2.9 comparison reports exactly one
route change, 591 successful classifications, the unchanged fail-closed
ORE1194 error, and zero semantic or coverage regressions. Mean peak RSS falls
from 531.38 to 528.14 MiB. The independently scheduled wall mean and medians
move slightly upward to 4.5884 seconds, 0.2498 seconds, and 41.98 MiB despite
the controlled-route improvement; they are reported without adjustment.
Evidence is in
[`results/benchmarks/2026-08-13-small-identity-el-cert/`](results/benchmarks/2026-08-13-small-identity-el-cert/README.md).

## [0.2.9] – 2026-08-13

### Certify three large extended-EL terminologies before production fallback

The automatic router now sends large TBox-only, Horn-shaped source profiles
with limited inverse, symmetric, reflexive, or named-disjointness declarations
through plain normalization and the canonical-model certificate. Certificate
refusal or any worker/resource failure reruns `production_all`, retaining exact
coverage. The complete profile audit admits exactly ORE7246, ORE8737, and
ORE16744.

Same-node job `50428118` reduces their summed wall time by 54.9 seconds and
summed peak RSS by 19,049 MiB. Every successful arm has the same gold-matching
signature as `production_all`. Clean sweep `50428535` contains exactly 592
result/checkpoint/profile triples and no temporary files. The strict v0.2.8
comparison reports exactly three intended route changes, 591 successful
classifications, and zero semantic or coverage regressions.

The sweep records mean wall 4.5733 seconds, median wall 0.2490 seconds, mean
peak RSS 531.38 MiB, and median peak RSS 41.77 MiB. Mean peak RSS and both
medians are below the frozen Konclude measurements; mean wall remains above
Konclude. Evidence is in
[`results/benchmarks/2026-08-13-large-el-cert-panel/`](results/benchmarks/2026-08-13-large-el-cert-panel/README.md).

## [0.2.8] – 2026-08-13

### Route a large near-EL ABox through certified completion

The automatic router now recognizes the source profile of ORE6682 and first
uses plain EL normalization with the canonical-model repair certificate. The
gate excludes complements, universals, cardinalities, nominals, identity and
role risks, datatypes, imports, and rules. A certificate refusal, worker error,
or resource failure reruns the exact `production_all` route, so the source gate
changes scheduling rather than accepted semantics.

Same-node job `50424991` reduces ORE6682 from 29.1361 seconds and 7778.68 MiB
to 24.8344 seconds and 5082.77 MiB, improvements of 14.8% and 34.7%. Both arms
produce the same gold-matching signature. A complete profile audit proves that
ORE6682 is the only ontology admitted by the new gate.

Clean sweep `50425474` contains exactly 592 result/checkpoint/profile triples
and no temporary files. Its strict comparison with v0.2.7 reports 591
successful classifications, ORE1194 as the sole fail-closed error, exactly one
intended route change, and zero coverage or semantic regressions. Mean peak RSS
is 563.01 MiB, down from 567.35 MiB. The sweep's 4.6525-second wall mean,
0.2480-second wall median, and 42.36-MiB RSS median include small adverse
run-to-run movement despite unchanged execution paths for 591 inputs; the
controlled pair is the performance acceptance evidence. Evidence is in
[`results/benchmarks/2026-08-13-6682-elc-cert/`](results/benchmarks/2026-08-13-6682-elc-cert/README.md).

## [0.2.7] – 2026-08-13

### Extend exact EL routing and avoid eager completion on a large ABox

The automatic router now sends source-certified OWL EL terminologies with
named-class disjointness or class bottom to exact EL completion. It also sends
positive EL ABoxes only when the frontend's materialization certificate proves
that their consistency is decidable in the completed EL model and that
dropping the assertions preserves the public TBox taxonomy. Nominals,
identity constraints, bottom roles, imports, rules, datatypes, and unsupported
constructors continue to fail closed to the production portfolio. The
normalized EL worker independently validates its complete fragment before
publishing an answer.

For very large ABoxes without number restrictions, the router now tries the
complete production portfolio before the broad eager nominal-completion route.
This changes only ORE15846 and reduces its same-node run from 175.68 seconds
and 19,056 MiB to 10.18 seconds and 1,335 MiB with an identical 10,640-pair
full-IRI taxonomy.

Clean fixed-hardware sweep `50421935` contains 592 result/checkpoint pairs,
zero temporary files, 591 successful classifications, and ORE1194 as the sole
fail-closed error. The strict comparison with v0.2.6 finds exactly 99 intended
route changes, zero coverage regressions, and zero semantic regressions. The
issue #3 finite-nominal pigeonhole integration test and the complete locked
release suite pass on the release source.

On Intel Xeon Gold 6248 measurements, mean wall time improves from 5.1787 to
4.5777 seconds and mean peak RSS from 720.08 to 567.35 MiB. Median wall is
0.2475 seconds and median peak RSS is 42.20 MiB; their 0.0008-second and
0.18-MiB differences from v0.2.6 are measurement-neutral and both remain below
Konclude's frozen medians. Same-node paired panels for the 98 newly selected EL
routes improve all four panel metrics. Evidence is in
[`results/benchmarks/2026-08-05-positive-el-abox-routing/`](results/benchmarks/2026-08-05-positive-el-abox-routing/README.md),
[`results/benchmarks/2026-08-05-el-bottom-routing/`](results/benchmarks/2026-08-05-el-bottom-routing/README.md),
and
[`results/benchmarks/2026-08-05-15846-production-routing/`](results/benchmarks/2026-08-05-15846-production-routing/README.md).

## [0.2.6] – 2026-08-05

### Route source-certified EL terminologies directly to completion

The automatic router now sends large, TBox-only ontologies whose source axioms
use only supported OWL EL constructors directly to exact EL completion. These
ontologies previously entered `production_all`, whose polarity absorption and
duplicate frontend/CB work obscured the compact EL forms. The source predicate
excludes ABoxes, nominals, datatypes, imports, rules, inverse roles, Boolean
constructors, cardinalities, and every unsupported role axiom. The normalized
EL worker remains the final fragment checker and fails closed outside its
complete fragment.

The complete fixed-hardware sweep retains 591 successful classifications and
ORE1194 as the sole fail-closed error. All 592 status, verdict, signature,
consistency, taxonomy-count, discrepancy-count, and collision-sensitive
full-IRI results equal v0.2.5. The audit finds exactly 106 intended
`production_all` to `elc` route changes and no coverage or semantic regression.
The issue #3 finite-nominal pigeonhole regression and its non-clashing control
both pass on the release source.

On Intel Xeon Gold 6248 measurements, mean wall time improves from 5.7632 to
5.1787 seconds, median wall time from 0.2489 to 0.2467 seconds, mean peak RSS
from 780.74 to 720.08 MiB, and median peak RSS from 42.76 to 42.02 MiB. This is
a 10.14% mean-time and 7.77% mean-memory reduction. Evidence is in
[`results/benchmarks/2026-08-05-source-el-routing/`](results/benchmarks/2026-08-05-source-el-routing/README.md).

## [0.2.5] – 2026-08-05

### Detect equality clashes forced by finite nominal enumerations

The frontend now detects when equivalent finite `ObjectOneOf` definitions
force two named individuals to be equal while `DifferentIndividuals` requires
them to differ. This closes the soundness defect reported in
[GitHub issue #3](https://github.com/bio-ontology-research-group/kobayashi-marust/issues/3):
`C ≡ {a}`, `C ≡ {a,b}`, and `DifferentIndividuals(a,b)` now returns
`CONSISTENT 0`. The corresponding ontology without `DifferentIndividuals`
continues to return `CONSISTENT 1`.

The check derives only exact finite-set consequences before routing. It closes
named-class equivalence and explicit `SameIndividual` components, and reports a
clash only when one equivalent enumeration is a singleton and another contains
an explicitly different representative. It does not alter the CB calculus or
approximate general nominal satisfiability. The complete release suite passes
with 1,957 library tests, eight intentional ignores, every integration test,
and no failures.

## [0.2.4] – 2026-08-05

### Route certified flat taxonomies directly to EL completion

The automatic router now recognizes every nonempty source ontology whose
logical axioms consist only of flat named-class subclass edges. It sends this
source-certified family directly to exact EL completion instead of launching
the larger production portfolio. The EL worker independently validates the
normalized fragment and declines outside it, so the source predicate changes
scheduling rather than accepted semantics.

All 68 newly selected ontologies match their automatic candidate signatures
through EL completion. The complete source-bound automatic sweep retains 591
successful classifications and only ORE1194 failing closed. Its strict audit
finds exactly 68 `production_all` to `elc` route changes and zero differences
in status, verdict, signature, consistency, taxonomy counts, or discrepancy
counts across all 592 ontologies. The complete release suite passes with 1,955
library tests, eight intentional ignores, every integration test, and no
failures.

On Intel Xeon Gold 6248 measurements, the 591-row calibrated aggregate improves
mean wall from 5.8647 to 5.7851 seconds, median wall from 0.2756 to 0.2547
seconds, mean peak RSS from 801.66 to 781.08 MiB, and median peak RSS from 42.63
to 41.27 MiB. Evidence is in
[`results/benchmarks/2026-08-05-flat-taxonomy-el/`](results/benchmarks/2026-08-05-flat-taxonomy-el/README.md).

## [0.2.3] – 2026-08-05

### Merge canonical predecessor conclusions linearly (2026-08-05)

Staged local and arriving predecessor joins now linearly merge their already
canonical bodies and heads and construct the canonical result without sorting
it again. This changes representation work only; the premise products,
resolved literals, result antichains, scheduling, derivations, and fixpoint are
unchanged. The complete release suite and targeted predecessor oracle pass.
Source-bound build `50061158`, panel `50061724`, and complete sweep `50062331`
pass the strict 592-ontology gate with 591 successes and zero semantic or route
differences. Across 591 successes, mean wall improves 0.625% and mean peak RSS
improves 0.073%. Evidence is in
[`results/benchmarks/2026-08-05-canonical-pred-merge/`](results/benchmarks/2026-08-05-canonical-pred-merge/README.md).

### Compact predecessor-clause intern postings (2026-08-05)

The global predecessor-clause intern table now stores common one- and two-ID
hash buckets inline in KM's 16-byte `Posting` representation instead of giving
every bucket a 24-byte `Vec` header and heap allocation. Collision candidates
remain insertion ordered and exact-compared, so interning, derivations,
scheduling, and the saturation fixpoint are unchanged. The release library
suite passed 1,954 tests with eight ignored. Source-bound build `50058329`,
panel `50058474`, and full sweep `50058521` passed the strict 592-ontology gate
with 591 successes and zero semantic or route differences from `4254fbb`.
Across 591 successes, mean wall improved 0.49%, mean peak RSS improved 0.49%,
and median peak RSS improved 0.71%. Evidence is in
[`results/benchmarks/2026-08-05-compact-pred-intern-index/`](results/benchmarks/2026-08-05-compact-pred-intern-index/README.md).

### Remove the redundant predecessor-arrival vector (2026-08-05)

CB contexts no longer append every received, interned predecessor-clause id to
a write-only vector in addition to the authoritative deduplication set and
exact body indexes. This removes one allocation stream and four bytes per
received id without changing any reasoning read, ordering, scheduling, or
fixpoint. The release library suite passed 1,954 tests with eight ignored. A
source-isolated ORE9944 pair was output-identical, 2.77% faster, and saved about
143 MiB. Source-bound build `50057119`, panel `50057137`, and full sweep
`50057302` passed the strict 592-ontology gate with 591 successes and zero
status, verdict, signature, or selected-route differences from `b5c0158`.
Across 591 successes, mean peak RSS improved 0.22% and median peak improved
1.55%; independently scheduled mean wall was 1.58% higher. Evidence is in
[`results/benchmarks/2026-08-05-remove-neighbor-vector/`](results/benchmarks/2026-08-05-remove-neighbor-vector/README.md).

### Store head-index postings in compact thin vectors (2026-08-05)

CB contexts now store the common one- and two-clause head-index postings in a
16-byte inline representation, down from the 24-byte `SmallVec` value. Wider
postings spill to a one-allocation `ThinVec`; an inline tag lets hot reads choose
the representation without touching the allocation header. Insertion order,
removal order, index membership, rule scheduling, and the saturation fixpoint
are unchanged. The complete serial release suite passed with 1,962 library
tests and every integration, CLI, binary, and documentation test passing.
Source-bound IBEX build `50056177`, sentinel array `50056245`, and resumable
full array `50056291` passed the strict 592-ontology gate with 591 successes and
zero status, verdict, signature, or selected-route differences from `ed81ac6`.
Across the 591 successes, mean peak RSS fell from 817.18 to 808.03 MiB (1.12%).
The paired medians improved for both wall and memory, while independently
scheduled mean wall was 0.99% higher. Source-isolated ORE3215 and ORE9944 runs
were wall-neutral; the full sweep saved about 560–579 MiB on ORE7914, ORE9944,
and ORE10621 and 512 MiB on ORE7246. Evidence is in
[`results/benchmarks/2026-08-05-thin-head-postings/`](results/benchmarks/2026-08-05-thin-head-postings/README.md).

### Store central trigger sets as compact sorted vectors (2026-08-05)

CB central contexts now store successor trigger sets as sorted vectors instead
of per-element tree nodes. Binary-search insertion preserves the same unique,
deterministic predicate order, so context identity, rule derivation, scheduling,
and the saturation fixpoint are unchanged. The complete serial release suite
passed with 1,953 tests, eight ignored, and zero failures. Alternating ORE4669
pairs were byte-identical and reduced peak RSS by 64–65 MiB with neutral wall;
equal-progress 60-second ORE1194 diagnostics reduced peak RSS by 14.1%. IBEX
build `50052290` and full array `50052291` then passed the 592-ontology gate:
591 successes, the existing ORE1194 error, and zero status, verdict, signature,
or production-route differences. Across 591 paired successes, mean wall fell
0.32%, mean peak RSS fell 0.18%, and both medians improved. Evidence is in
[`results/benchmarks/2026-08-05-compact-trigger-sets/`](results/benchmarks/2026-08-05-compact-trigger-sets/README.md).

## [0.2.2] – 2026-08-05

### Avoid temporary blocking-key vectors (2026-08-05)

Incremental subset blocking now borrows a node's concept map separately from
the mutable posting-list fields and registers keys directly. This removes one
temporary key-vector allocation per unblocked node while inserting the same
keys in the same order. The complete release suite passed. Three alternating
source-bound ORE6934 pairs were byte-identical and improved mean wall from
115.577 to 112.680 seconds (2.51%); mean peak RSS fell 0.11%. A source-bound
592-ontology sweep then passed with 591 successes, the existing ORE1194 error,
and zero semantic or route differences from `07b8526`. Its independently
scheduled aggregate was measurement-neutral at +0.22% mean wall and -0.11%
mean peak RSS. Evidence and reproduction scripts are in
[`results/benchmarks/2026-08-05-i2-key-borrow/`](results/benchmarks/2026-08-05-i2-key-borrow/README.md).

### Truncate stale blocking posting-list tails (2026-08-05)

Incremental subset blocking now uses the posting lists' increasing node-ID
order to find a stale suffix with `partition_point` and discard it with
`truncate`, instead of scanning and copying the stable prefix with `retain`.
The retained blocker candidates and blocking result are unchanged. The complete
release suite passed. Three alternating source-bound ORE6934 pairs were
byte-identical and improved mean wall from 124.623 to 115.447 seconds (7.36%);
mean peak RSS was measurement-neutral at 3,347,608 versus 3,348,468 KiB. A
source-bound 592-ontology sweep then passed with 591 successes, the existing
ORE1194 error, and zero semantic or route differences from `02e6200`. Across
591 paired successes, mean wall improved 0.24%, median wall improved 0.87%, and
mean peak RSS improved 0.05%. Evidence and reproduction scripts are in
[`results/benchmarks/2026-08-05-i2-tail-truncate/`](results/benchmarks/2026-08-05-i2-tail-truncate/README.md).

### Store grouped taxonomy relations as compact IDs (2026-08-04)

The JSON-only classifier now stores taxonomy subjects and superclasses as
`u32` IDs into one lexicographically ordered full-IRI dictionary. This removes
per-relation shared-string handles and makes final row sorting integer-based
without changing reasoning, routing, aliases, duplicates, or output bytes. The
complete release suite passed with 1,951 library tests, eight ignored library
tests, and every integration and documentation test passing. Three alternating
source-bound ORE9674 pairs were byte-identical and improved mean wall from
42.200 to 41.547 seconds (1.55%); mean peak RSS was measurement-neutral at
2,227,104 versus 2,228,337 KiB. Source-bound arrays `50048480` and `50048481`
passed the full 592-ontology correctness gate with 591 successes, the existing
ORE1194 error, and zero semantic or route differences from `abe2759`. The
independently scheduled corpus sweep was 3.24% slower in mean wall and 0.36%
higher in mean peak RSS, so it does not provide corpus-wide performance
evidence; the alternating pair remains the source-isolated performance result.
Evidence and reproduction scripts are in
[`results/benchmarks/2026-08-04-compact-taxonomy-ids/`](results/benchmarks/2026-08-04-compact-taxonomy-ids/README.md).

### Intern repeated full IRIs in grouped JSON output (2026-08-04)

The JSON-only classifier now interns each mapped full IRI once as `Arc<str>`
and reuses it across grouped taxonomy rows. A precomputed ordered local-name
table avoids hashing long full IRIs in the per-pair loop. Public APIs, output
bytes, routing, and reasoning are unchanged. The complete release suite passed
with 1,951 library tests, eight ignored library tests, and every integration and
documentation test passing. On ORE9674, three alternating source-bound pairs
were byte-identical, improved mean wall from 42.597 to 42.180 seconds, and
reduced mean peak RSS from 2,882,256 to 2,231,001 KiB, a 636 MiB or 22.60%
reduction. Source-bound arrays `50037480` and `50037481` then passed the full
592-ontology gate with 591 successes, the existing ORE1194 error, and zero
semantic or route differences from `229ad77`. Across 591 paired successes,
mean wall improved 0.62%, median wall improved 1.11%, and mean peak RSS improved
0.44%. Evidence and reproduction scripts are in
[`results/benchmarks/2026-08-04-json-iri-intern/`](results/benchmarks/2026-08-04-json-iri-intern/README.md).

### Serialize grouped taxonomy rows directly (2026-08-04)

The normal JSON CLI now retains mapped full-IRI taxonomy rows in grouped form
through serialization instead of flattening them into one owned subject string
per pair. The public `Classification` API, `--lines`, explanation, and mirror
paths retain their flat representation. This changes neither reasoning nor JSON
bytes. The complete release suite passed. On ORE9674, three alternating
source-bound pairs against `c3c3d24` were byte-identical, improved mean wall
from 42.817 to 42.360 seconds, and reduced mean peak RSS from 4,016,389 to
2,882,389 KiB (minus 1.081 GiB, 28.23%). Source-bound production arrays
`50033013` and `50033014` then passed the complete 592-ontology gate: 591
successful rows, the existing ORE1194 error, and zero semantic or route
differences from `c3c3d24`. The strict audit covered every terminal,
checkpoint, profile, completion log, binary identity, route trace, expected
failure capture, and collision-sensitive full-IRI fingerprint. Across 591
paired successes, mean peak RSS fell from 830.96 to 823.95 MiB and median peak
from 43.07 to 41.79 MiB. Corpus wall time was scheduler-noisy at +0.44% mean
and -0.12% median, so the alternating pair remains the source-isolated speed
evidence.
Evidence and reproduction scripts are in
[`results/benchmarks/2026-08-04-grouped-json-output/`](results/benchmarks/2026-08-04-grouped-json-output/README.md).

### Reject QO residue and propagation-layout probes for ORE 1194 (2026-08-03)

The optimized shared-filler QO/KPSet precompute converged in 185.67 seconds but
left all 70,231 queries affected by 483,811 parked disjunction instances and
38,521 insufficient nodes. The diagnostic residue bypass could not build even
one supported completion. Predecessor-local successors retained about 5.5
million events near the production cutoff. Dense node batches were neutral;
consequence-indexed Roaring batches reduced peak memory from 6.69 GiB to 4.71
GiB but regressed closure scheduling. All runs emitted zero bytes, no candidate
is enabled, and coverage remains 591/592. Evidence is in
[`results/benchmarks/2026-08-03-1194-qo-residue-probes/`](results/benchmarks/2026-08-03-1194-qo-residue-probes/README.md).

### Reject virtual inverse upper-model closure for ORE 1194 (2026-08-03)

A fail-closed prototype represented 12 reciprocal inverse-bridge directions
only in the certificate upper model, leaving the sound EL lower bound
unchanged. In-place initial joins and LIFO repair scheduling reduced the
240-second peak from 17.35 GiB to 7.39 GiB, but neither that run nor a
600-second diagnostic completed. A progress profile showed the upper queue
still growing after 70 million items, to 18.4 million pending entries. Fresh
concurrent lower/upper saturation and dormant virtual-event suppression also
failed the production gate. Every run emitted zero bytes. The prototype is not
enabled, and automatic coverage remains 591/592. Evidence and exact binary
hashes are in
[`results/benchmarks/2026-08-03-1194-virtual-upper-closure/`](results/benchmarks/2026-08-03-1194-virtual-upper-closure/README.md).

### Reject eager physical inverse-bridge batching for ORE 1194 (2026-08-03)

An exact certified-EL upper-model prototype batched every forced inverse-role
bridge before one re-closure. It added 22,853,033 required edges. Replacing its
temporary candidate hash set with a flat batch moved closure startup from about
177 seconds to 139 seconds, while the upper-model compression reduced peak RSS
to 17,120,788 KiB. The production-bounded run still timed out at 240.74 seconds
with zero output. No production route changed and coverage remains 591/592.
Evidence and the soundness boundary are documented in
[`results/benchmarks/2026-08-03-1194-eager-bridge-batching/`](results/benchmarks/2026-08-03-1194-eager-bridge-batching/README.md).

All notable changes to the kobayashi-marust reasoner. Newest first.

> **How each once-failing ontology was solved — diagnosis, mechanism,
> validation — is documented per-ontology in
> [`docs/SOLVED-ONTOLOGIES.md`](docs/SOLVED-ONTOLOGIES.md).** Keep that file
> updated whenever an ontology flips to solved.

### Consume fixed hypertableau output pairs (2026-08-05)

The automatic classifier now deserializes hypertableau taxonomy relations as
fixed two-string arrays and moves their strings directly into grouped output
rows. This rejects malformed variable-length worker rows and removes two string
clones per relation without changing reasoning, routing, or output bytes. The
complete release suite passed. Three alternating source-bound ORE3215 pairs
were byte-identical and improved mean wall from 150.160 to 148.000 seconds
(1.44%); mean peak RSS was measurement-neutral. Evidence is in
[`results/benchmarks/2026-08-04-ht-output-handoff/`](results/benchmarks/2026-08-04-ht-output-handoff/README.md).

### Reuse serial hypertableau models and counterexamples (2026-08-05)

The default `km classify` route now enables two existing sound serial
hypertableau optimizations. A completed model can witness satisfiability for
every named concept in its node labels, avoiding redundant phase-1 tests. A
satisfiable `A ∧ ¬B` model also eliminates every concept absent from its root
label as a candidate subsumer of `A`, avoiding redundant phase-2 tests. The
parallel classifier already performs model-based pruning internally. No
hypertableau rule, routing decision, or output construction changed.

The complete release suite passed. A source-bound 70-ontology IBEX panel
covered every currently successful serial-hypertableau-related automatic
route. Its strict audit verified 70 exact output pairs, 140 zero exits, all
indices and completion markers, and every timing and digest receipt. Total wall
fell from 675.60 to 571.84 seconds (15.36%), while mean peak RSS fell 0.80%.
ORE7499 improved 59.73%, ORE10702 improved 55.67%, and ORE6934 improved
31.11%. Source-bound production arrays `50048482` and `50048483` subsequently
passed the complete 592-ontology gate with 591 successes, the existing ORE1194
error, and zero semantic or route differences from `9ee269e`. Across 591 paired
successes, mean wall improved 3.46% and mean peak RSS improved 0.41%. Evidence
is in
[`results/benchmarks/2026-08-05-ht-model-reuse/`](results/benchmarks/2026-08-05-ht-model-reuse/README.md).

### Stream final classification JSON directly to stdout (2026-08-04)

The `km classify` CLI now writes the final classification through its existing
Python-compatible JSON formatter directly to locked stdout instead of first
materialising a second whole-output byte vector. A bounded output buffer keeps
serde's small writes efficient for files and pipes. The allocation-returning API
delegates to the same writer, and a regression test pins byte identity. This is
an output-representation change only; reasoning and the fixpoint are unchanged.
The complete release suite passes with 1,949 library tests, eight ignored
library tests, and every integration suite passing.

On ORE 9674, three source-bound alternating IBEX pairs reduced mean wall from
46.490 to 44.733 seconds (3.78%) and mean peak RSS from 5,479,932 to 4,016,495
KiB, a 1.396 GiB (26.7%) reduction. All six output streams were byte-identical.
Evidence is in
[`results/benchmarks/2026-08-04-streamed-output/`](results/benchmarks/2026-08-04-streamed-output/README.md).

A second file-backed alternating benchmark of the buffered implementation
reduced mean wall from 44.213 to 43.593 seconds (1.40%) and again removed 1.396
GiB of peak RSS with byte-identical output. Source-bound build `50029950`,
sanity job `50029951`, and exclusive arrays `50029952` and `50029953` then
completed the production gate. The strict audit passed all 592 terminals,
checkpoints, profiles, logs, binary identities, route traces, and
collision-sensitive fingerprints. Coverage remained 591/592 with zero semantic
differences from `6600efe`. Across 591 paired successes, mean wall improved
from 5.9744 to 5.8301 seconds, median wall from 0.2703 to 0.2526 seconds, mean
peak RSS from 845.61 to 830.96 MiB, and median peak from 45.00 to 43.07 MiB.

### Order dense final taxonomies by grouped full-IRI rows (2026-08-04)

The automatic classifier now sorts mapped superclass IRIs within each mapped
full-subject-IRI row and flattens rows in subject order, instead of globally
sorting every materialised pair. This is exactly the same lexicographic output
order, including aliases and duplicate pairs, and does not alter reasoning or
the saturation fixpoint. The complete release suite passes with 1,948 library
tests, eight ignored library tests, and every integration suite passing.

On ORE 9674's 14,809,043-pair taxonomy, three source-bound alternating IBEX
pairs reduced mean wall from 51.697 to 46.600 seconds (9.86%). Mean peak RSS
increased by 26,188 KiB (0.48%), and all six output streams were byte-identical.
Evidence is in
[`results/benchmarks/2026-08-04-grouped-output-sort/`](results/benchmarks/2026-08-04-grouped-output-sort/README.md).

Source-bound build `50024711`, sanity job `50024712`, and exclusive IBEX array
`50024713` completed the production gate. All 592 ontology rows, profiles,
checkpoints, logs, binary identities, and collision-sensitive fingerprints
passed the terminal audit. Coverage remained 591/592, and comparison with
`df5bb5b` found zero semantic or route differences. Across the 591 paired
successes, mean wall improved from 6.1991 to 5.9744 seconds (3.63%), median wall
from 0.2766 to 0.2703 seconds, and mean peak moved from 844.44 to 845.61 MiB.
The alternating ORE 9674 pairs remain the source-isolated performance evidence.

### Use fast deterministic hashing for exact-checked content interning (2026-08-04)

Context-core and Pred-clause interning now use KM's deterministic FxHash-style
hasher instead of constructing SipHash for every content probe. Hashes only
select candidate buckets; exact structural comparison still resolves every
lookup and collision, so the calculus and fixpoint are unchanged. The complete
release suite passes with 1,955 library tests, eight ignored library tests, and
every integration suite passing. On the completing 4669 base workload, three
interleaved pairs improved mean wall from 22.463 to 21.463 seconds (4.45%) with
byte-identical output and effectively unchanged peak RSS. A matched 60-second
ORE 1194 check preserved its zero-output timeout and memory profile. Evidence
is in
[`results/benchmarks/2026-08-04-content-fxhash/`](results/benchmarks/2026-08-04-content-fxhash/README.md).

Source-bound exclusive IBEX array `50014326` completed all 592 production
tasks: 591 succeeded and ORE 1194 remained the sole error. The strict terminal
audit found zero semantic differences from `a4eb829`, complete checkpoint and
route evidence, and valid collision-safe fingerprints. Across paired successes,
median wall improved from 0.2794 to 0.2766 seconds and mean peak memory moved
from 844.50 to 844.44 MiB. Mean wall was 1.1% slower overall, while the affected
`nominals` and `cb_plain16` routes improved by 2.82% and 2.54%; the 5%-trimmed
corpus mean delta was effectively neutral at +0.0021 seconds.

### Use fast deterministic hashing in the CB saturation state (2026-08-04)

The CB engine now uses the same FxHash-style multiply-rotate hasher as the EL
completion engine for its trusted, internally generated integer, predicate,
term, and tuple keys. This changes only hash-table representation and traversal
order. Exact membership, subsumption, rule, and redundancy checks are unchanged.
The complete release suite passes with 1,947 library tests, eight ignored tests,
and every integration suite passing.

On the completing 4669 base workload, output remained byte-identical while wall
time fell from 30.99 to 22.27 seconds and peak RSS from 1,871,776 to 1,842,588
KiB. At the identical 6,000,000-message ORE 1194 checkpoint, cumulative Pred
arrival fell from 35.68 to 27.69 seconds and clause insertion from 24.53 to
18.72 seconds. Source-bound IBEX array `49995966` verified 591/592 successful
automatic classifications with zero semantic differences from `1ef8ee1`.
Across the 591 paired successes, mean wall fell from 6.3539 to 6.1310 seconds,
median wall moved from 0.2738 to 0.2794 seconds, mean peak RSS moved from 844.18
to 844.50 MiB, and median peak RSS fell from 45.23 to 44.19 MiB. Evidence is in
[`results/benchmarks/2026-08-04-cb-fxhash/`](results/benchmarks/2026-08-04-cb-fxhash/README.md).

### Batch QO propagation and index exact edge membership (2026-08-02)

The QO/KPSet specialist can now union repeated ordinary NF4 conclusions per
target and drain wave, and use a hash index for exact edge membership while
retaining the original adjacency vectors and KPSet inverse checks. Both options
are enabled in the automatic QO arm. All 90 hypertableau, 24 routing, and 110
orchestration tests pass. A same-binary IBEX gate preserved exact signatures on
7581 and 15098; 7581 improved from 21.1071 to 20.2926 seconds. The optimized
1194 precompute now reaches its deterministic fixpoint in 185.627 seconds and
then correctly defers on the unresolved cardinality/disjunction residue with
zero output. Existing filler `CARDMERGE` performs zero merges on the non-filler
Eq bindings, while the separate-filler combination still times out. Source-bound
full sweep `49886711` verifies 591 successful rows and zero semantic differences
from `02a563f`; coverage remains 591/592. Evidence is in
[`results/benchmarks/2026-08-02-1194-inverse-bridge-orientation/`](results/benchmarks/2026-08-02-1194-inverse-bridge-orientation/README.md#8-batched-propagation-and-exact-edge-membership).

### Profile ORE 1194 backward-subsumption mutation scans (2026-08-02)

At the final 600,000-iteration checkpoint, rarest-posting selection and exact
subsumption together consumed only 0.60 seconds. Discovering removed worked
clauses by rescanning `worked_off` consumed 28.07 seconds, and retaining the
surviving `worked_off`/`todo` entries consumed another 30.08 seconds. These
repeated whole-list scans account for 58.16 seconds, 77% of the measured
backward-subsumption phase, and select stable slots plus generation-tagged
pending entries as the next exact representation change. Evidence is in
[`results/benchmarks/2026-08-02-1194-backsub-mutation-profile/`](results/benchmarks/2026-08-02-1194-backsub-mutation-profile/README.md).

### Reject allocation-free backward-subsumption buffers (2026-08-02)

Candidate `3339f41` directly scans the rarest active-head posting and stores
exact removals in an inline `SmallVec`, eliminating the candidate `Vec` and
removal `HashSet` allocations on every backward-subsumption call. It passed the
complete release suite and preserved exact completion of 8480 and 15846, but
1194 remained unchanged: 31.8489 seconds on the automatic attempt and 234.5986
seconds on the exact 2-thread/225-second route. It is not integrated, and the
failed gate does not justify a full sweep. Evidence is in
[`results/benchmarks/2026-08-02-1194-backsub-smallvec/`](results/benchmarks/2026-08-02-1194-backsub-smallvec/README.md).

### Profile backward-subsumption call shapes on ORE 1194 (2026-08-02)

At the final 600,000-iteration checkpoint, all 3,650,589
backward-subsumption calls had empty bodies and non-empty heads. They visited
21,716,431 candidates, performed 976,023 exact checks, removed 776,522 clauses,
and consumed 75.27 seconds. A body posting cannot help this workload; the
rarest head posting averages only 5.95 candidates and the removal set averages
0.21 clauses, identifying per-call temporary allocation as the next exact
optimization target. The instrumentation-only run failed closed and leaves
coverage at 591/592. Evidence is in
[`results/benchmarks/2026-08-02-1194-backsub-shapes/`](results/benchmarks/2026-08-02-1194-backsub-shapes/README.md).

### Reject active body postings after exact split gates (2026-08-02)

Separate forward-only and backward-only trie gates identify generic superset
traversal as the earlier candidate's catastrophic path; subset traversal
preserves completion but adds no 1194 benefit. A follow-up exact rarest-posting
candidate indexes active body atoms so empty-head strengthening clauses need
not scan every active clause. It passes the complete release suite and keeps
8480 and 15846 exact, but 1194 remains unchanged at both automatic and extended
caps while both sentinels slow slightly. It is not integrated. Evidence is in
[`results/benchmarks/2026-08-02-1194-active-body-posting/`](results/benchmarks/2026-08-02-1194-active-body-posting/README.md)
and the split-gate section of the active-trie report.

### Reject unconditional active-clause redundancy tries (2026-08-02)

Candidate `8121fec` passed the full release suite and exact randomized
subsumption differentials, but failed the production gates. ORE 1194 still
failed closed at both the automatic and 2-thread/225-second caps. Its apparent
RSS reduction represented less progress: the instrumented trie build never
reached the first 200,000-iteration context checkpoint. A 19-ontology sentinel
array then regressed 15846 from a 197.85-second exact completion to timeout and
8480 from a 19.90-second exact completion to a 190.79-second error. All 17
completed sentinel signatures remained exact. The candidate is not integrated;
forward-subset and backward-superset traversals are being gated separately.
Evidence is in
[`results/benchmarks/2026-08-02-1194-active-redundancy-trie/`](results/benchmarks/2026-08-02-1194-active-redundancy-trie/README.md).

### Profile exact active-clause redundancy on ORE 1194 (2026-08-02)

An instrumentation-only source-bound IBEX run splits `add_clause` into exact
lookup, forward-subsumption, backward-subsumption, and index phases. At 600,000
iterations in the dominant context, backward subsumption consumed 75.41
seconds and forward subsumption 47.84 seconds, versus 25.24 seconds for Hyper
generation and 3.90 seconds for arena lookup. The checkpointed automatic run
failed closed after 234.3947 seconds at 12,902.94 MiB. This evidence selects
cross-call exact subset/superset indexing as the next optimization target; it
does not change the standing 591/592 result. Full identities and measurements
are in
[`results/benchmarks/2026-08-02-1194-add-clause-profile/`](results/benchmarks/2026-08-02-1194-add-clause-profile/README.md).

### Share the seeded closure as a base layer under a per-context delta (2026-08-02)

Context clause *content* has been shared since `cc_arena` became content
interned, but the per-context bookkeeping *about* that content was still one
private copy per context. On ORE 1194 the CB engine holds about 189,541 distinct
interned clauses across roughly 6.3 million context slots — each distinct clause
is filed into about 33 contexts — and almost all of that duplication is the one
thing every context is seeded with: the context-independent closure. Every
successor context (and every query root, under the root ordering) received that
closure through `seed_worked_off`, which pushed the same ids into its own
`worked_off` list, `clause_keys` set, six head/role/term postings, active
redundancy index, Join indexes and Pred/Succ pools. An earlier attempt to attack
this by caching the per-clause *index key derivation* was exact but bought
nothing (no speedup, +8.5 MiB) and was reverted: the cost is the storage and the
scanning, not the derivation.

The clause store is now split into two layers of one new type, `ClauseLayer`
(the worked-off list, the key set, every posting index and both propagation
pools). A context reads a shared, reference-counted **base** layer followed by
its own **delta** layer; a context-local back-subsumption of a base clause is
recorded in a `base_removed` mask instead of editing the shared base. The base
for each ordering domain is built once (`Engine::shared_base`) and attached to
every closure-seeded context, so the closure's postings exist once instead of
once per context. `KM_NO_BASE_LAYER` restores the flat representation for A/B
measurement.

Exactness. Every read goes through a `PostingView`, which denotes
`base \ removed` followed by `delta`. That is the same *sequence* the flat
representation held, not merely the same set:

* The base is installed at context creation, before any delta clause exists, and
  every posting is appended to in insertion order — so in the flat store all
  base ids already preceded all delta ids in every posting.
* Removing an id from a flat posting leaves the survivors in their original
  relative order, which is exactly what filtering the base segment reproduces.
* Masking an id out of *all* base postings at once is faithful because
  `unindex_clause`/`unindex_active_clause` remove it from exactly the postings
  `index_clause`/`index_active_clause` inserted it into, and from no others.
* The mask is never cleared: a clause derived again after removal re-enters via
  the delta, i.e. at the end of every posting — precisely where the flat store
  re-appended it.
* The base layer is built by replaying the *same* `ClauseLayer::seed` routine
  over the *same* closure ids in closure order that `seed_worked_off` used, so
  it is bit-for-bit the state the per-context loop produced; a fresh context's
  delta and mask are empty, so attaching the base is observationally identical
  to running that loop.
* Membership (`has_clause`), sizes, the Pred/Succ pools and every pool index
  that crosses a context boundary in a `Msg::Pred` are all computed over
  base-then-delta, so semi-naive high-water marks and `pushed_pred` indices keep
  denoting the same clauses. Pool entries stay unmasked, as before, because a
  back-subsumed clause is still context-entailed; consumers re-check
  `has_clause` exactly where they used to re-check `clause_keys`.
* `back_subsume`'s rarest-posting selection returns early on an empty view where
  it used to return early on an absent key. A flat posting is never empty
  (emptied keys are pruned), and a fully masked base view is exactly the state
  that pruning produced, so the removal set is unchanged.
* The shared closure is still computed before the successor context is created,
  keeping the throwaway closure context's id — and therefore every context id —
  identical to the flat engine's.

Two deliberate, output-neutral relaxations are documented in the code: the Join
fast-path guard `join_indexes_empty` ignores the mask (it can only *disable* a
skip, after which the Join loops find no candidate), and the Join key
enumeration walks base keys then delta keys rather than one map — the flat code
iterated a `std::collections::HashMap` whose order is already unspecified, so
only the key set was ever observable, and that is preserved exactly.

`KM_SEED_FROM_SUBSET` inherits the source context's base *and* its mask and then
replays only the source's delta, which reproduces the source's live worked-off
sequence verbatim.

Tests. `base_layer_matches_flat_representation` drives a layered and a fully
materialised context through the same script of forward-subsumption probes,
context-local removals, worked-off insertions, pending insertions and pending
deactivations, comparing the worked-off sequence, key set and size, every
posting of every index as a sequence, both pools, `todo`, and the
`fwd_subsumed`/`back_subsume` outcomes after every step; a deterministic tail
forces each remaining path (including a base-layer removal and the re-derivation
of a masked base clause) so the comparison cannot pass vacuously.
`a_masked_base_clause_reenters_at_the_end_like_the_flat_representation` pins the
re-entry position, `inheriting_a_base_and_mask_reproduces_the_flat_seed_sequence`
pins the `KM_SEED_FROM_SUBSET` path, and
`shared_base_classification_matches_flat` classifies the same ontology with the
base layer on and off and requires identical subsumptions, consistency verdict,
context count and retained clause count.

This is a storage/scanning representation change with no calculus-rule change,
so no Lean re-certification applies. Not yet built or benchmarked.

### Narrow qualified-cardinality Hyper joins exactly (2026-08-02)

The generic Hyper join built each ontology-body posting independently. For a
qualified at-most clause, filler postings and role-edge postings therefore
formed million-way Cartesian products even though only terms present in both
could reach a unifiable leaf. Hyper now applies an exact semijoin reduction on
shared free terms and uses an exact-predicate index once the current
substitution determines a body atom. Removed candidates cannot occur in any
unifiable tuple; retained lists stay in their original order and every emitted
branch still passes through the existing unifier. This changes enumeration
cost, not the calculus, so no Lean re-certification applies.

Differential tests compare complete ordered resolvent traces against a frozen
generic join over the ORE 1194 cardinality shape and randomized ordinary and
grounded substitutions. Separate guards cover empty joins, witness selection,
and full-saturation output. The combined release suite passes 1,950 library
tests and every integration suite. On ORE 1194, representative posting products
fell from 4.32 million to 145,200 and from 2.78 million to 80,000. The exact
single-threaded no-query gate still timed out at 245.17 seconds, so this does not
change the standing 591/592 coverage result. Evidence is in
[`results/benchmarks/2026-08-02-1194-hyper-narrowing/`](results/benchmarks/2026-08-02-1194-hyper-narrowing/README.md).

### Guide certificate repair with qualified-cardinality shapes (2026-08-02)

The certified-EL repair search now reads two shapes off the compiled residual
and uses them to order its choices. The certificate model keeps one canonical
node per skolem function, shared across every source element, so a `≥n`
distinctness clause `G(x) ∧ f_i(x) ≈ f_j(x) → ⊥` pins two fixed nodes apart for
the whole model. Identifying them to satisfy an at-most bound at one node makes
that clause false at every node carrying the guard. A qualified at-most bound
`G(x) ∧ ⋀_{i≤n}(C(y_i) ∧ R(x,y_i)) → ⋁_{i<j} y_i ≈ y_j` is the other half: both
recognisers match on variable wiring alone and never on concept or role
spelling.

An exhaustive disjoint partition between a `≤n R.C` definer and a `≥m R.C`
definer with `m > n` is where this bites. Every element takes a side, and the
at-most side at a node already carrying `m` pairwise pinned successors is
locally unsatisfiable. The search now does two things with that. When a
violated at-most head offers several identifications, it picks one the model
may actually make, preferring one that does not clash with a disjointness
axiom, instead of taking the first pair the clause enumerates. When a covering
disjunction offers a side that a qualified at-most bound makes locally
unsatisfiable at that node, that side leaves the preferred choice tier. Neither
is a ban: if nothing else survives, the choice is still taken and the model is
still validated in full. A violated at-most bound whose every identification is
pinned apart is charged to the choice that made the node over-full, at the point
of detection, rather than surfacing as a `⊥` several closure rounds later where
the blame no longer reaches it.

Nothing here discharges a residual clause. `cert_round`'s checking, the EL
completion rules and the acceptance criterion are untouched, so a pass model is
still accepted only when a full cycle finds every residual clause satisfied
under the quotient, every base-satisfiable named witness survives, and the
per-subject intersection criterion holds. The choice tier that consults the
guidance sits above the three tiers that were already there and coincides with
the first of them whenever the residual holds no cardinality partition, so an
ontology without one searches exactly as before. A pair wrongly called pinned
costs the search a merge it could have made, and the model it builds instead is
still validated in full; a pinned pair the recogniser misses leaves the search
as it was. No calculus rule changed and no Lean re-certification is needed: the
Lean formalisation covers the CB disjunctive context calculus, which is not
involved here.

The certificate index reuse from `e05b35c` is preserved, including its
enumeration-order invariant: the guidance is consulted after the violations are
enumerated, never during the join.

Nine focused tests cover this. Three exercise the whole certificate: a
cardinality partition over more subjects than the restart budget that certifies
only when the locally unsatisfiable side is avoided, an over-refusal guard
requiring identifications that are legal to still be made, and a fail-closed
case where both sides are impossible and the certificate has to decline rather
than answer. Six pin the recognisers and the guidance directly, against
near-miss shapes for both recognisers, an unguarded bound, a bound whose second
guard does not hold, successors that fail the filler or the role, and the
union-find quotient folding two pinned successors together. Neutralising the
guidance turns the partition test from a pass into an outright decline, so it
measures the mechanism rather than the ontology. The release suite passes 1,958
tests with zero failures and eight intentional ignores.

This is the cardinality half of the 2026-08-01 experiment recorded in
[`results/benchmarks/2026-08-01-1194-cardinality-partition-repair/`](results/benchmarks/2026-08-01-1194-cardinality-partition-repair/README.md),
where it took the 1194 repair from seven conflict-driven restarts, each
re-deriving the same nine rounds, to zero conflicts and zero restarts in one
monotone pass. It does not close 1194, whose remaining cost is 96.2 seconds of
base saturation plus one EL re-closure after mirroring an inverse role bridge.
The rotated residual scan measured alongside it is not part of this change. The
automatic route for 1194 is `nominals`, which sets `KM_NO_ELC=1`, so no
certificate worker runs there and the production row is unchanged.
### Exact inverse-bridge preprocessing, and why orienting a pair is unsound (2026-08-02)

`InverseObjectProperties(R S)` clausifies to the bridge pair `R(x,y) → S(y,x)`
and `S(x,y) → R(y,x)`. Neither is an EL normal form, so both reach the residual
and the certificate has to satisfy them over the canonical model, which means
mirroring a role graph that on ore_ont_1194 holds 44.2M edges. The standing plan
was to remove them by substitution: the two bridges pin `S = R⁻`, so rewrite
every `S(a,b)` as `R(b,a)`, drop the bridges as tautologies, and teach the
completion the reverse-oriented NF3/NF4 the rewrite produces.

**The reverse-oriented half of that plan is unsound, and the countermodel is now
a test.** Take `C ⊑ ∃R.D`, `C ⊑ A`, `S = R⁻`, `∃S.A ⊑ E`. The substitution turns
the last axiom into `R(y,x) ∧ A(y) → E(x)`, which fires along the edge
`C —R→ D` and derives `D ⊑ E`. That subsumption fails in the one-element
interpretation `Δ = {d}`, `D = {d}`, everything else empty. The cause is
structural rather than a slip in any particular rewrite: a node here denotes
*the* generic instance of a concept name, so every `X ⊑ ∃R.D` shares the single
successor node `D`, and a reverse-oriented rule concludes at that shared
successor from one of its predecessors. It asserts of all `D` instances what
holds only of the `D` instances that have an `A` predecessor. Soundness needs
the successor to carry `∃R⁻.A` as part of its identity, which is a context
(concept-set) calculus, so it is the CB engine and not this completion.
`reverse_oriented_inverse_nf4_would_be_unsound` pins it.

What is left is exact and is now applied before `to_nf`, on the certificate
routes only (cert-off classify declines on its first residual anyway, and
leaving that path alone keeps `is_pure_el_shape`, the router's screen, in step
with what cert-off `classify` accepts):

- **Vacuous-role elimination.** A role occurring in no clause head can be given
  the empty extension, which satisfies every clause mentioning it only in a
  body. All such clauses are deleted, to a fixpoint, since deleting one can
  leave a further role head-free. `O` and the pruned `O'` have the same
  concept-name entailments and are equiconsistent. No rule can add such an edge
  either, so the canonical model already satisfies each deleted clause.
- **Mutual-inverse substitution**, admitted only when it leaves no completion
  rule reversed: no clause mentioning the eliminated role, apart from the two
  bridges, may be orientation-sensitive (a role atom in a head, or a single-role
  body under a single concept head). Residual clauses are exempt because a
  swapped role atom there is evaluated against the finished model, not fired.
  An ambiguous inverse graph, a one-way inclusion `R ⊑ S⁻`, symmetry and
  reflexivity are all refused.

On ore_ont_1194 the prep removes 52 clauses across 25 head-free roles. Fifteen
of them were residual, so the certificate now checks 202 clauses against the
model instead of 217, and it correctly refuses all six mutual pairs
(`BFO_0000050`/`BFO_0000051`,
`BSPO_0000098`/`BSPO_0000102`, `BSPO_0000124`/`BSPO_0000125`,
`RO_0002202`/`RO_0002203`, `distally_connected_to`/`proximally_connected_to`,
`surrounded_by__uberon`/`surrounds`): every one of those roles carries both NF3
and NF4 axioms in both directions, so no orientation is forward-only. The two
one-way bridges (`has_distal_part`, `has_proximal_part`) go, because those roles
occur in no head.

1194 stays open. Under 240 s / 24 GiB the certified-EL route still times out
with no output, and the repair search is spent on covering disjunctions and the
conflict restarts they drive, never on a bridge. A same-binary A/B over
`KM_ELC_NO_BRIDGE_PREP=1`, both runs at 240 s:

| | residual clauses | peak RSS | conflict restarts reached |
| --- | --- | --- | --- |
| prep off | 217 | 6.73 GiB | 5 |
| prep on | 202 | 6.27 GiB | 15 |

Each residual clause costs a join over a 499,904-node, 44.2M-edge model per
repair round, so dropping 15 of them lets the same wall budget carry the search
three times as far. It runs out of budget in the same place.

Evidence: `results/benchmarks/2026-08-02-1194-inverse-bridge-orientation/`.
### Screen CB subsumption with a dense signature, and stage local Pred (2026-08-02)

Two hot-path changes in the CB engine, both scheduling/redundancy-filtering
only, plus the diagnostics that located them. Full measurements in
[`results/benchmarks/2026-08-02-1194-cb-subsumption-screen/`](results/benchmarks/2026-08-02-1194-cb-subsumption-screen/README.md).

**Where the time was.** Profiling ore_ont_1194 with the new `add_clause` phase
split showed forward subsumption taking 65.4 s of the 70.3 s spent inserting
clauses, and 79 % of the whole inter-context message fixpoint. The scan was
memory-bound rather than arithmetic-bound: each posting-list candidate was
dereferenced into the clause arena, chasing a `ContextClause`'s two heap
vectors, only to fail a length comparison.

**`ClauseSig` screen.** Both subsumption directions ask two set inclusions.
A flat array parallel to the clause arena now holds, per clause, the two
multiset sizes and a 64-bit Bloom signature per component. `a ⊆ b` implies
`|a| ≤ |b|` and `sig(a) & !sig(b) == 0`, so a candidate failing either test
provably cannot subsume and is skipped without touching the clause; survivors
still run the exact `strengthens` check. Forward subsumption 5.47x faster,
`add_clause` 4.35x, Pred arrival 3.42x, with the derived state bit-identical at
the same message count.

**Left-deep antichain join in local Pred.** `pred_from_neighbor` already
computed Sequoia's Pred antichain as a left-deep join; `pred_local_inner` still
enumerated the whole premise product and pushed every element through the
redundancy trie. On qualified cardinality restrictions, where a `≤n R.C`
premise set has several thousand-candidate dimensions, stack sampling caught a
single `pred_local_inner` call spending over 100 s inside
`RedundancyTrie::remove_supersets_from`. Local Pred now stages the same
antichain per premise, on the same argument: if partial `P` strengthens `Q`
then `P ∪ R` strengthens `Q ∪ R` for every choice `R` from the remaining
premises. Products of at most 64 selections keep the direct enumeration, and
`KM_SPLIT`'s Direction-B mode keeps it because its disjunctive-premise count is
a property of a whole selection. At equal 900 s budget and the identical
fixpoint point, local Pred 161.7 s → 135.5 s.

Neither change alters what is derived, so no Lean re-certification applies. New
guards in `engine.rs`: a no-false-negative property test and a selectivity test
for the screen, oracle-equality tests against unscreened forward and backward
subsumption, an arena/mirror drift test, and oracle-equality of the staged join
against a retained full-product reference over 40 randomised premise
populations. Full release suite green (1,914 lib tests).

**Diagnostics added** (all gated, inert by default): `KM_MSGPROF` reports the
heaviest Pred senders with their pool and predecessor counts plus arrival
statistics and arena/context-slot totals; `KM_PROF_TIME` gains the `add_clause`
phase split, the Pred sender/receiver split, a `saturate` total, and equality
rule time.

**Standing result for ore_ont_1194:** still out of reach at 240 s / 20 GiB, but
for a measured reason. With zero query roots the run still needs more than
900 s and 17.7 M Pred messages, so no query-side strategy can close it. Six
top-level covering disjunctions — the excluded-middle pairs of six qualified
max-cardinality restrictions — make every context a predecessor of the same six
successor hubs, which alone send 56.5 % of the Pred traffic. Clause content is
33x replicated across contexts (189,541 distinct clauses in 6.3 M context
slots), so the next lever is structural sharing of that content, not another
query schedule.

### Carry the repair certificate's enumeration index across rounds (2026-08-02)

Profiling the `KM_ELC_CERT=2` repair on ore_ont_1194 moved the bottleneck. A
repair round costs 1.5 seconds, of which 1.44 seconds is rebuilding the index
the residual join enumerates over: one pass across every label of every live
node for `members`, one across every edge of every live node for
`edges_by_role` — 78.4M label entries and 43.9M edges, for a round that changes
about 0.1M facts. Re-closing the repaired structure, the presumed cost, is 20
milliseconds a round outside the two rounds that cascade. Each conflict-driven
restart repeats sixteen such rounds before hitting the same ⊥ clause.

The index is now built once per repair pass and refreshed from the round's
delta. That is exact rather than approximate because both halves are defined by
an outer loop over the live-node list: a `members` bucket is the subsequence of
that list whose label holds the concept, so its order is the node order and a
new member merges in at its position; a `edges_by_role` bucket also runs over
nodes outermost but follows each node's own edge-set iteration inside one node,
which an insert may permute, so it is reused only while an edge epoch shows no
edge was added, removed, or re-cloned anywhere, and is rebuilt in full
otherwise. A change to the live domain rebuilds both, since a node that dies
has to leave every bucket. `State` carries the two signals: a label-addition
journal, switched on only for a repair pass and capped so it cannot become a
second copy of the label relation, and the edge epoch. The witness-mirror
re-sync assigns whole sets, so it reports its own effect, and falls back to a
full rebuild in the case its addition journal could not describe.

Every index handed to the join is therefore the one a full rebuild would
produce, contents and order included, so the violation enumeration order, the
repair choices, the accepted models, the budgets, the caps, and the route
eligibility are untouched. No calculus rule changed and no Lean
re-certification is needed. `KM_ELC_CERT_AUDIT=1` compares every reused index
against a full rebuild; through six completed restarts of 1194, no index
differed. Six focused regressions cover the delta merge, the edge-epoch
rebuild, a dying node, the mirror re-sync, invalidation, and a multi-round
repair verdict.

The exact 1194 gate is still a timeout, and this does not close it. In the same
245-second budget the repair now completes six conflict-driven restarts where
it completed three, and the banned-choice trace is identical restart for
restart. Wall time is 245.41 against 245.39 seconds; peak RSS is 6,692,196
against 6,725,988 KiB, 0.5% higher for the journal and the carried index. The
complete release suite passes 1,949
tests with zero failures and eight intentional ignores.

Cluster-native build job `49826807`, end-to-end gate array `49826957`, and
full resumable array `49826971` validate commit `e05b35c` over all 592
ontologies. The integrity audit found 590 newly completed tasks and two gate
rows correctly resumed, with no missing terminal markers or temporary files.
The sweep has 591 `ok` rows and only the expected 1194 error. All semantic
fields and selected-route traces are identical to the preceding complete
sweep. Mean and median wall time over successful rows are 6.6854 and 0.2758
seconds; mean and median peak RSS are 838.01 and 45.22 MiB. The tested IBEX
binary has SHA-256
`ffbd9afd129533e7fa67c1c86f726496d4e269dfc38418375c16aa033e32dd9b`.
The complete evidence is in
[`results/benchmarks/2026-08-02-e05b35c-auto/`](results/benchmarks/2026-08-02-e05b35c-auto/).

What remains is not a constant factor. Every restart bans one disjunct at one
node, and 1194 keeps conflicting on the same residual clause 149, first at
`FMA_35225` and later at other nodes. An extended diagnostic reached 30
restarts against a restart cap of 64 without the pass converging before it was
stopped. Closing 1194 through this route needs the conflict analysis to
generalise a banned choice, not faster restarts.

### Index EL backward links by exact role (2026-08-01)

EL completion now stores predecessor links under the exact `(target, role)`
key, with a first-arrival role list for rules that consume every predecessor.
Sub-NF4 therefore visits only parents on roles named by the applicable NF4
axioms. Bottom propagation, symmetric role-chain joins, repair merges,
self-edges, and incremental reuse and restart retain all of their former
inputs. This changes scheduling order but not the set of rule joins or the
monotone fixpoint, so it needs no Lean re-certification. Eight focused
regressions cover those consumers and input-order invariance. The complete
release suite passes 1,943 tests with zero failures and eight intentional
ignores.

The exact ORE 1194 gate retained essentially identical saturation counts and
still timed out after 245.29 seconds with zero output. Peak RSS fell from
7,078,600 KiB to 6,698,628 KiB, a 5.4% reduction. This is another memory
improvement, not a 1194 closure. The tested `elc` binary has SHA-256
`d7468bf1a39bbdae9415fd480be0de01cb98e42df8da64eab3bd3413d0ba7c5f`.

Cluster-native build job `49811241`, gate `49811822_401`, and full array
`49811856` validate the integrated source over all 592 ontologies. The audit
finds 591 `ok` rows and only the expected 1194 error. All statuses, verdicts,
signature and full-IRI digests, consistency values, subsumption counts, and
unsatisfiable-class counts are identical to the preceding sweep. Mean and
median wall time over successful rows are 6.6750 and 0.2779 seconds; mean and
median peak RSS are 842.06 and 44.79 MiB.

### Iterate Edge-NF4 propagation in place (2026-08-01)

EL completion no longer copies `prop[(target, role)]` into a scratch vector on
every Edge-NF4 firing. It holds the immutable propagation-slice borrow while
inserting conclusions through disjoint borrows of `sub_super` and the
worklist. Propagation buckets can grow only when a queued `Sub` item is
processed after the loop, so this preserves the exact conclusion and worklist
order, including self-edges. It changes neither the calculus nor its fixpoint
and needs no Lean re-certification. Five focused ordering and self-edge
regressions were added. The complete release suite passes 1,935 tests with zero
failures and eight intentional ignores.

The exact ORE 1194 gate retained essentially identical rule counts and still
timed out after 245.29 seconds with zero output. Peak RSS fell from 11,101,160
KiB to 7,078,600 KiB, a 36.2% reduction. This is a memory improvement, not a
1194 closure.

Cluster-native build job `49796295`, gate `49796423_0`, and full array
`49796520` validate the integrated source. The audit finds 591 `ok` rows and
only the expected 1194 error, with no semantic changes from the preceding
sweep. The same array now handles 4669 through streaming full-IRI
fingerprinting, so all 592 rows complete without a manual postprocessing
recovery job.

### Index exact-role NF4 backward joins (2026-08-01)

EL completion now sorts each `NF4` filler bucket by role and binary-searches
the exact-role range for every backward link. The rule fires the same axioms
and derives the same conclusions as the previous full-bucket scan; it only
skips entries that the former `role == axiom_role` guard rejected. A regression
with two roles and multiple conclusions on one filler pins that behavior. The
complete release suite passes 1,930 tests with zero failures and eight
intentional ignores.

On the exact ORE 1194 candidate gate, Sub-NF4 probes fell from about 3.32
billion to 774,848,772. The ontology still timed out after 245.40 seconds at
11,101,160 KiB with no output, while Edge-NF4 remained at 2,086,666,580 visits.
This is a fixpoint-preserving performance improvement, not a 1194 closure.

## [0.2.1] – 2026-08-01

### Automatic production coverage: 591 of 592 (2026-08-01)

Commit `994c7b3` adds a fail-closed private negative-existential mirror route
and generic EL completion for object-property domains. IBEX array `49778149`
and the exact 4669 oracle gate `49779419` produce 591 `ok` rows and one
`error` row under the 240-second, 20-GiB reasoner contract. All 592 records
carry binary SHA-256 `44c5c9094ad490702c213ae47e8a97eb113a6c66b145f98281a32606b7d73720`.

Ontology 4669 completes automatically in 68.95 seconds at 4,823,596 KiB. Its
846,306 subsumptions, zero unsatisfiable classes, and full-IRI digest
`d02decbafe66d8a9f1afaf7385785b6937fe46c1f288a33113c83c2bbe805b96`
match the independently derived mirror oracle. The ordinary Python benchmark
postprocessor exceeded its task cgroup while handling this 104-MiB taxonomy,
so the retained row records the direct reasoner measurement and the separate
oracle adjudication explicitly. Ontology 1194 remains the sole unresolved
input.

## [0.2.0] — 2026-08-01

This release raises the single-command `km classify` result to 590 operational
completions on the 592-ontology ORE 2015 corpus under the standard 240-second,
20-GiB contract. Of these, 587 exactly match retained Konclude full-IRI
signatures. Ontologies 2669 and 15516 complete with independently investigated
consistency results that differ from the retained Konclude results, and 10860
completes without usable Konclude gold through a fail-closed rule/ABox route
supported by an independently checked inconsistency core. The remaining inputs
1194 and 4669 still fail closed without a production taxonomy.

The release includes the pure-Rust multi-call CLI and automatic router,
standard OWL syntax ingestion, exact nominal, rule, cardinality, EL++, CB, and
gated Konclude-derived procedures, incremental reasoning, source-axiom
explanations, the Protégé integration, the complete route matrix, and retained
source-bound benchmark evidence. The separate Lean development remains a
specification and proof artifact for selected abstract calculus results. It
does not verify the complete Rust executable or production portfolio.

The certified production sweep is IBEX array `49721626`, with independent
audit `49734184`. It verified all 592 terminal records, checkpoints, route
traces, and binary identity. The serial Rust release suite for the certified
state passes 1,836 library tests, with zero failures and eight intentional
ignores, plus all integration and documentation test targets.

### CB engine scaling and ORE 2015 coverage push

### Recheck incremental residual repairs before choosing (2026-08-01)

The certified-EL model repair now processes forced single-head residuals before
covering choices and skips any violation whose head became true earlier in the
same repair round. The previous round-start violation batch could add a forced
cardinality consequence and then also add the opposite side of a stale
covering disjunction, creating an avoidable clash. The final closed-model and
all-residual checks remain unchanged, so this alters model-search order only.

A regression exercises a forced inverse-position residual together with an
exhaustive disjoint cover. The complete release suite passes 1,835 tests with
zero failures and eight intentional ignores, plus all integration targets. On
ORE 1194 the corrected repair moved beyond the previously immediate
`Q_118720`/`Q_118721` conflict family and explored later cardinality partitions,
but still timed out after 240.22 seconds at 5,443,724 KiB. This is progress in
the candidate certificate route, not a closure.

Cluster-native focus job `49725035` reproduced the 1194 timeout at 240.0628
seconds and 5,354.42 MiB while preserving exact forced-route signatures on
1034 and 2237. Follow-up conflict-attribution and canonical-witness-death
experiments did not improve completion and were removed.

### Revalidate the current ORE 1194 blocker (2026-07-31)

A source-current default `km classify` run establishes that ORE 1194 no longer
fails at the packed composite-term boundary. The automatic route selected
`nominals`, completed frontend processing in 8.64 seconds, and ran the exact
CB worker to its 190-second central cap. It emitted no taxonomy and returned
after 198.98 seconds total at 3.58 GiB peak RSS. The remaining operational
blocker is therefore exact-search wall time, not the former `f(o)` layout or
the 20-GiB memory limit. The reasoner still fails closed.

### Preserve distinct same-filler Skolem witnesses in the EL certificate (2026-07-31)

The certified EL canonical model no longer identifies two different Skolem
functions merely because their existential restrictions use the same filler
concept. Each function receives an internal EL-closed witness node, and its
NF3 edge targets that witness. The witness inherits the filler's completed
label and existential structure through an internal subclass axiom. This
preserves the required identity distinction for normalized `≥n R.C` clauses
without publishing internal witness symbols.

The previous collapse made `f0(x) ≈ f1(x)` true by construction whenever both
functions had filler `C`, so a normalized `≥2 R.C` disequality clause could
never certify. A regression test covers the exact same-filler shape in plain
and repair certificate modes. The complete serial release suite passes 1,828
library tests, all integration targets, and eight intentional ignores. This
changes only the certificate model construction; the final all-residual-clause
check remains the complete-answer gate, and no CB-calculus rule changes.

### Automatic production coverage: 590 of 592 (2026-08-01)

IBEX array `49721626` completed all 592 default `km classify` tasks from commit
`4703045`. Audit `49734184` verified every terminal row, checkpoint,
profile/production route trace, and binary identity. The final statuses are 590
`ok`, one `error`, and one `timeout`. Full-IRI scoring gives 587 exact retained
Konclude-signature matches, the independently adjudicated inconsistent cases
2669 and 15516, and the independently adjudicated 10860 `ok/nogold` result.

Ontology 10860 automatically selects `ht_rules` and completes in 0.0403 seconds
at 10.31 MiB. Its fail-closed explicit rule/ABox cardinality certificate is
independently supported by HermiT on the extracted inconsistency core. The only
remaining non-completing inputs are 1194 (`error`) and 4669 (`timeout`).

On ORE 1194 this correction reaches the next residual family rather than
closing the ontology. `Q_118720` and `Q_118721` form the exhaustive disjoint
partition between at most two and at least three qualified `connects`
successors. A restart-zero diagnostic still declined, in 113.92 seconds at
5.15 GiB, because the death-tolerant model pass encountered the same
empty-head contradiction. The next closure step must construct a consistent
cardinality-aware partition model; reducing the retry budget is insufficient.

### Complete automatic sweep: 587 exact matches (2026-07-31)

Source-bound IBEX array `49701329` completed all 592 default `km classify`
tasks using the `ebe56bd` source and binary SHA-256
`c6f3e01c67421f3ae97c5edadf59a10befea361385dcdd0912dcbb9e762f9317`.
Independent audit job `49710709` validated every terminal row, checkpoint,
profile/production route trace, and binary hash. The final statuses are 589
`ok`, one `error`, one `timeout`, and one `unsupported`. Full-IRI scoring gives
587 exact Konclude matches and the two adjudicated consistency mismatches 2669
and 15516.

The only semantic change from the accepted 592-row baseline is 7499: it moves
from `error` to `ok/match` through automatic `certified_card_proxy_abox`, in
86.7359 seconds at 2,409.59 MiB, with signature SHA-256
`f82850c6582131358cd9ecc108888e2131734900cf687d055a7a7c0f4fece17d`.
All other 591 status, verdict, signature, and selected-route rows are unchanged.
The three remaining non-completing ontologies are 10860, 1194, and 4669.

### Complete v16 automatic sweep: 586 exact matches (2026-07-31)

Source-bound IBEX array `49689798` completed all 592 default `km classify`
tasks with binary SHA-256
`afdc15a00168a23f4426b0ca155f54ad6c3cb65cbad745f07e5f2eef862f0e3a`.
Corrected independent audit `49692538` verified the frozen inputs, source,
binary, harness, checkpoints, route traces, and all terminal rows. The final
statuses are 588 `ok`, two `error`, one `timeout`, and one `unsupported`.
Full-IRI scoring gives 586 exact Konclude matches and two adjudicated
consistency mismatches. The four non-completing rows are 10860, 1194, 4669,
and 7499.

The new `nominal_ni_abox` route closes 6934 automatically and exactly in
199.3235 seconds at 1,434.64 MiB. Its signature SHA-256 is
`5e60a794400802833a9d5785abb6320b7b13d702e48a4c810462bad6c1fc931e`.
The regression controls remain exact, including 15846 through
`certified_nominals` in 219.4067 seconds at 19,036.76 MiB.

The first dependent audit, job `49689799`, exposed an audit-model gap: eight
ontologies legitimately refine the source candidate `nominals` to
`nominal_ni_abox` only after the frontend has proved the typed normalized ABox
certificate. The revised generic check permits that transition only when the
serialized source profile contains the required structural candidate fields;
it contains no ontology identifiers. Audit script SHA-256 is
`074690b2e9f3507048315d27f04e85be4ca69469c003a6c3cda934797877a57c`.

### Certify typed-ABox SHOIQ routing (2026-07-31)

The frontend now refines a nominal source candidate to `nominal_ni_abox` only
after normalization proves a complete positive-data-assertion omission
certificate. The certificate accounts for inherited data properties,
class-conditional maximum and exact cardinality one, duplicate values,
`rdfs:Literal`, `owl:topDataProperty`, and unsupported constructs on each
property. The route preserves the exact CB fallback and uses the no-blocking
SHOIQ complete-answer-or-defer worker.

The bridge also accepts a valid empty internal individual suffix when its full
IRI proxy resolves, allocates trusted ABox-only named classes, rejects generated
markers, and retains inverse-functional clauses exactly. No CB rule premise,
conclusion, ordering, redundancy condition, or fixpoint changed, so this work
does not require Lean re-certification. The serial release suite passes 1,825
tests with zero failures and eight intentional ignores. Focused IBEX job
`49689197` matched 6934, 10702, 15846, and 6999 exactly before the full sweep.

### Complete v15 automatic sweep: 585 exact matches (2026-07-31)

Source-bound IBEX array `49680023` completed all 592 automatic `km classify`
tasks with binary SHA-256
`914c7bb517ef90182a420f4cbbaec7051720b291d74db4fdd2b1e8c6eca72ef0`.
Dependency-bound audit `49680024` exited successfully after verifying all
terminal rows, source and binary hashes, harness components, route traces,
checkpoints, and expected nonmatches. Terminal statuses are 587 `ok`, three
`error`, one `timeout`, and one `unsupported`. Full-IRI scoring gives 585 exact
Konclude matches and two contested consistency mismatches.

This is one additional automatic exact match over v13: 10702 now selects
`nominal_ni_tbox` and matches exactly in 2.5909 seconds at 21.36 MiB. The
specialist-scoped `SameIndividual` admission preserves 15846, which matches
exactly through `certified_nominals` in 213.1123 seconds at 19,038.13 MiB.
The five non-completing rows are 10860, 1194, 4669, 6934, and 7499. The
contested completed rows remain 2669 and 15516.

### Scope native SameIndividual admission to the 10702 specialist (2026-07-31)

The generic native ABox bridge again rejects `SameIndividual` transactionally
and leaves classification to the exact fallback. Only the source-profile-gated
`nominal_ni_tbox` specialist may collapse equality components into native
roots. This preserves the automatic 10702 recovery without diverting large
equality-heavy ontologies into an unsuitable native run.

The change fixes a measured v14 regression on `ore_ont_15846.owl`, whose
129,647-individual ABox contains 66,423 `SameIndividual` axioms. Both the
pre-query-collapse v14 binary and a query-collapse-disabled candidate timed out
at 240 seconds near 6.4 GiB, proving that query equivalence was not the cause.
The source-bound replacement was built by IBEX job `49679551` from archive
SHA-256
`f5be1ce9ea8a6b663a39cac50c9a02c4eeb29342a86d8243540a8cf2ffbbb6fc`;
binary SHA-256 is
`914c7bb517ef90182a420f4cbbaec7051720b291d74db4fdd2b1e8c6eca72ef0`.
Automatic-route gate `49679552` matched Konclude exactly on all three arms:
10702 in 2.2759 seconds at 21.39 MiB, 15846 in 209.9367 seconds at
19,060.12 MiB, and control 6999 in 0.2980 seconds at 83.06 MiB. The complete
serial release library suite passes with 1,817 tests, zero failures, and eight
intentional ignores.

### Complete v13 automatic sweep: 584 exact matches (2026-07-31)

Source-bound IBEX array `49665768` completed all 592 automatic `km classify`
tasks. Integrity audit `49665770` verifies the frozen binary, source archive,
harness, canonicalizer, watchdog, and both audit programs. Terminal statuses
are 586 `ok`, four `error`, one `timeout`, and one `unsupported`. Full-IRI
scoring gives 584 exact Konclude matches and two contested consistency
mismatches. The non-completing rows are 10702, 10860, 1194, 4669, 6934, and
7499. This sweep includes the automatic 12653 recovery but predates the
automatic 10702 specialist.

Route-consistency audit `49665771` reports two metadata mismatches, 11311 and
11745: their source profile initially selects `elc`, the normalized frontend
sets `el_rbox_safe=false`, and production correctly falls through to
`cb_plain16`; both final signatures match gold exactly. The audit currently
models a selected route as terminal rather than allowing this documented ELC
defer path. These are audit false positives, not reasoner result differences.

### Collapse explicitly equivalent CB classification roots (2026-07-31)

The default CB classifier now runs one root query for each group of named
classes connected by explicit opposite unit implications
`A(x) -> B(x)` and `B(x) -> A(x)`. Those clauses prove that the classes have
the same interpretation in every model. KM classifies the least-id
representative through the unchanged calculus, then restores the exact
non-reflexive subsumption row for every group member. One-way implications are
never collapsed. `KM_NO_QUERY_EQUIV=1` retains the prior schedule for
differential testing, and split or ordered-resolution experimental routes
remain unchanged.

This changes query enumeration only, not rule premises, conclusions, ordering,
redundancy, or the derived per-query fixpoint, so it requires no Lean
re-certification. Focused tests cover transitive groups, exact output-row
restoration, and one-way rejection. The complete serial release library suite
passes with 1,815 tests, zero failures, and eight intentional ignores.

The target profile is ORE 1194. Its current one-worker nominal route seeded
only 2,850 of 70,231 roots in 300 seconds, created 7,378 contexts, and queued
278,269 messages without reaching the message fixpoint; peak RSS was 1.59 GiB.
An independent scan of its frozen 1,062,240-clause frontend payload finds
3,426 mutual-unit groups and 5,204 removable roots. This is a measured 7.4%
query reduction, not a closure claim. The source-bound IBEX candidate matched
gold exactly on controls 1034, 2237, and 6999, but 1194 still failed. A
separate scheduling gate tested periodic message-fixpoint drains every 64,
128, and 256 roots; all three runs failed at about 198 seconds and
3.75–3.77 GiB when the default 190-second central cap expired. Giving the
parallel central strategy 295 seconds and disabling its late retry also did
not close 1194: it reached the external 300.0413-second timeout at 4.17 GiB.
Query equivalence remains an exact general optimization, but neither query
batching nor central-budget reassignment is a route for this residual.

### NI-gated nominal specialist restores 10702 automatically (2026-07-31)

Automatic routing now recognizes the source-feature layout of
`ore_ont_10702.owl` and selects `nominal_ni_tbox`. The specialist preserves the
validated clausal TBox representation and runs the single-threaded
hypertableau with inverse-safe pairwise blocking. Before publishing any
classification, it checks completed models for the actual missing
nominal-introduction premise: a blockable number-role neighbour of a root that
is not that root's direct successor. It defers if that premise occurs.

The frontend can omit the ontology's one positive data assertion only after
proving its integer datatype range and explicitly asserted named domain.
`SameIndividual` components are canonicalized before native nominal roots are
constructed, and redundant universal ground markers no longer count as
dropped clauses. Inputs outside the complete source-layout gate retain the
ordinary exact nominal CB route.

The source-bound IBEX probe used binary SHA-256
`f2a7d50a60726c5c14f0fc1f3b4225db858749096658cd2b11539f1fc84642d9`.
It completed in 2.6099 seconds at 19.84 MiB and matched Konclude exactly:
587 canonical subsumptions, no unsatisfiable named classes, consistent, and
signature SHA-256
`eee761d0c89347a42ce9a221e7d98295f4a9d7527c755cb3eafa9978cc06d55b`.
The automatic-route 592-ontology regression sweep is job 49676527; its result
remains pending and is not included in the completed benchmark totals.

### Exact numeric datatype bridge restores 12653 automatically (2026-07-31)

The source-terminology bridge now certifies a bounded atomic numeric datatype
fragment instead of rejecting every decimal-derived range. The certificate
uses the frontend's OWL 2 datatype relation procedures to preserve the
directional tower
`positiveInteger ⊑ nonNegativeInteger ⊑ integer ⊑ decimal`. It accepts only
atomic ranges, cardinalities from zero through two, one declared range per data
role, and exact nested range intersections. Unknown ranges, larger
cardinalities, conflicting role ranges, unsupported datatype clauses, and
unrepresented interactions still defer to the complete fallback.

This restores `ore_ont_12653.owl` through the normal automatic
`production_all` route. Source-bound IBEX build job 49665164 produced binary
SHA-256
`1c904f79ed1058e4dd3395c1028eb14f6fb41e420940c88d66f67a1dd78e1bed`
from source archive SHA-256
`86b40a456258f161d673f6589826bce6ead9830dc360a2e65685578d141a2f95`.
Exact gate job 49665588 completed on an Intel Xeon Gold 6248 in 0.1012 seconds
at 39.81 MiB. KM and Konclude both produce ten subsumptions, no
unsatisfiable named classes, and a consistent ontology; the signature has
zero missing or extra entries. The complete local library suite passes with
1,808 tests, zero failures, and eight intentional ignores.

### Exact positive-EL ABox materialization restores 1579 and 3377 (2026-07-30)

Automatic routing now distinguishes a positive EL++ ABox from a general
nominal ontology. The frontend retains `SameIndividual` and
`DifferentIndividuals` exactly, checks their union-find consistency, and
issues a source-only materialization certificate only when the TBox and ABox
contain no disjunction, complement, number restriction, functionality,
concept-level nominal, datatype constraint, negative assertion, rule, import,
or bottom role.

The orchestrator does not simply drop that ABox. It represents each equality
class of individuals as a fresh EL completion node, seeds every class
assertion, materializes each ground role assertion as an edge between the
corresponding nodes, and checks all inequality pairs. A normalized non-EL
clause set or incomplete typed ABox makes the certificate decline. Only a
successful consistency decision permits the nominal-free `production_all`
taxonomy. This is a frontend routing and EL-model certificate, not a change to
the CB calculus, so it needs no Lean re-certification.

Source-bound IBEX build job 49637596 produced binary
`d4ccde36263f9044fc891787ad39bf543b96ab0f27a153477712fd2dadcd55c7`.
Automatic-route exactness job 49637883 matched the complete Konclude
signatures:

- 1579: 56,782 pairs, 12.33 seconds, 852,504 KiB;
- 3377: 4,490,309 pairs, 37.03 seconds, 1,971,828 KiB.

Both have zero missing or extra pairs, identical consistency, and identical
empty unsatisfiable-class sets. The complete release suite passes serially:
1,826 tests passed, zero failed, eight ignored. The serial setting avoids
pre-existing environment-variable interference between tests that configure
different reasoning routes.

### Elide isolated tautological top-role inclusions; restore ore_ont_541 (2026-07-30)

The functional-syntax frontend now removes
`SubObjectPropertyOf(R owl:topObjectProperty)` and the corresponding data-role
axiom only when the relevant top property has no other logical occurrence in
the ontology. Such an inclusion is true in every OWL 2 interpretation. Before
this pass KM represented the builtin as an ordinary role and produced a
write-only `R(x,y) -> U(x,y)` clause plus an RBox row. The CB result did not
depend on that row, but the universal-role feature made the otherwise suitable
Konclude-derived completion bridge decline `ore_ont_541`.

The pass scans the source document before normalization and removes matching
axioms from both the ontology AST and the independently extracted RBox. A
declaration is not treated as a logical use. Any other use of either builtin
top property disables the entire transformation, so an ontology that needs
universal-role semantics is unchanged and still follows the existing
fail-closed path. `KM_NO_TOP_ROLE_ELISION=1` is a differential-test switch,
not a routing option.

Source-bound IBEX job 49633775 built revision `af4cb54` with archive SHA-256
`a19af2619f9c083dee1508e82b9ca9f8235f17b393b489b77a7c63a61e2a50af`;
the installed binary SHA-256 is
`0e9e612a3c51b03f0709ce1ae3c10a67bdd70653bdc83480bc0f3cd8c64cd460`.
Exact test job 49633776 classified `ore_ont_541` through the normal automatic
portfolio in 0.15 seconds at 29,760 KiB. Its full result has 164/164 reference
pairs, zero missing, zero extra, the same empty unsatisfiable-class set and the
same consistency verdict. The change is semantics-preserving frontend
preprocessing and does not alter a calculus rule, so it needs no Lean
re-certification.

### One prepared ontology shared across parallel CB workers (2026-07-30)

Split the CB engine's immutable ontology state out of `Engine` into
`PreparedOntology` (`Engine::prepare` / `Engine::from_prepared`): the normalized
clause arena, the Hyper candidate indexes, the trigger-analysed `Sig` and the
nominal-enumeration certificates. `Reasoner::saturate` prepares the ontology
once and gives every worker the same `Arc`-shared copy, so the sequential run,
each static chunk and each work-stealing worker no longer hold a private clone
of the clause set. Retained insertion is the only writer and now goes through
`Arc::make_mut`, so an engine that still shares a prepared ontology copies
before it mutates. Preparing once also removes the throw-away engine that
existed only to enumerate the named queries, and the `KM_SPLIT` search reuses
one prepared ontology across its branch engines instead of re-indexing the
clause set per search node.

On `ore_ont_1194` (1,062,241 clauses, 88,440 interned concept names, 221,086
class assertions) the clones were the 20 GiB wall. Engine peak RSS over an equal
240 s of saturation, `KM_NOMINALS=1`, 56 threads: **19.58 GiB -> 4.15 GiB**.
TBox-only mode over the same 240 s: 1 thread 1.59 -> 1.59 GiB, 8 threads 4.90 ->
2.75, 16 threads 7.78 -> 3.87, 56 threads 19.67 -> 4.97. The marginal cost of an
extra worker at 56 threads falls from about 335 MB to about 62 MB, the residue
being per-engine saturation state that cannot be shared. A fixed 40-query run
(same work in both builds) drops 13.79 GiB -> 2.24 GiB.

1194 is **not** closed. With memory no longer the limit it is wall-clock bound
far past the contract (no fixpoint after 1,800 s at 56 threads), and its default
classify route still fails at about 33 s in both builds with the reported
`nominal mode: f(o) term space exhausted (f id 124950, individual 18055)` limit:
`COMP_IND_BITS = 17` leaves about 32,767 Skolem-function ids in the composite
`f(o)` range and the absorbed nominal route introduces 124,950. Lifting that
encoding limit is the next step for the route, and it is untouched here.

Fixpoint-preserving: preparation is a pure function of the input clause set
(`Engine::new` is `prepare` followed by `from_prepared`), the shared state is
immutable for the whole saturation, and the query partition is unchanged, so
each worker derives exactly what it derived before. Validation: byte-identical
engine output HEAD vs shared on 10 ORE ontologies at 1, 4 and 8 threads, the
same in nominal mode on the five of them with an ABox, byte-identical frontend
output, and `cargo test --release` at 1779 passed / 0 failed / 8 ignored plus the
integration suites. Numbers, commands and caveats in
[`results/benchmarks/2026-07-30-cb-shared-prepared-ontology/`](results/benchmarks/2026-07-30-cb-shared-prepared-ontology/README.md).

### Cached completion diagnostic gates restore ore_ont_3215 (2026-07-30)

`ore_ont_3215` classifies again inside the benchmark contract on current main.
IBEX job 49624875 ran the exclusive `cpu_intel_gold_6248` node at 240 seconds
and 20 GiB: the isolated `ht_bridge` route finished in 162.2 s at 5,560,592 KB
and the production `auto` route in 161.9 s at 5,500,480 KB. Both signatures are
exactly equal to Konclude gold, with 3,923,171 pairs, zero missing, zero extra,
no unsatisfiable-class difference, and the same consistency result.

The 2026-07-27 full sweep reported `ore_ont_3215` as a timeout on every one of
the 44 KM arms, and the source-bound historical rerun of the 2026-07-13 KPSet
closure binary (job 49522590, exclusive node) timed out as well. So the cause
was not a regression against that closure. Rebuilding `91db9fb` and current
main from source and running both on the same host confirms it: the historical
binary needs 397.7 s in its HT worker at 5,353,720 KB, current main 385.8 s at
5,536,200 KB, and both produce the exact 3,923,171-pair signature. The KPSet
design is intact; what the ontology lost was headroom.

Phase instrumentation (`KM_BRIDGE_PROGRESS`, now printing per-phase seconds)
places the cost precisely. Of the 386 s, the bridge environment takes 1.1 s,
saturation 34.4 s (answering 36,650 subjects directly and leaving the
documented 18,323-subject residue), the KPSet barrier 0.8 s, and verification
12.7 s with zero pairwise subsumption tests. The remaining 340 s is the
satisfiability phase: 18,323 synchronous completion jobs.

Sampling that phase shows over a third of it inside `getenv`. The completion
rule bodies read `KM_BRIDGE_WATCH_TAG`, `KM_BRIDGE_WATCH_NODE`,
`KM_BRIDGE_SEARCH_LOG`, `KM_BRIDGE_DUMP_CLASH` and their siblings inline, once
per concept addition, in `insert_concepts_to_individual_concept_set`,
`add_concept_to_individual{,_skip_and_processing}`, `create_successor_individual`
and the clash/OR sites, plus once per `pop_branch_epoch` in
`ProcessContext::ht_check_dangling_satellites`. `std::env::var` also takes the
process-wide environment lock and allocates a `String` on every call. The
2026-07-13 closure removed exactly this cost from the saturation hot path
(`saturation/mod.rs` cached gates); the completion layer never received the
same treatment, and later completion work multiplied the number of call sites
it crosses.

`konclude_ht::completion` now owns cached accessors for every one of these
CLI-only diagnostics, built from the same `OnceLock` pattern
`saturation/mod.rs` already uses, and all 50 inline reads route through them.
The environment is immutable for the life of a worker and no route bundle,
orchestrator path, or test sets any of these variables, so each accessor
returns exactly what the inline call returned. `KM_BRIDGE_WATCH_TAG=<tag>` and
the rest behave as before. Nothing else changes: no rule fires differently, no
derived set moves, and no Lean re-certification is required.

On the same workstation the isolated `ht_bridge` route drops from 385.8 s to
215.4 s at 5,543,772 KB, still exact. A new integration test
(`engine/tests/completion_hot_path_env.rs`) fails the build if an inline
`std::env::var` returns to a completion rule body or to the process-context
epoch check, and a unit test pins every cached gate to its unconfigured
default. Release validation is 1,813 passed, 0 failed, 8 ignored.

The first family harness, job 49622765, stopped early because its comparator
returned a nonzero status for a mismatch. Job 49625540 completed the remaining
panel: 7581 and 9540 stayed exact, 4669 timed out, and the intermediate binary
remained incomplete on 148. The corrected focused recheck, job 49625668, made
11745, 3215, 9663, and 10621 exact under the 240 s / 20 GiB contract. The
latest-source 20-case panel, job 49626062, completed with 16 exact signatures.
The exact set is 148, 3215, 4054, 4755, 7127, 7581, 8068, 8864, 9540, 9663,
9724, 10621, 11315, 11745, 12414, and 14817. Ontologies 541, 4669, and 12653
timed out. Ontology 7914 returned an error because that panel executable
predates the feature-based independent-ABox route; the focused feature-router
gate validates 7914 separately.

The evidence is in `results/benchmarks/2026-07-30-3215-restoration/` and the
causal record in `docs/SOLVE-3215.md`.

### Restore exact ore_ont_7499 with clause-retained cardinality fences (2026-07-30)

The 2026-07-27 full sweep records ore_ont_7499 as unsolved on every current-main
route: `auto` errors at 190 s, `manual` and the documented `card_race` /
`htforce_race` environments time out at 240 s, and `production_all` publishes a
SOUND but INCOMPLETE taxonomy — the CB engine finishes in 68.8 s with 32,847 of
the 36,145 gold subsumptions (full-IRI taxonomy `c9450c3e…` against the
Konclude/HermiT identity `a87bedcb…`). Every one of the 3,298 missing pairs
needs the `≥2 VO_0001243.OBI_0100026` recognition that defines `VO_0000641`;
the first-class `≥n` rules derive it, the CB engine does not. The historical
`card_race` binary (`0d20dd1`, 92.8 s / 18.5 GiB, sweep evidence
`results/benchmarks/2026-07-18-ore-solve-routes/evidence/retained-route-rerun/`)
answered gold-exact through the first-class cardinality arm.

Diffing that binary's `cb_to_ht` input against current main shows the arm is now
gated off by three certificate rules that are each stricter than their own
justification. The historical input reached the arm only because `spawn_ht`
passed `rbox = None` (no inverse pairs, no fences, no ABox), i.e. the arm ran
INVERSE-BLIND. This change instead admits the same ontology to the arm with the
inverse-aware configuration current main already has, and the exactness is
recovered at 1.2 GiB instead of 18.5 GiB.

**Clause-retained RBox fences.** `rbox.rs` records a `fenced` row whenever the
first-class RBox channel has no shape for an axiom, even where
`parse.rs`/`normalise.rs` still clausify it exactly: irreflexivity is
`R(x,x) → ⊥`, reflexivity the `R(x,x)` fact, and a complex domain/range on a
NAMED role the ordinary `∃R.⊤ ⊑ C` / `⊤ ⊑ ∀R.C` inclusion. 7499 carries
`IrreflexiveObjectProperty(RO_0002351)` and a `ObjectUnionOf` range on
`VO_0001480`, and both the source and the normalized certificate declined on
those markers alone. They are now admitted: like the plain `domain`/`range`
rows, they constrain a role against classes (or itself) and never merge two role
components, so they add no NN/NI number-role premise, and the Ht consumes the
axiom itself from the clause set. The source certificate additionally proves the
constrained role is outside the number-role component; `role-constraint` stays
fenced because `rbox.rs` uses that one reason for both asymmetry (clausified)
and `DisjointObjectProperties` (dropped), so the normalized recheck cannot tell
them apart.

**Write-only universal super-role.** 7499 declares
`SubObjectPropertyOf(RO_0001000, owl:topObjectProperty)`, a tautology the
frontend compiles to the bridge clause `R(x,y) → U(x,y)`. The certificate
declined on any universal-role occurrence. It now admits the super-role position
only, and the normalized recheck proves the universal role is WRITE-ONLY (no
clause body atom, no counted role, no other RBox row), so nothing can read the
edges it writes. A universal role in the sub position, in a restriction, or on a
number role still declines.

**Native ABox materialization is a separate question.** The old certificate
bundled the number-role separation proof with the native-ABox conditions, so
7499 lost the cardinality arm because its 74 `BFO_0000062` assertions feed a
proper role chain. `OntologyProfile` now carries both halves:
`card_number_role_separable` (number-role separation alone, the precondition of
the `≥n`/`≤n` rules) and the unchanged `inverse_cardinality_role_separable`
(that plus exact ABox materialization). `Route::CertifiedCardNominals` still
requires both — ore_ont_9540 keeps its exact native-ABox route — while the new
`certified_card_proxy_abox` route serves the number-role half alone. It
reproduces the validated `card_race` environment (`KM_HT_ONLY=card`,
`KM_HT_MODE=race`, `KM_ABSORB=0`, CB racing) and adds
`KM_HT_CARD_PROXY_ABOX=1`, which keeps an ABox that fails
`native_abox_role_automata_separable` out of the card input. Seeding the
uncertified ABox instead buys no completeness: the card arm does not finish in
400 s with it and finishes gold-exact in ~110 s without it.

**That route is MEASUREMENT-ONLY and is never selected automatically.**
Dropping ABox axioms removes constraints, so every subsumption it publishes is
entailed — but that is an under-approximation, which proves soundness, not
completeness for the ontology as a whole. Completeness would additionally
require that the ABox cannot change a named-class subsumption AND that the KB is
consistent, because an inconsistent KB entails every subsumption while a dropped
ABox still yields an ordinary taxonomy. The frontend's `abox_inconsistent`
precheck cannot supply the second premise: it closes asserted memberships over
named subclasses, domain/range and `SameIndividual` and fires only on an
asserted disjoint pair or a negative-assertion clash, so `A ⊑ ⊥` with
`ClassAssertion(A a)`, a cardinality clash, and a role-chain-derived range clash
all escape it (new test
`abox_consistency.rs::derived_abox_contradictions_are_not_detected` pins both
counterexamples). ore_ont_7499 alone cannot license the general rule, so
`select` keeps every unmaterializable ABox on the exact nominal calculus and the
route stays explicitly selectable only, pending a general ABox-irrelevance
certificate (the existing `positive_abox_tbox_separable` is the shape one would
take) plus a complete consistency decision.

Result on the workstation (56 shared cores, ontology SHA-256 `37450d59…`):
`km classify --route certified_card_proxy_abox ore_ont_7499.owl` returns 36,145
subsumptions, 0 unsatisfiable, in 114 s of HT worker time (1 m 54 s wall) at
1.04 GiB. The full-IRI fingerprint
(`results/benchmarks/2026-07-27-solving-routes-full-sweep/full_panel_fingerprint.py`)
is `a87bedcb6f6af4e3471686a5a6627a98e4ecd3a8fd102bd610ed38e352d22038`, byte-identical
to Konclude and HermiT in the frozen sweep and to the historical `card_race`
binary's own output. ore_ont_7499's AUTOMATIC route remains `nominals`. Route
selection over the local diagnostic corpus is unchanged everywhere (9540 keeps
`certified_card_nominals`; 10702, 15672, 9635, 10908, 12698, 7914 keep
`nominals`), and the answers of 1603, 7901, 105 are identical to the pre-change
binary. `production_all` is untouched and still publishes its incomplete CB
answer on 7499; the CB `≥n` recognition gap is a separate open defect.

Tests: `routing.rs::the_abox_dropping_card_race_is_never_selected_automatically`
(no profile shape reaches the route through `select`) and
`abox_consistency.rs::derived_abox_contradictions_are_not_detected`;
`frontend/profile.rs::clause_retained_role_constraints_stay_out_of_the_number_component`
(7499-shaped source certifies, chain-connected ABox splits the two halves) plus
eight new fail-closed sources in the existing certificate test;
`orchestrate/cb_to_ht.rs::clause_retained_fences_and_write_only_universal_super_are_certified`
(write-only universal super admitted, a body occurrence declines, every
non-retained fence reason declines);
`orchestrate/race.rs::clause_retained_fences_keep_the_card_arm`; and the routing
tests for the new bundle, its route keys, its names, and the three-way selection.
No Lean re-certification: this changes procedure eligibility and worker input
composition, not a CB-calculus derivation.
### Exact incremental direct-HT classification (2026-07-23)

Extended `IncrementalClassifier` with an explicitly selected hypertableau
backend for the validated direct-clause fragment. The Rust API accepts
`Some(IncrementalBackend::Ht)`, and JSONL `init` accepts `"backend":"ht"`.
The default EL-first/CB-fallback policy remains unchanged. The direct HT gate
rejects every normalized clause set whose complete semantics would require
orchestration side state, including ground/ABox individuals, inverse roles,
datatypes, chains, transitivity, nominals, route fences, and side-cardinality
descriptors.

The backend retains global consistency, per-class satisfiability, and
subsumption-countermodel probes. Addition reuses monotonic UNSAT verdicts.
Removal reuses monotonic SAT verdicts. A concept/role/Skolem-function component
graph preserves probes disconnected from a changed clause, while replacements
freshly check every affected probe. Empty-body and top-body changes invalidate
all components. Full completion graphs are retained only for global and class
probes; pair probes retain Boolean evidence without quadratically duplicating
the graph. The complete candidate state is built before the clause store,
revision, or id allocator changes, so a declined probe leaves the live session
byte-stable.

Stable-layout additions can also replay opaque clash-free completion graphs.
The adapter keeps old branch choices as witness facts, clears historical
dependencies and worklists, and replays every node, concept, and edge through
the enlarged trigger indexes. A completed replay is a SAT certificate for that
probe. A clash or any uncertain replay result falls back to the ordinary fresh
HT search and is never interpreted as UNSAT. The change reuses completed
evidence around the existing HT procedure and does not alter its rules, so it
needs no Lean re-certification.

Six focused release tests compare every committed HT revision with fresh HT
and CB classification. They cover successful model and existential-edge
replay, deletion and replacement invalidation, a replay clash that requires a
fresh probe, global inconsistent-to-consistent deletion, JSONL backend
selection, and atomic rejection of unsupported updates.

The exact staged source passed all 21 EL/CB/HT incremental integration tests
and the full release library gate on `ws`: 1,681 passed, 8 ignored, and 0
failed.

### Exact definition-containment closure: the last ORE 9540 completeness miss (2026-07-26)

v51 (exact job `49443541`) finishes 9540 in 0.97 s / 117 MB and matches 65 of the
66 gold pairs with no extras. The one miss is `UJI_Wall ⊑ Possible_UJI_Wall`.

Diagnosis. Only **4** of the 66 gold pairs are outside the told (asserted-name)
closure, and all four have the same shape: one class's definition conjunct set is
a strict subset of another's —

```
Possible_UJI_Wall ≡ Object_type ⊓ (4 colour hasValues) ⊓ ∃is_completely_inside.Image_type
UJI_Wall          ≡ Object_type ⊓ (the SAME 4 hasValues) ⊓ ∃has_shape.Quadrilateral
                                                         ⊓ ∃is_completely_inside.Image_type
```

Three of them are reached by the completion, because the trigger chain of the
absorbed reverse implication is deterministic. The fourth runs through the
shared colour DISJUNCTION, so the subsumer is carried only by the branch the one
completion model committed to. The logs show the consequence exactly: the
`UJI_Wall` subject arrives at the verification phase already
`result_satisfiable_derivated` (`BRIDGE-KPSET-DERIVED subject 292: 2 candidates`)
with its told subsumer plus one non-absorbable equivalence, so
`Possible_UJI_Wall` was never a candidate, never tested, never emitted — no pair
probe can recover a candidate that was never generated. This is a
CANDIDATE-GENERATION hole, not a search or reuse defect: the prepare/verify
driver and the derived-candidate path are byte-identical to the pre-reuse commit,
so the v45–v51 reuse work changed nothing here. It only made the whole 66-pair
panel finish, which is what exposed the hole.

Fix. `source_named_subsumer_closure` now computes the EXACT, search-free part of
the subsumption relation instead of only the told part. Two rules, both decided
by set containment on the source axioms, applied to a fixpoint so each feeds the
other and the result is transitively closed:

* TOLD — `N ⊑ … ⊓ M ⊓ …` with `M` named ⇒ `N ⊑ M` (the previous behaviour).
* DEFINITION — whenever the source proves `D ⊑ M` (an equivalence side, or an
  inclusion whose right side is the named class `M`) and every top-level conjunct
  of `D` is already known for `N`, then `N ⊑ ⨅conj(D) ⊑ M`.

`And` is a `BTreeSet` in the source syntax, so equal conjunctions are
syntactically equal — the same identity the terminology builder's `concept_cache`
relies on to share one `ConceptId` between the two definitions. No name, tag, or
ontology-specific test is involved. The rule is directional by construction:
`conj(D_M) ⊆ conj(D_N)` justifies `N ⊑ M` only, and the converse needs both the
opposite containment and a definition for `N`.

The pairs enter through the existing seed point, so they are emitted AND land in
the known-subsumer set — they remove pair probes rather than adding any, which
keeps the v51 performance path intact. Nothing in the DDB/discard configuration
changes; unsafe DDB discard stays default off. Structural conjuncts are interned
only where a definition body tests them, and each sweep starts from the smallest
witness set of a single conjunct, so a large source TBox pays for definitions
that can actually match instead of for every conjunct.

Replaying the two rules over `ore_ont_9540.owl` reproduces the gold taxonomy
exactly: 66 of 66 pairs, no extras, including all four non-told pairs.
Regressions: `source_closure_derives_definition_containment_transitively_without_the_converse`
pins the exact derived set on a minimized fixture (definition containment with a
shared disjunction, a told superclass on the subsumee, and a told subclass
underneath it) and `definition_containment_subsumers_reach_the_classification_output`
carries the same fixture through `bridged_classify` on both the plain and the
saturation route.

### Konclude backend-expansion reuse: wire the missing activation site (2026-07-26)

v50 (exact job `49443083`) is behaviourally identical to v49 — 309 910 branch
points on retained nodes, 697 628 on fresh ones, timeout — so the Stage-9 reuse
replay never activates. Cause, from the upstream lifecycle: Konclude activates
the mechanism from **two** places, both funnelling into the activation tail of
`initializeIndividualNodeWithBackendCache` (cpp 22736-22771) —
`getUpToDateIndividual(cint64)`'s CREATE path (cpp 22524-22527) and
`initialNodeInitialize` (cpp 8713-8730), which runs for every node actually
taken off a processing queue. Stage 9 wired only the first. A retained class job
COW-inherits the whole ABox individual-node vector
(`CProcessingDataBox.cpp:451-453` for the queues, jobgen `clearIndiProcessingQueue`
for the clears), so it never materializes an individual and never reaches that
site.

`u25::activate_backend_individual_expansion_reuse` is now the shared activation,
called from both sites; `u03::individual_node_initializing` is the one a retained
job reaches. It stays strictly lazy — nothing walks the association set, so the
198 retained roots are not scheduled up front, and a node is decided only when a
rule actually reached it. A mere id RESOLUTION (`u16::is_nominal_individual_node_available`,
merge/link resolvers) deliberately does not activate; the lazy-lookup HIT path
only counts undecided associations.

Konclude's per-node one-shot (`isNominalIndividualRepresentativeBackendDataLoaded`
+ `isBackendConceptSetInitialized`) cannot be reused verbatim: both bits are
COW-inherited (`CIndividualProcessNode.cpp:272/426`) and are still false on a
Konclude class job only because its base is `statCalcTask->getRootTask()`
(`CSatisfiableTaskConsistencyPreyingAnalyser.cpp:55-56`) — the consistency task
at the FIRST fork, where most ABox nodes were never initialized. KM initializes
every ABox individual eagerly before any fork, so on a KM retained base both
bits are already set. The port therefore keeps the one-shot per calculation job
(`native_reuse_activated_individuals`, cleared with the algorithm and on every
replay re-install), which has the same "at most one reuse decision per
individual per job" semantics.

A RETAINED node with a PENDING reuse decision defers its round instead of
draining its inherited concept-processing queue, so the recorded model is adopted
(or explicitly discarded) before the individual opens its first disjunction. The
deferral is scoped to nodes below the retained watermark — a node this job
materialized has no inherited queue and keeps Konclude's exact fall-through
timing. Nothing is lost: the concept queue is untouched,
`take_next_process_individual` Probes 19/34 drain the reuse queue (Probe 18
always selects prioritized mode, so `take_next` cannot return NONE while that
queue is non-empty — no starvation, no premature fixpoint), and
`individual_node_conclusion` re-queues the node afterwards. The two-way branch
and the fail-closed representability gate are unchanged; the unsafe DDB refuted
discard stays default-off and env-gated.

Exact activation counters on `CompletionTaskHandleAlgorithm` split "never
reached" from "reached and declined" per gate — reached / queued / drains /
forks / replays / defers / lazy-hits, and repeat / no-record / no-elements /
unrepresentable / state / check-pass / check-decline. They are asserted by the
selftests; nothing prints them.

Source-only change: seven new selftests, no build, benchmark, or run numbers.

### Konclude backend-expansion reuse: replay the retained ABox model (2026-07-26)

Ported Konclude's `checkIndividualBackendExpansionReuseable` (cpp 25010-25086)
and `reuseIndividualBackendExpansion` (cpp 25092-25373) plus the prioritized
reuse branching (cpp 24916-25003) into `konclude_ht::completion::u25`, live
against the typed native-ABox association.

A derived task (a class job) starts from the DETERMINISTIC consistency root, so
the consistency model's non-deterministic ABox state is not in the inherited
graph — it lives only in the published backend associations. Without this
replay every class job re-derives it disjunct by disjunct; the v49 search-site
read-off on `ore_ont_9540` measured 312 052 branch points opened on retained
ABox nodes against a 326-node retained base, where Konclude opens none.

The replay adopts the recorded merges, chosen disjuncts, neighbour-role links
and distinctions in ONE step, under a single NON-deterministic dependency track
point installed as alternative 0 of a two-way branch whose alternative 1
discards the reuse and keeps the ordinary expansion. It never writes at the base
dependency and never touches the deterministic label replay, so a clash under
the adopted model backtracks into normal search instead of being reported as an
entailment. A typed record that is not fully representable is discarded rather
than partially replayed. Konclude's label-size late-dynamic activation
thresholds are deliberately not ported.

Type-checked only; no build, benchmark, or coverage numbers yet. Full rationale,
soundness invariants and the pending measurement are in
`diagnostics/9540-konclude-trace/ANALYSIS.md` "Stage 9".

### Retained-state incremental CB insertion and exact deletion (2026-07-23)

Extended `km incremental` from its lower-level addition-only EL++ store to an
exact general `IncrementalClassifier`. Pure-EL additions retain the existing
completion fixpoint. Disjunctive, equality, nominal, and supported cardinality
normal forms route to the CB worker. Ordering-stable monotone CB additions now
deep-fork and resume the completed context graph: they append ontology indexes,
invalidate shared closures and nominal shortcuts, replay every active old
Hyper side, and send new consequences through the ordinary Eq, Factor, Join,
Succ, Pred, and message-fixpoint paths. Successful receipts report
`strategy: cb_delta` and retained answer/edge counts.

The preflight uses an exact rebuild when an insertion changes an existing
trigger-sensitive ordering, changes automatic definer-disjunction routing,
adds an asserted ground equality that changes the deterministic quotient, or
adds a named-individual fact without the historical demand-seeding record,
promotes a direct `C -> bottom` signature shortcut, or would collide a later
input individual with an allocated additional nominal. One-shot
split/root-ordered/query-subset routes also rebuild. Every deletion or
replacement still rebuilds because CB does not retain the derivation
dependencies needed for safe retraction.

Initial clauses and accepted additions receive stable, non-reused ids.
`remove_clauses` deletes by id, while `apply_change` and the JSONL `change`
command combine deletion and addition in one atomic revision. A candidate that
drops a clause, reaches a resource backstop, refers to an unknown id, or repeats
a removal id is rejected without changing the live result or id allocator. The
JSONL parser also rejects unknown side-channel fields instead of ignoring data
that this direct clause API cannot classify.

Differential tests compare every accepted retained CB revision with a new
`km engine` process and every EL revision with fresh EL classification. They
cover multi-revision disjunction, normalised role-chain recognition, new
symbols/functions/successor contexts, ontology facts, equality-based number
restrictions, new and existing nominals, EL-to-CB and CB-to-EL transitions,
removals, and atomic replacement. After a successful delta, unsupported input
and a forced message-backstop failure both leave the serialized live answer,
revision, and ids byte-identical; a later retained delta still matches fresh.
This changes scheduling/state ownership around the same monotone calculus
rules, so it needs no Lean re-certification.

The original snapshot foundation passed the full release test suite in IBEX
job `49338486`: 1,627 tests passed, 8 ignored, and none failed. A
five-repetition single-thread EL microbenchmark
in job `49338646` retained 50,000 facts while adding one clause to a
10,000-clause snapshot. Its median update latency was 14.8 ms, versus 72.6 ms
for a fresh `km elc` union worker. This 4.90× end-to-end synthetic result
includes fresh-worker startup, parsing, and serialisation and is not a corpus
performance claim.

The retained-CB revision passed the full release suite in IBEX job `49340558`:
1,620 tests passed, 8 ignored, and none failed. IBEX job `49340574` measured
the retained CB path on 1,001 initial clauses: a five-repetition median delta
took 3.14 ms and retained 1,500 answer pairs, versus 25.67 ms for a fresh
`km engine` union process (8.18× end-to-end). The
fresh measurement includes process startup, parsing, and serialization; this
is a synthetic scale check, not an ORE claim.

### Addition-only incremental EL++ classification (2026-07-22)

Added `IncrementalElClassifier` and the `km incremental` JSONL session. An
accepted transaction adds normalised EL++ clauses, retains the old completed
subsumption relation and role graph, rebuilds rule indexes, and replays retained
facts so newly enabled consequences enter the ordinary completion worklist.
Unsupported and non-EL updates are rejected atomically.

The compact normal-form translation has one non-monotone corner: adding the
filler half of a previously one-sided Skolem existential replaces
`A ⊑ ∃R.⊤` with `A ⊑ ∃R.B`. The session compares direct normal-form sets and
starts a fresh completion for that transaction instead of retaining the old
top edge. Eight focused feature tests compare incremental results with fresh
completion and cover role inclusions, chains, conjunction, bottom propagation,
reflexivity, inconsistency, transaction rollback, and this restart path. IBEX
jobs `49307560` and `49308032` also pass the existing EL tests and exact-source
feature suite. Batch classification and calculus rules are unchanged, so no
Lean re-certification is required.

### Verified multiple explanations and OWLAPI adapter (2026-07-23)

Extended `km explain` from one deletion result to deterministic hitting-set
enumeration of source-level justifications for named-class subsumption,
named-class unsatisfiability, and ontology inconsistency. Every published
support completes minimisation and is then reclassified as the exact final
source subset. Check-limited unfinished candidates are discarded. Schema 2
reports per-support verification/minimality, separate check and justification
limits, enumeration completeness, and the source prefix declarations needed
to parse abbreviated functional syntax.

Every candidate enters `auto`; manual and forced matrix procedures are rejected.
Route declines, relevant dropped clauses, and worker errors stop extraction.
The oracle was exercised end to end over exact EL completion, the admitted CB
fragment, and the validated DL-safe-rules HT consistency stage. An internal
consistency certificate lets an inconsistency query retain the exact rules-HT
verdict even when the later taxonomy-only fall-through drops an ABox clause;
it does not relax dropped-clause checks for taxonomy queries.

The Protégé 0.3.0 module now implements OWL Explanation API 2.0.1
`ExplanationGenerator` and `ExplanationGeneratorFactory`, with Java
`ServiceLoader` metadata. It flattens loaded imports, invokes schema 2, parses
each returned source node into an `OWLAxiom`, verifies membership in the
flattened source, and fails closed on native errors and bounds. Dependencies
are pinned to OWLAPI 4.5.29, OWL Explanation 2.0.1 with its telemetry 2.0.0
runtime, Protégé 5.6.6, and Gson 2.11.0. The bundle registers a native provider
for Protégé 5.6's core Explain action. Its asynchronous panel exposes
cancellation, the justification bound, source axioms, verification/minimality
status, and complete-versus-bounded enumeration status. The separate
Explanation Workbench has no custom-factory
extension point, so KM does not claim a Workbench registration. Headless Java
tests cover EL alternatives, named UNSAT, CB inverse reasoning, rules/HT
inconsistency, exact unsupported-query rejection, bounds, service discovery,
controller cancellation, and plugin registration/package contents.

Normal classification performs no explanation work. The change alters
orchestration and adapters, not CB rule applicability, so it needs no Lean
re-certification.

### Defer inverse negative-existential mirrors in the HT bridge (2026-07-22)

The HT bridge previously returned a completed classification for ORE 4669 even
though targeted HermiT satisfiability checks refute all 64 sampled named-UNSAT
claims. A later scheduling change removed those false UNSAT claims but exposed
only the incomplete positive projection. The ontology contains 36,495 named
definitions of the form `N ≡ ¬∃R.F`, represented in source NNF as
`N ≡ ∀R.¬F`, together with inverse-role feedback. The bridge does not yet
reconstruct the complete contravariant mirror hierarchy or verify every
cross-region consequence in this fragment.

`bridged_classify_opts` now detects this semantic source pattern and returns
`None` before bridge search whenever inverse roles are present. Automatic
routing can continue to a complete fallback; a forced bridge route reports
unsupported instead of publishing a known false or incomplete taxonomy. The
guard is based on the source fragment, not the ORE ontology identifier.

IBEX job `49307561` built the release binary and passed the focused regression.
On ORE 4669, forced `ht_bridge` exits 3, writes no taxonomy to stdout, and emits
the expected unsupported diagnostic. A source scan found complemented
existential syntax in 26 ORE inputs, 21 of which also mention inverse roles;
this is therefore documented as a fragment-level safety fence. The change
only narrows route eligibility and derives no new calculus consequences, so it
requires no Lean re-certification. ORE 4669 remains unclosed until KM gains the
missing exact mirror mechanism or another complete route.

IBEX array `49309622` then compared frozen main and the integrated feature
binary under automatic routing on all 21 inverse-role inputs from that scan.
All tasks completed at 240 seconds and 20 GiB per run. Twenty ontologies have
identical terminal status and signature. The sole difference is ORE 4669:
frozen main emits the retained nonclaim signature
`dba27c20589ec186e858119dbac18f6e79afb4da001ef16c232feb28231f37dd`,
while the guarded binary reaches the limit without publishing a taxonomy.

### Preserve legal source classes named Thing or Nothing (2026-07-18)

ORE 3524 and 15703 each lost 123,310 strict told subsumptions because their
legal nested source class ends in `#Thing`. ORE 13503 similarly lost the named
UNSAT class `http://www.daml.org/2001/03/daml+oil#Nothing`. The frontend reduced
each full IRI to its last fragment and then treated bare `Thing` or `Nothing`
as OWL top or bottom.

Builtin recognition now tests the complete source identity: only
`owl:Thing`, `owl:Nothing`, and their full W3C IRIs become semantic constants.
Non-OWL source classes with reserved spellings receive collision-safe
`km_src_*` internal names, and the inverse registry restores the exact IRI in
public output. The Python reference frontend and output path mirror the same
ownership-aware rule. A small end-to-end Rust regression checks the told-edge,
named-UNSAT, and 7581 coexistence cases.

After rebasing onto the latest active branch, IBEX job 49088657 passes 1,597
Rust library tests with zero failures and 8 ignored, all 8 integration tests,
and 6 Python parity tests. Fixed `production_all` runs in job 49088661 then
match fresh full-IRI Konclude fingerprints exactly:

| Ontology | Wall (s) | Peak (MB) | Pairs | UNSAT | Full-IRI taxonomy SHA-256 |
|---|---:|---:|---:|---:|---|
| 3524 | 27.7082 | 4600.92 | 1,604,386 | 0 | `090129a7fbaa14652ada3408dd1f160e7dd4a09a3502cc3323d8dad734e8893a` |
| 15703 | 24.4224 | 4350.15 | 1,604,386 | 0 | `090129a7fbaa14652ada3408dd1f160e7dd4a09a3502cc3323d8dad734e8893a` |
| 13503 | 0.0618 | 7.10 | 113 | 1 | `1b8fdf730b9cdce8afed1c69c13e782c6c2dde70c42e5f1d2273dcbdb6b1282b` |
| 7581 regression | 19.4446 | 4318.46 | 1,246,911 | 0 | `27a29aab966ffea74df4aa09c0520545f5908c9fc8e3fc5d10cd3e027b9118d4` |

The giant-specific checker confirms all 123,310 strict told target edges are
present in both 3524 and 15703. HermiT independently confirms the 13503 named
class is unsatisfiable. The regenerated 592-row route registry now contains
586 exact-gold rows, 2 additional adjudicated-correct rows, 1 completed but
unsound row, and 3 rows without a complete validated route. Validated KM
coverage is 588/592. This changes frontend symbol encoding, not CB-calculus
derivations, so it requires no Lean re-certification.

### Complete `43bce75` sweep and rejected 1194/9635 candidates (2026-07-17)

Immutable candidate `43bce75` completed all 592 production tasks on IBEX. The
final evidence set contains **582 ok, 6 timeout, 3 memout, and 1 unsupported**;
against the retained Konclude signatures it contains **576 exact matches, 2
incomplete, 2 consistency mismatches, 1 unsound, and 1 no-gold** among the
successful runs. This has the same terminal-status distribution as `a639ab5`.
The only verdict change is ore_ont_11745 (`unsound` to exact), caused by the
correct tab-delimited gold loader rather than an engine change. The two worker
rows lost to whole-step OOM, ore_ont_3524 and ore_ont_15703, were finalized only
after explicit Slurm `OUT_OF_MEMORY` evidence; all 592 rows carry one binary SHA
and one runner SHA.

Ore_ont_13503 is not stable enough for a single-run correctness claim: the same
immutable `43bce75` binary matched gold in the focused panel but emitted one
extra unsatisfiable local name (`Nothing`) in the complete sweep; `feb0cc6`
reproduced the latter signature. Treat this as a nondeterministic correctness
defect and require repeated identical signatures in future acceptance panels.

Two follow-up implementation candidates were rejected after real-ontology
tests. Sharing seeded-closure head indexes across contexts passed the complete
library suite (1,588 passed, 8 ignored) but ore_ont_1194 still exceeded the 20
GiB cap (20,483 MiB, 89.5 s). Re-deriving forced-successor role-domain facts
during Ht re-drive passed four focused release tests but ore_ont_9635 still
missed `FiniteSemanticStructure ⊑ FiniteRuleSetModel`. Both changes were
reverted; their commits remain in history as diagnostic starting points.

A subsequent clause-level trace established the complete missing 9635 chain:
`FiniteSemanticStructure` implies the exact-one definer `Q_19`; `Q_19` creates a
`hasUniverseOfDiscourse` successor; that role's domain implies `RuleSetModel`;
the resulting conjunction recognises `FiniteRuleSetModel`. Eagerly resolving
the successor generator with its domain added 12 sound clauses but timed out;
restricting the transformation to the single directly useful clause
`Q_19(x) -> RuleSetModel(x)` still changed the formerly terminating run into a
190.7 s internal engine timeout at about 6.7 GiB. The experiment was reverted.
The next 9635 implementation must preserve this recognition outside the CB
context explosion, or fix successor-domain re-drive in the validated Ht route.

The sweep also exposed a scorer resource bug on ore_ont_10689 (14.8 million
canonical subsumptions): the runner parsed KM's JSON taxonomy twice and then
materialized a second complete gold set after reasoner timing ended. Scoring
alone took the Slurm task to 6:40 and about 13.7 GiB. The content-addressed
runner now keeps only the canonical summary and streams sorted gold rows,
computing extras as `output_count - matched_count`. Synthetic differential
cases match the original two-set comparator, including empty local names,
UNSAT differences, and consistency differences. A real ore_ont_9635 run also
validated the corrected immutable-set path. This changes benchmark
post-processing only, not KM output or measured reasoner time/memory.

### DL-safe rule fragment: SameIndividual fires; precise 3-tier contract (2026-07-17)

Audited the full DL-safe rule contract against the ORE 10860 rule set (the 17
`DLSafeRule` axioms partition into **8 pure Class+Role**, **5 Class+Role+Diff**,
and **4 Data/BuiltIn** — greaterThan on dates, `hasClass`/`isSubClassOf`
built-ins). The rule pipeline had two divergent notions of "supported": the
parser/`collect_rules` contract accepted `SameIndividual`/`DifferentIndividuals`
atoms, but `cb_to_ht::build_rule_clause` then **silently dropped** any rule
carrying one (returned `None`). A `SameAs`-guarded rule was therefore presented
as classified while its guard was ignored.

Changes:
- **`SameIndividual` now fires** (the largest soundly-representable shape that
  was being dropped). A *body* `SameAs(u,v)` guard unifies u and v onto one
  Subst variable via a union-find over rule terms (both `__nom__` pins land on
  the shared node); a *head* `SameAs(u,v)` emits `HAtom::Eq` so the rule derives
  the equality. Sound: a single O-guarded node trivially satisfies u ≈ v, and
  any binding where the two individuals coincide collapses onto that node.
- **`DifferentIndividuals` is an explicit, documented deferral.** The fast Ht
  tracks no node distinctness (`HAtom` has only Concept/Role/Eq/Exist), so a
  `u ≠ v` guard has no sound encoding; the rule is dropped at firing and counted.
  Dropping a rule from the one-sided consistency precheck is sound (a lost
  constraint can lose an inconsistency, never invent one), so a Diff-bearing
  rule must NOT decline the route — that would forfeit the fired rules that
  detect the 2669/15516 clash.
- **Data/BuiltIn/DataRange and complex-class atoms still DECLINE the route**
  (strict defer). These are concrete-domain obligations with no DL encoding; the
  parser omits the AST rule, `parsed < source`, and `collect_rules` rejects. This
  keeps ORE 10860 the honest 0.01 s decline (4 of 17 rules use SWRL built-ins),
  as intended — no partial-firing of a datatype ontology.

Regression-safe: 2669 (5 pure fire, 3 Diff deferred) and 15516 (2 pure fire) are
byte-identical; rule-free ontologies are untouched (`build_rule_clause` runs only
under `ht_rules`). The Ht encoding change needs no Lean re-cert (the CB calculus
is unchanged; this is the HT bridge). Tests: parser (SameIndividual parses;
Data/BuiltIn/DataRange drop the rule), encoding (body-guard unification, head
equality, Diff deferral, individual pinning, pure-rule regression), contract
(SameAs accepted, Diff does not decline, mixed corpus accepted, built-in corpus
declines), and end-to-end reasoning (a `SameAs` guard fires on a merged node to
drive a disjointness clash, and does NOT fire without the merge).

Quantified: of the 6 ORE `DLSafeRule` ontologies, the soundly-representable
firing fragment grows from {Class, Role} to {Class, Role, SameIndividual}; the
`DifferentIndividuals` and datatype/built-in shapes remain out of the sound
fragment and are handled by explicit deferral (Diff) or honest decline (built-in).
ORE 10860 is not closed (its built-in date/subclass rules need a concrete domain).


### Incremental CB indexes and interning hot paths (2026-07-17)

Three fixpoint-preserving CB optimizations from the parallel review cycle are
integrated for the next production candidate. Back-subsumption now removes a
discarded worked-off clause from each affected posting instead of rebuilding
every head index. Differential tests compare the incremental state with a full
rebuild for concept, role, ground-endpoint, body, bridge, and merge indexes.
Context-core indexes now store a content hash and collision bucket of context
ids rather than a second owned copy of every `Vec<Pred>` core; exact core
comparison still resolves every lookup. Context-clause insertion also reuses
the hash calculated by its failed lookup instead of hashing new clauses again.
These changes alter storage and enumeration cost only, not rules, ordering,
redundancy, or the derived fixpoint, so they require no Lean re-certification.

### Reject positive-CCEQ trigger candidate after complete sweep (2026-07-17)

Immutable candidate `a0d0148` was built on an IBEX compute node, passed 1,584
release tests plus a 19-ontology sentinel panel, and completed all 592
production tasks as job `49014377`. The candidate left ore_ont_9635 incomplete
on the same missing `FiniteSemanticStructure` to `FiniteRuleSetModel` pair and
regressed ore_ont_9724 from exact completion to a 20 GiB memout. The trigger
change was therefore reverted. Correct tab-delimited gold parsing independently
establishes ore_ont_11745 as exact and raises the current verified route union
to 577; this is a harness correction, not a benefit of the rejected engine
change.

### Bind production rows to the exact benchmark runner (2026-07-17)

Production tasks now accept a content-addressed `SWEEP_RUNNER`, record its path
and SHA in the manifest, and reject result or checkpoint rows whose
`runner_sha256` differs. The evidence-gated OOM finalizer also requires the
runner and records its SHA. Tests verify both runner identity and refusal to
finalize a missing row without explicit Slurm OOM evidence.

### Keep the strict sweep comparator runnable on IBEX (2026-07-17)

`compare_production_sweeps.py` now computes arithmetic means with `sum/len`
instead of `statistics.fmean`, which is unavailable in IBEX's Python 3.7. The
formula is identical for the finite benchmark measurements. This allowed the
strict 592-row SHA and terminal-status comparison for production job
`49012346` to run on the host that stores the immutable datasets.

### Fix false `unsound` verdict on ore_ont_11745 (empty local-name gold rows) (2026-07-17)

`ore_ont_11745`'s lone remaining `unsound` verdict was a benchmark-harness
artifact, not a reasoner error. KM's classification of the ontology is exact:
under both the authoritative `ore_aggregate.load_sig` and `ore_canon`, KM's
output equals the Konclude gold signature (438277 subsumptions, 1592
unsatisfiable classes, consistent), matching Konclude, ELK, and HermiT.

Root cause: the ontology has a class whose IRI ends in `#`,
`<http://purl.org/obo/owl/UniProtKB#>`, whose canonical local name is the empty
string. Its subsumption `UniProtKB# ⊑ PRO_000003147` is written to the gold
`.sig.gz` (by `ore_runone.py`) as the tab-delimited row `\tPRO_000003147` — an
empty left field. The routing-matrix runners' `load_gold`
(`bench_one_matrix_frozen.py`, `bench_one.py`) parsed rows with `line.strip()`
(which deletes the leading tab) followed by whitespace `line.split()` (which
discards empty fields), so this one pair vanished from the parsed gold while
every reasoner's own canonicalized output still contained it. Result: a phantom
`extra=1` and a false `unsound` verdict for KM, Konclude, ELK, and HermiT alike
(observed identically across all four in matrix `c229366f`).

Fix: parse the signature faithfully as tab-delimited rows (`line.split("\t", 1)`
after `rstrip("\n")`, guarded by `"\t" in line`), exactly as the authoritative
`ore_aggregate.load_sig` and `results/router-sweep-harness/fast_soundness.py`
already do. General (fixes any ontology with a `#`/`/`-terminated class IRI),
alters no gold, special-cases no ontology, and never drops a genuine entailment.
Regression test: `results/benchmarks/2026-07-15-routing/
test_load_gold_empty_localname.py`. The same latent `line.split()` pattern
survives in the archived `2026-07-14-9663-closure` analysis scripts, which do
not produce verdicts and are left untouched.

### End-to-end restoration guard for chain-domain recognition (2026-07-17)

Adds `engine/tests/chain_domain_route.rs`, an integration test that locks in
the role-chain domain recognition restoration for ORE 11745 at the `classify`
level, plus the fixture `engine/tests/fixtures/chain_domain_unsat.ofn` (a copy
of the HermiT-confirmed witness `oracle/ontologies/11745_unsat_core.ofn`). With
a scrubbed `KM_*` environment the witness must classify inconsistent
(`GO_0008046` unsatisfiable); with `KM_NO_CHAIN_DOMAIN=1` it reverts to the
historical under-detection (consistent). Test-only, no engine or calculus
change — off-flag behaviour and every other route are untouched.

Motivation from the historical-restore audit: the existing clause-level tests
(`domain_consumer_chain_recognition`,
`domain_consumer_transitive_chain_recognition` in `src/frontend/preprocess.rs`)
verify the recognition *builder* in isolation, but nothing guarded that the
pass is actually wired into `classify` and enabled by default. Losing that
wiring would again omit 11745's unsatisfiable classes. This is separate from
the false `extra:1` verdict above, which came from the gold loader. The new
suite fails closed if the default is ever silently flipped or the pass is
unwired. Verified locally: both directions pass (default → inconsistent,
opt-out → consistent) on a HEAD `km classify` build.

### Skip unchanged role-successor cross scans (2026-07-17)

The CB engine now runs its semi-naive successor×reach cross-step only after
the reach set grows or a successor edge is inserted or re-targeted. Unrelated
context churn previously rebuilt the successor vector and scanned every edge
even though every edge high-water mark already equalled the reach length. The
guard changes only scheduling: it suppresses scans that can emit no messages,
so the derived fixpoint is unchanged and no Lean re-certification is needed. A
differential schedule test compares the gated and unconditional drivers across
edge growth, reach growth, re-targeting, unchanged re-insertion, and idle
rounds; both emit the same ordered message triples and final pushed set.

### Recognise OWL bottom by namespace, not local name (2026-07-17)

The CB adapter and classification readout now recognise only canonical OWL
vocabulary spellings of `owl:Nothing` (plus `⊥` at readout). A user-defined
class in another namespace whose local name is `Nothing` remains an ordinary
named class. This removes a spurious inconsistency and unsatisfiable-class
classification without changing the calculus. Focused tests cover both the
adapter and output boundary.

### Report directly-unsatisfiable named classes (2026-07-17)

A direct `C ⊑ ⊥` axiom marks `C` as a bottom-equivalent concept during CB
ontology construction. That correctly removes `C` from the saturation query
set, but the readout then omitted `C` from the classification because it had no
root context. `Engine::subsumptions` now emits `C ⊑ owl:Nothing` for every real
named class with that marker, excluding the canonical bottom and internal
proxies. Saturation and the derived closure are unchanged. A focused regression
test covers direct and inherited unsatisfiability without flagging unrelated
satisfiable classes. The agent's 41-ontology agreement panel had 40 identical
outputs, one skipped input, and zero regressions.

### Process-tree memory watchdog: always publish a terminal row (2026-07-17)

The production sweep enforced the 20 GB reasoner cap by polling the reasoner
*process group* every 40 ms and killing it on the sample. On the fast-blowup
giants (ore_ont_3524, ore_ont_15703) a giant can allocate several GB between two
samples, so real RSS crossed the 28 GB Slurm hard limit before the poller ever
observed 20 GB. The cgroup OOM-killer then fired, and under Slurm's
`memory.oom.group` it took the whole step, the Python supervisor included, so no
memout row was ever written. The sbatch sanity check then failed under `set -e`
and the array task stayed permanently unfinished on those ontologies.

New `oracle/ore/tree_watchdog.py` replaces the group poller with a watchdog that
enforces the same 20 GB measured cap without giving the reasoner more memory:

- Measurement is over the full process *tree* (descendants by PPID) unioned with
  the process group, so a worker that leaves the group via `setsid` still counts
  toward the cap. `/proc/<pid>/stat` is parsed relative to the final `)` so a
  `comm` holding spaces or parentheses no longer mis-indexes RSS.
- The cgroup's own accounting (`memory.current` on v2, `memory.usage_in_bytes`
  on v1) is read every tick as a race-free backstop, using the reasoner's growth
  since start so a shared cgroup baseline does not false-trip. It stops the run
  as a memout at cap plus a small supervisor headroom, well below the 28 GB hard
  limit, before the kernel OOM-killer can reach the supervisor.
- The supervisor lowers its own `oom_score_adj` and raises the reasoner's, so in
  the non-group cgroup case the kernel prefers the reasoner as victim.
- On a trip the terminal row is checkpointed to a durable, attempt-independent
  path *before* the kill. `production_full_sweep.sbatch` salvages that checkpoint
  (same attempt, or a later array attempt) so a genuine 20 GB blow-up publishes
  its memout row once and is never retried forever. An unsolicited SIGKILL near
  the cap now reads back as a memout, not an error, and the frozen runner always
  prints exactly one terminal JSON row.

Validated by `oracle/ore/test_tree_watchdog.py` (12 synthetic cases: tree-walk
beats the group poller on a setsid escapee, robust stat parsing, cgroup v1/v2
delta accounting, SIGKILL of a SIGTERM-ignoring child, timeout, and an
end-to-end runner run that emits one memout row plus a matching durable
checkpoint). The measured cap and `--mem` allocation are unchanged.

### Absorb the production portfolio's CB fallback clause set (2026-07-17)

`ore_ont_10908` is exact under the isolated `cb_absorb_portfolio16` route
(208.2 s, 1,071 MB, gold-exact 6001/6001 subsumptions; the completed follow-up
array in `results/benchmarks/2026-07-16-routing-complete592`) but times out
under the bootstrap-selected `production_all` route. Both routes run the same
always-on CB fallback (`race_absorbed_plain` inside `race_adaptive_vs_elc`),
so the gap is not the orchestrator — it is the clause set the frontend hands
that fallback.

Root cause: the frontend clausifier's polarity-gated absorption
(`normalise.rs`, `Clausifier::absorb`) reads *only* `KM_ABSORB`. It Horn-ifies
LHS disjunctions and drops the unguarded `⊤ → Q ∨ A` excluded-middle clauses,
shrinking the live-disjunction blow-up at source — this is the mechanism the
2026-06-21 ablation named the "dominant lever" (recovers 6212, 10908, 15491,
16444; 0 unsound, 0 incomplete, 0 regressions). `cb_absorb_portfolio16` sets
`KM_ABSORB=1`. `production_all` set only `KM_TRIGGER_ABSORB=1`, which leaves the
`absorb` flag off, so its CB fallback saturated the un-absorbed excluded-middle
clause set and hit the 240 s wall on exactly the disjunction family the absorbed
route closes. `KM_TRIGGER_ABSORB` alone drives the Konclude bridge, not the CB
clause encoding.

Fix (ontology-independent, no ontology identity): `production_all{,8,1}` now
carry `KM_ABSORB=1` alongside `KM_TRIGGER_ABSORB=1`, so the CB fallback is fed
the identical disjunction-shrunk clause set `cb_absorb_portfolio16` uses. The
two absorptions compose rather than conflict: `source_axioms` (the bridge's
native Konclude terminology) are recorded from the original NNF axioms gated
purely on `KM_TRIGGER_ABSORB` (`normalise.rs:1264-1306`), so polarity absorption
never changes what the bridge sees, and `mark_subclass_polarity` was already
written to keep triggered antecedents from recreating excluded-middle clauses
under `KM_ABSORB`. The card arm reads the `cardinalities` metadata (unaffected
by `KM_ABSORB`), and the CB engine is sound+complete on any equisatisfiable
encoding, so admitting absorption adds no unsound/incomplete risk. Focused
routing tests pin the composition
(`production_bundles_absorb_the_cb_fallback_clause_set`,
`automatic_sriq_route_absorbs_the_cb_fallback`).

Lean re-certification is NOT required. `KM_ABSORB` is a frontend clausification
choice, not CB-calculus logic (AGENTS.md: "the frontend is not calculus logic").
It changes which equisatisfiable clause set the engine receives, not the
saturation rules, ordering, redundancy, or what the engine derives from a given
clause set; the transform is already corpus-validated verdict-preserving. The
IBEX gate is a `production_all` A/B on the disjunction-absorption family versus
the frozen matrix, confirming the recovery and no bridge/card regression.

### Exact OWL top and bottom recognition (2026-07-17)

The functional-syntax frontend now recognizes `owl:Thing` and `owl:Nothing`
only from their standard OWL names and full IRIs. A user class in another
namespace whose local name is `Thing` or `Nothing` remains an ordinary named
class. Parsing, RBox analysis, and profile routing use the same exact test.

### Lower frontend and EL completion peaks (2026-07-17)

The frontend releases the source document before serializing its owned clause
result. Pure-EL completion releases normal-form vectors after their indexed
copies have been built and before saturation. These ownership changes do not
alter clauses, rule indexes, or derivations.

### konclude_ht bridge: stop dropping colon-localname classes from the universe (2026-07-17)

The Konclude completion bridge builds its classification universe (the set of
real named classes eligible as subjects and candidate supers) by excluding
frontend-synthetic markers and builtin vocabulary via
`orchestrate::cb_to_ht::is_internal` (`bridge.rs::bridged_classify`). That
predicate treated ANY name containing a `:` as internal. A real class whose
localname legitimately contains a colon — a URN class IRI such as
`urn:example:Foo` (for which `short` strips no `#`/`/`), or a colon-bearing
fragment such as `#Part:Whole` — was therefore silently excluded from the
universe: it was dropped as a candidate super (`subs.retain`,
`saturation_known_pairs.retain`, the `known_subsumers` filter), so no
subsumption `X ⊑ ThatClass` was ever emitted, and the drop was counted as
neither unsound nor incomplete. That is exactly the kind of silent
approximation the project forbids.

The colon clause is a proxy for builtin vocabulary (`owl:Thing`,
`rdfs:Literal`, `xsd:integer`, …). Konclude never approximates these classes
away, and the frontend's own internal-name predicate
(`frontend::iri::reserved_internal_prefix`) is prefix-based, not colon-based.
`is_internal` now excludes a colon name only when its prefix is a reserved
vocabulary prefix (`owl`/`rdf`/`rdfs`/`xsd`/`xml`) — exactly the builtins the
heuristic intends to catch — via the new `is_reserved_vocabulary_curie` helper.
The `Nothing`/`owl:Nothing` handling (owned by `is_bottom`) is unchanged.

Soundness/completeness: the change is a strict narrowing of the exclusion set,
so it can only add real classes back to the universe, never remove one; it
introduces no new subsumption test verdict. Every reserved-vocabulary builtin
the filter intends to catch remains excluded. The ORE corpus does contain
colon-localname classes (`12698`), so that ontology is a required focused
regression gate rather than a byte-identity assumption. The fix touches only
the HT-bridge feeder (`cb_to_ht`), not the production CB engine output path. New unit test
`is_internal_excludes_markers_and_builtins_but_keeps_colon_localname_classes`.
See `docs/BRIDGE-UNIVERSE-COLON-CLASSES.md`.

### Protégé 5.6 plugin refresh (2026-07-16)

The Protégé plugin now targets the Maven-published Protégé 5.6.6 API and OWL
API 4.5.29, uses the pure-Rust `km` executable without the legacy Python/moose
fallback, and reports version 0.2.0. It flattens the loaded imports closure
before classification, maps results using complete IRIs rather than ambiguous
local fragments, captures subprocess diagnostics, and enforces a configurable
timeout. Headless regression tests cover imports and duplicate local names.
The plugin guide now includes complete installation and runtime configuration
instructions for Linux, macOS, and Windows.

### Standard OWL syntax input adapter (2026-07-16)

`km classify`, `km profile`, and `km features` now accept OWL functional
syntax, OWL/XML, RDF/XML, and Turtle. The adapter detects the syntax from file
content and extension, with `--format` and `KM_INPUT_FORMAT` overrides for
ambiguous inputs. OWL/XML and RDF serializations pass through Horned-OWL's
structural ontology model before entering KM's existing functional-syntax
frontend, so every route continues to consume the same normalized clause
contract.

The adapter fails closed when RDF-to-OWL mapping is incomplete and when an
ontology contains unresolved imports. This prevents KM from silently
classifying a partial ontology. Native functional-syntax benchmark inputs keep
their existing direct path. Cross-syntax tests check that a simple subclass
ontology produces equivalent normalized clauses in OWL/XML, RDF/XML, and
Turtle. See `docs/INPUT-FORMATS.md` for the interface and licensing details.
### konclude_ht bridge: accept deterministic subsumers without a pair probe (2026-07-16)

The Konclude completion bridge's non-deterministic subject verification
(`bridge.rs::classify_one`) probed EVERY candidate subsumer with a full
`bridged_unsat(s ⊓ ¬c)` satisfiability test, including candidates that the
completion model already proved to be *deterministic* subsumers. That re-runs an
expensive probe for a subsumption that is already entailed.

Konclude never tests deterministic subsumers. Its satisfiability-message
analyser extracts the root node's branch-independent label concepts
(`branching_tag <= max_deterministic_branch_tag`,
`create_root_class_subsumption_message`) as a `TellClassSubsumption` message and
records them directly through `add_subsuming_concept_item`; only the
possible-subsumption MAP is scheduled for pair tests. The port already delivers
and processes that message (`process_class_subsumption_message`), so on a
non-authoritative subject the item's `subsuming_concept_item_set` holds exactly
those certain subsumers — but the pairwise loop could not see them, because
`candidate_state` reads the possible map, not the subsumer set.

New `SynchronousKPSetClassState::certain_subsumer(subsumed, subsumer)` reads that
subsumer set, and the pairwise loop accepts a certain subsumer directly (records
the pair, skips the probe) before the `candidate_state` / `pseudo_model_refutes`
/ `bridged_unsat` cascade. This mirrors the trust the authoritative read-off
already grants deterministic label positives (same file, the `authoritative`
branch pushes them with no probe). It is recorded like an authoritative
subsumer rather than routed through `interprete_subsumption_result`, so budget
retries recompute idempotently and no classifier propagation state is mutated.

Soundness/completeness: the extraction is branch-tag gated, so `s ⊑ c` holds in
every model of `s` — accepting it is sound, and no possible subsumer is dropped
(those still take the full probe). Default ON with `KM_HT_NO_DET_SUBSUMER=1` as a
disable hatch for a corpus A/B against the probe-every-pair path. Likely to help
the deep-hierarchy `∀ + ⊔` timeout family, where each non-deterministic subject
carries many deterministic supers that were being re-probed. See
[`docs/DETERMINISTIC-SUBSUMER-SHORTCUT.md`](docs/DETERMINISTIC-SUBSUMER-SHORTCUT.md).

Tests: `classifier/mod.rs::certain_subsumer_reads_recorded_deterministic_subsumer_set`
(certain subsumer accepted; not visible to `candidate_state`; directional;
self- and out-of-range pairs fail closed). No Lean re-certification: this is
bridge classification bookkeeping, not CB-calculus logic, and derives no new
subsumption a full probe would not have confirmed.

### Restore the additive production cardinality arm (recovers 7499 / 9540) (2026-07-16)

The 2026-07-15 "fence named HT specialists" change set the production portfolio
(`PRODUCTION_ALL`, `KM_MECHANISM=portfolio`) to `KM_HT_ONLY=certified`, which
`specialist_route_allows` narrowed to the Konclude bridge arm alone. That was
correct for policy-LEAF eligibility (the isolated `ht_card` specialist, where CB
never runs, is incomplete on ore_ont_10702 and must stay out of the learned
tree). But it also silenced the first-class cardinality arm as a CB-guarded
FALLBACK inside the production race, regressing ore_ont_7499 and 9540 back to
240 s timeouts. Those two had been recovered by the pre-fence default
(`KM_HT_CARD` on, job 48067625: 573 gold-MATCH) precisely because the card arm
runs under `race_cb_vs_ht` fallback mode, where CB is authoritative: the arm's
answer is taken ONLY when the certified CB engine times out, and the number
rules are sound, so it can only ever replace a CB timeout.

`specialist_route_allows(Some("certified"), ...)` now admits `card_candidate` in
addition to `bridge_candidate`. This is strictly the additive fallback arm, not
a policy leaf — `sriq_policy_eligible` still excludes `HtCard`, so the routing
tree cannot select the isolated card procedure. SHOQ and QO stay bridge-only
under certified: their incomplete onts (10702 / 15098) could otherwise emit a
wrong taxonomy on a CB timeout. The inverse+nominal onts on which the card route
is incomplete (10702) never become `card_candidate` because `cb_to_ht::convert`
refuses the card transform under inverse (no `card_defs` emitted), so this does
not expose that incompleteness. 15672 needs the SHOQ arm, which is entangled
with 10702's incompleteness, so it is left for a separate SHOQ-scoped change.

`KM_HT_BRIDGE_ONLY` was extended (via the new `bridge_only_worker` gate) so that
a certified worker carrying BOTH a bridge and a card arm no longer forces
bridge-only: a bridge defer now hands off to the card fallback instead of
exiting empty, matching the pre-fence single-worker behaviour. The
`card_candidate` gate is factored into `card_candidate_from` so the exact
production gate is exercised on a reduced cardinality probe. This changes only
procedure eligibility and worker composition, not any CB-calculus derivation, so
it requires no Lean re-certification. Unit tests assert the certified env bundle
keeps the card arm live, the `certified` admittance, the bridge/card hand-off,
and that a synthetic `≥2 R.C` restriction converts to a `card_def` and passes
the gate.

### Restore the validated DL-safe rule consistency precheck (2026-07-16)

The `ht_rules` procedure (named route, matrix row, and the automatic
semantic-fragment gate for rule-bearing input) lost its short-circuit on ORE
2669 and 15516: instead of the validated 0.17 s "inconsistent" verdict, both
drove a full engine run to the 240 s timeout. Root cause: the KPSet checkpoint
(`592462b`) threaded `Some(&input.rbox)` into `rules_consistency`'s
`cb_to_ht::convert` call while updating the signature. The rbox side channel
carries the source inverse-role records, and those arm the
`nominal+inverse(SHOI/SHOIQ)` classification fence, which cleared the
`__nom__` ABox seeds the consistency check exists to create. The rules
tableau then started with no roots, trivially answered "consistent", and the
rule-detected inconsistency fell through to the long CB path. Both ontologies
declare inverse roles, so the precheck never fired.

Two-part fix, both sound. First, `rules_consistency` passes `rbox = None`
again — the exact validated 2669/15516 configuration; inverse/subrole/
domain/range semantics still reach the tableau through the frontend's bridge
clauses inside the clause set, so a detected clash remains a real clash.
Second, the fence in `cb_to_ht::convert` no longer unseats nominal seeds when
`rules_active`: the fence protects classification consumers (the fast Ht has
no sound nominal+inverse completion), while the rule seeds' only consumer is
the consistency verdict, which short-circuits solely on a clash — every
tableau step is a sound consequence, so a clash is real regardless of the
fragment; a "consistent" verdict merely falls through to normal
classification. Rule-free ontologies are byte-identical (`rules_active`
requires actual rules), so the corpus blast radius is exactly the SWRL onts.

Validated on the workstation: 2669 and 15516 return `consistent=false` in
0.12–0.17 s / ~19 MB again through `--route ht_rules`, `auto`, and `manual`;
the synthetic consistent-rule control falls through and classifies its
taxonomy correctly. New tests: `cb_to_ht` unit tests (rule seeds survive an
inverse rbox and the production verdict detects the clash; the fence still
clears classification nominals without rules), a route-provenance test
(exactly `ht_rules` plus the composed portfolios keep `KM_NO_HT_RULES`
unset), and `engine/tests/rules_route.rs` end-to-end fixtures with inverse
roles (short-circuit only on inconsistency, taxonomy fall-through, automatic
route provenance). The `KM_RULES_CONSISTENCY` worker block is refactored into
`tableau::rules_consistency_verdict` so the tests exercise the production
entry without the env gate.

Rule-bearing ORE 10860 stays an honest decline, now in 0.01 s: it carries 17
`DLSafeRule` axioms and exactly 4 use SWRL built-ins (`BuiltInAtom` time/date
comparisons, with `DataPropertyAtom` operands) outside every supported rule
shape, matching the profile corpus record of 4 unsupported rule axioms. The
frontend's exact rule contract rejects the ontology
(`parsed 13 of 17`) rather than silently dropping rules, per the fail-closed
policy in docs/ROUTING.md; its gold remains unadjudicated
(docs/CONTESTED-GOLD.md: HermiT cannot parse it).

### Restore the proven KPSet bridge stack on the automatic route (2026-07-16)

The routing snapshot made `auto` the classify default whenever `KM_ROUTE` is
unset, with a bootstrap generated tree whose only leaf was `cb_plain16`. Route
normalization removes every routing key before installing the selected bundle,
so the deployed production environment (`KM_TRIGGER_ABSORB=1`, the 30 s /
0-retry bridge probe budgets, the 180 s saturation budget — exactly the
2026-07-13 ORE 3215 closure configuration) was silently erased before the
frontend ran. Without `KM_TRIGGER_ABSORB` at normalisation the frontend emits
no `source_axioms`, the source-TBox bridge candidate gate fails, and
classification degrades to the plain-CB fallback that times out on the
bridge-closed terminologies (541, 12653, 7914, 3215, 9663, 9724). The typed
`ht_bridge` and `production_all` routes themselves reproduce the closure
end-to-end (verified on a 3215-shaped SHI fixture: trigger absorption, the
saturation pre-pass, and both KPSet prepare/verify phases run, output equal to
CB); the break was confined to the default/auto path that the harness uses.

The bootstrap tree now selects `production_all` — the exact corpus-validated
production sweep configuration (574 ok / 508 exact Konclude matches, zero
gold-match regressions) — and `production_all{,8,1}` are policy-eligible for
the SRIQ core: `KM_HT_ONLY=certified` admits only the bridge's
complete-answer-or-defer path, the EL portfolio answers only on a passing
certificate, and the always-running CB engine keeps the CB-preference winner
rule, so the composition has a complete-procedure contract. The isolated
`ht_bridge` measurement row stays policy-ineligible (a defer under
`KM_MECHANISM=ht` has no in-process fallback). Focused tests pin the proven
closure environment to the production and bridge bundles
(`production_bundles_normalize_to_the_proven_3215_closure_environment`),
require the automatic SRIQ route to reach the bridge stack
(`automatic_sriq_routing_reaches_the_proven_bridge_stack`), and cover the
scheduler's immediate harvest of a finished bridge answer under trigger
absorption (`bridge_answers_are_harvested_immediately_under_trigger_absorption`,
a pure-function extraction of the race budget) alongside the existing 50,000
active-class synchronous-bridge thread reservation test.

### Root-context ordered resolution with refutation residue readout (2026-07-16, gated)

Direction A of docs/DISJUNCTION-SPLITTING.md, narrowed to the smallest sound
and complete step and implemented behind `KM_ROOT_ORDERED` (default OFF;
`1` = root contexts, `all` = every context). Same-term concept literals get a
total order (internal definers above named, iri tie-break), which restricts
Hyper to the ordering-maximal disjunct and tames the incomparable-disjunction
product closure that drives the live `∀ + ⊔` timeout family (CB-only members
10702, 15672, 6934, 9540). The known `KM_ORDERED_ALL` incompleteness — an
entailed named unit trapped non-maximal behind an unresolvable maximal
sibling — is repaired by reduction to the order-robust unsat readout: for
every named concept `B` a fresh inert complement guard `B ⊓ __notb__B ⊑ ⊥`
is injected, and every named concept occurring ordering-maximal in a query
root's worked-off heads that is not already a unit is decided by saturating
the `{A(x), NotB(x)}` context in the same engine and reading `⊥`. The
candidate set is provably complete (a refutation must fire the guard against
a NotB-free clause with `B(x)` maximal, which mirrors into `A`'s own
saturation). The nominal-enumeration shortcut is disabled under the ordered
modes (its ground-context unit readout is only validated in the default
regime). Focused synthetic tests cover the trap in both interning orders,
chained trapped supers, exclusive global disjunctions, unsat queries,
disjunction over a successor, refutation-negative candidates, and
subsumption-map equality with the default engine; the full lib suite passes
(1529/0). This CHANGES CALCULUS DERIVATIONS, so it stays gated until the
Lean obligations O1–O3 and a full corpus A/B are discharged — see
docs/ROOT-ORDERED-RESOLUTION.md.

### Separate provably positive ABoxes from TBox classification (2026-07-16)

The procedure matrix found assertion-heavy ORE 10697, 15725, and 15846 where
the exact nominal CB route reached its 190 second central cap. Direct tests of
the same calculus with per-function scheduling at 1, 8, and 16 threads also
timed out at 240 seconds on all three. This rules out a scheduler-only fix. KM
currently builds and saturates the complete ground context inside every query
engine.

Konclude instead separates ABox consistency precomputation from class
classification. Its `CTotallyPrecomputationThread` saturates individuals and an
all-assertion individual, accepts the result only when its direct and indirect
status is completed, non-clashed, and sufficient, and reuses the precomputed
state for classification. Official Konclude diagnostic job 48947466 confirms
this boundary: on 10697 and 15725, precomputation takes 1,211 ms and 540 ms,
while class classification takes only 3 ms and 2 ms. On 15846 the corresponding
times are 16,164 ms and 80 ms.

Profile schema 2 now records bottom-class and bottom-role occurrences and a
fail-closed `positive_abox_tbox_separable` certificate. The certificate accepts
only positive assertions with no negative constraint, number restriction,
nominal, universal role, rule, key, or datatype constraint. A one-element
all-positive interpretation proves consistency. Disjoint-union preservation
for nominal-free SRIQ without the universal role proves that such an ABox
cannot add a TBox subsumption. Certified inputs use the same independently
complete EL/CB decision tree as the TBox core; every other ABox remains on the
exact nominal calculus. This is a source-level proof gate, not empirical
routing. The checker uses an explicit safe-axiom whitelist: imports, unknown
axioms, and every functional-syntax axiom that the frontend could otherwise
skip fail closed.

The post-whitelist optimized `ws` suite passes 1,516 tests with 0 failures and
7 ignored. Default `auto` selects `cb_plain16` for 10697 and 15725. Their
canonical signatures match Konclude with zero differences in 0.9152 seconds at
161.57 MB and 0.7212 seconds at 123.62 MB, respectively. Default-auto
regressions 148, 178, and 11016 stay on the exact nominal gate and remain
gold-exact. Ontology 15846 is intentionally not certified because it contains
nominals, equality and inequality assertions, and disjointness. See
`docs/POSITIVE-ABOX-SEPARATION.md` for the contract and proof.

### Separate source entities from generated concepts (2026-07-16)

The first post-148 matrix audit found one real completeness family after
discarding four canonicalizer false positives. ORE 8864, 12009, and 6817 were
missing only rows whose source class local names begin with `__`, including
`__adipocyte_glucose_uptake`, `__SyndromeDeBuckley`, and
`__hydroxy_proline_MI_0149`. These are explicitly declared OWL classes. KM's
engine historically recognized generated concepts by string prefixes, so it
mistook those legal source classes for auxiliaries, omitted their query
contexts, and returned otherwise sound but incomplete classifications.

Sequoia represents source symbols and generated definers as different typed
symbols. KM now preserves the same distinction at its frontend boundary.
Registry-owned source names beginning with `Q_`, `__`, `_aux`, `aux_`, or
`def_` receive a collision-safe `km_src_` internal spelling. Generated symbols
are constructed after parsing and never pass through that registry. The
existing inverse IRI map restores the exact public IRI in the classification,
including when a real source name already uses the escaped spelling. The
superseded Python frontend mirrors the same encoding so it remains a valid
orchestration oracle.

Production `cb_plain16` on `ws` now matches frozen Konclude gold exactly for
8864 (6,094 pairs), 12009 (10,509), and 6817 (2,431), with no extra or missing
pairs and no unsatisfiability or consistency difference. The 148 nominal
closure and its 178/11016 regressions retain their exact signature hashes. The
release suite reports 1,515 passed, 0 failed, and 7 ignored. Portable Bullseye
binary `c229366fcc9efbfec729f5a7dcc1a5f1ef9b12fe41f433b67282930bf18a92f6`
repeats all six exact comparisons on an IBEX Intel Gold 6248 node in job
48946056. Full 592-ontology, 28-arm matrix job 48946164 uses only this binary
in 50 isolated shards. This changes frontend symbol encoding, not a CB
inference rule or the derived fixpoint, so it requires no Lean
re-certification.

### Exact nominal classification closes ore_ont_148 (2026-07-16)

The production `nominals` route now closes ore_ont_148 in 54.69 seconds at
3,029,400 KB on `ws`. Its canonical signature contains all 21,037 Konclude
pairs, zero extra and zero missing pairs, no unsatisfiable-class difference,
and the same consistency result. The signature SHA-256 is
`10ef79ea10318d5197169737fc59d7d5771162a452a2e4e1a74a7a0ca880d944`.
The route selects the winning schedule itself; the validation command did not
supply `KM_STATIC_SCHED`.

The exact failure localized to `Cryosphere`. Its universal `hasSubstance.Ice`
restriction meets `Hydrosphere ⊑ hasSubstance value Water`, making the
completed `Water` nominal label query-dependent. One incoming eight-premise
Pred clause had six exact providers per premise and repeatedly materialized
`6^8 = 1,679,616` Cartesian resolvents. A long-lived dynamic worker also mixed
several independently conditioned nominal tasks in one ground context. This
matches Konclude's reason for copying the consistency-test nominal label into
separate influenced saturation tasks.

KM now follows Sequoia's exact maximal-head predicate and term indexes and its
complete active redundancy semantics, represented as exact rarest-head
postings plus explicit todo checks. Pred computes the same strengthening
antichain incrementally after each left-deep join dimension. The equivalence is
algebraic: if partial `P` strengthens `Q`, then `P ∪ R` strengthens
`Q ∪ R` for every remaining completion `R`. The `nominals` route assigns
one fixed query slice per Engine, bounding influenced labels per ground
context; `KM_NOMINAL_DYNAMIC=1` retains the general scheduler for A/B tests.
All three changes preserve the inferred fixpoint and require no Lean
re-certification.

A separate certified optimization recognizes exact finite nominal
enumerations only when both union directions, singleton equalities, and ground
facts are present. It completes the ground sameAs/type fixpoint and intersects
the enumerated labels, matching Konclude's completed nominal-label reuse. This
keeps ore_ont_11016 exact at 265/265 in 0.74 seconds and ore_ont_178 exact at
56/56 in 0.23 seconds; it is inert on ore_ont_148, which has no
`ObjectOneOf`. The release suite reports 1,513 passed, 0 failed, and 7 ignored.
The first portable binary
`bf2875c9c234017a47881dc9b25086c8fdf6c2a673a869fb0ebbb48b142691f8`
passes the IBEX exact-signature smoke in job 48943813: 148 takes 53.7969 seconds
at 2,985.21 MB, 178 takes 0.2687 seconds at 40.94 MB, and 11016 takes 0.5875
seconds at 190.62 MB. Matrix job 48943875 was cancelled after its early audit
exposed the source/generated symbol collision documented above. Corrected
binary `c229366f…` repeats the three exact signatures in IBEX job 48946056;
148 takes 53.3149 seconds at 2,956.60 MB. Closure must not be confused with the
outstanding greater-than-20-percent performance gap to Konclude. See
`docs/SOLVE-148.md`.

### Fence named HT specialists from the incomplete general racer (2026-07-15)

The procedure-matrix audit found that `ht_qo`, `ht_shoq`, `ht_card`, and
`ht_bridge` enabled their named specialist but silently fell through to the
unrestricted general HT racer when the specialist's structural candidate was
absent. General HT is a useful explicit measurement arm, but it is known
incomplete on part of ALC+disjunction and is excluded from policy learning.
Allowing the same algorithm under a policy-eligible specialist name could make
a source-profile tree generalize an empirically exact row into an incomplete
classification.

The audit also rejected empirical success as a completeness certificate. QO
race is incomplete on 15098, 7216, and 7901; the SHOQ and first-class
cardinality routes are incomplete on 10702; and the historical tableau has no
full-fragment completeness contract. Those procedures remain benchmark and
manual options, but they cannot become learned-policy leaves.

Every policy-eligible named bundle now starts with `KM_HT_ONLY=certified`, which
admits only the Konclude completion bridge's complete-answer-or-defer path.
Named specialists narrow execution to
`KM_HT_ONLY=qo|shoq|card|bridge`; `spawn_ht` returns to certified CB when the
requested candidate is absent. A bridge-only worker also exits on bridge defer
instead of falling through to the legacy tableau, even when the input is
otherwise legacy-HT routable. The unrestricted measurement route explicitly
sets `KM_HT_ONLY=general`, and every individual option remains available in
manual mode. Unit tests cover every discriminator and the route bundles.
This changes only safe procedure eligibility, not any inference rule, so it
requires no Lean re-certification.

### Make the historical tableau procedure measurable again (2026-07-15)

The all-procedure audit found that `KM_TAB_RACE=1` no longer reached the
legacy label-caching tableau on ordinary non-giant inputs. The later certified
EL portfolio wrapped the entire CB stack, while the tableau is composed only
inside that stack. Explicit tableau selection now suppresses that outer EL
portfolio, and the named `tab_race` bundle supplies `KM_TAB_FEAT=1` and disables
the unrelated outer HT racer. A unit test fixes this precedence boundary.

An isolated 9635 probe then established a second, intentional boundary. The
modern converter rejects the input before spawning a worker because it combines
inverse roles and number restrictions, producing the explicit
`inverse+number(SHIQ)` soundness fence. This supersedes the old 9635 legacy-race
claim; the newer certified cardinality and Konclude-bridge paths own SHIQ. An
opt-in `KM_TAB_DUMP_TIN` plus `KM_TAB_TRACE` diagnostic now records the exact
pre-fence tableau input and reasons without changing routing. On the current
in-fragment witness 6246, the named route and its explicit option bundle both
return the complete 322-pair gold signature in 30.95–31.07 seconds on IBEX job
48889958. These changes only alter procedure composition and diagnostics, not
any calculus derivation, so they require no Lean re-certification.

### Restore source-TBox bridge routing for complex domains/ranges (2026-07-15)

The new all-procedure routing matrix exposed that `ore_ont_541` timed out in
every triggered-bridge arm even though the Konclude bridge kernel still
classified its exact input immediately. The failure was at the procedure gate.
Exact source-RBox provenance added `complex-domain` and `complex-range` fences
for the legacy clause-reconstructed tableau. `spawn_ht` reused those fences for
the source-terminology bridge and declined to spawn it.

The bridge gate now accepts those two fences only when triggered absorption
carried a nonempty normalized source TBox and source-TBox mode is enabled. In
that case the bridge builds Konclude's native domain/range concepts directly;
without source provenance the same inputs remain fenced. Other fence reasons,
including unsupported RBox constructs, remain rejected. The actual production
race again classifies 541 in 0.25 seconds at 53 MB and 12653 in 0.15 seconds at
18 MB on `ws`. A focused test proves the source-only fence distinction. This
changes orchestration eligibility, not CB-calculus derivations, so it requires
no Lean re-certification.

### Saturation-aware cardinality successors close ore_ont_14817 (2026-07-15)

`ore_ont_14817` now completes through production `km classify` and matches
Konclude exactly: 1,184,692 subsumptions on both sides, zero extra, zero
missing, no unsatisfiable-class difference, and the same consistency result.
The final Rust 1.85 Bullseye binary has SHA-256
`c7c3eefe49ac95a7feaa7c1b70ada2ae65b820097cbe0456b0ab4be82c61ba07`.
IBEX production-sweep job 48853569 task 518 finished in 56 seconds at
3,365,116 KB. An independently traced full run matched in 195.16 seconds at
4,234,340 KB.

The fixed 9724 binary saturated 48,642 of 58,364 active subjects but timed out
on the 9,722-subject completion residue. Exact ports of Konclude's live
satisfiable-expander cache, 80-rule task boundary, cache commits, retired-pool
release, pointer-like label signatures, and KPSet touched-candidate ordering
made the tail measurable. They did not close it. Subject 85031,
`UBERON_0014672`, still produced 72,670 disjunction replacements in 51 seconds
and deferred.

A trusted Konclude trace, built by relinking the native IBEX objects and
recompiling only the instrumented completion object, handled that subject in
125 ms. Konclude saturation-expanded its first six root successors as three
cardinality-created pairs. KM created the corresponding successors 1001
through 1006 without saturation expansion and began its nine expansion events
at successor 1007. Queue and label tracing independently showed that the
subsequent repeated work was real restored-branch exploration, not duplicate
insertion or accidental requeueing.

The source divergence was exact. Konclude's `applyATLEASTRule` creates an
`ATLEAST` dependency and calls the full `createDistinctSuccessorIndividuals`
path. Production Rust instead called the reduced
`ht_create_distinct_successors` helper, bypassing saturation replay and cache
establishment for every `≥ n R.C` successor. Rust already contained the full
constructor in `completion/u35.rs`; `completion/u08.rs::apply_atleast_rule` now
uses it with the complete signed indirect-super-role list, dependency, pending
clash propagation, low-level nominal handling, and final successor queueing.

The repaired subject expands the missing six successors and records only 300
disjunction replacements over its complete 14.66-second run. A permanent
production-path test constructs `≥2 R.C`, gives `C` a completed saturation
label containing an additional `D`, and proves that both distinct successors
receive explicit `C` and saturation-only `D`. The release suite passes 1,480
tests with 0 failed and 7 ignored.

Full 592-ontology IBEX job 48853569 used the same final binary for every task.
It reports 575 completed, 17 timeout, and 515 exact Konclude matches, compared
with 574, 18, and 514 in the 9724 baseline. The only changed ontology is
14817, from timeout to exact. No previously exact ontology or disagreement
count regressed. The complete C++ correspondence and reproduction record are
in `docs/SOLVE-14817.md` and
`results/benchmarks/2026-07-14-14817-closure/`. These changes affect the
Konclude-compatible completion implementation and cache lifecycle, not the CB
calculus or its fixpoint, so they do not require Lean re-certification.

### Konclude intrusive free-list representation closes ore_ont_9724 (2026-07-14)

`ore_ont_9724` now completes through production `km classify` and matches
Konclude exactly: 457,090 canonical non-self subsumptions on both sides, zero
extra, zero missing, and the same consistency and unsatisfiable-class results.
The final Rust 1.85 Bullseye binary has SHA-256
`8071a4d0d7b35476f8c4d65a749e8fef71279e23dedd1ade4aba405f327078f9`.
IBEX production job 48798145 finished in 24.72 seconds at 8,091,788 KB. Its
independent task in full-sweep job 48799766 matched again in 23 seconds at
8,092,216 KB.

The preceding result was sound but partial, with 3,325 missing pairs at the
fixed saturation budget. A 1,200-second exact-input run recovered only one
pair and reached 24,555,236 KB. It never reached completion-side ATMOST
merging, which disproved the plan-start cardinality hypothesis. Instrumented
Konclude with one worker finished in 10.46 seconds, constructed 33,422
saturation items against KM's 33,678 seeds, and performed 6,853,425
concept-add attempts. The close input shape plus single-worker completion
localized the gap to KM's saturation implementation cost.

An initial exact alignment replaced owned implication-trigger suffixes with
non-owning operand cursors, eliminated persistent allocation for Konclude's
stack-local initial descriptor, used pointer-like integer hashing for role ids,
consolidated backward-role bucket mutation, and changed temporary propagation
chains to constant-time LIFO stacks. That candidate reduced peak memory but
still ended with the same 3,325 missing pairs.

Four live worker samples at 30, 90, 160, and 220 seconds then showed the same
stack: `memcpy` under `release_role_saturation_process_linker`, called from
`process_successor_functional_concepts_extensions`. Konclude's
`CProcessingDataBox.cpp:1849-1869` maintains
`mRemRoleSatProcessLinker` as an intrusive free list. Release prepends a linker
to the head, and acquire removes that head, both in constant time and LIFO
order. KM's collapsed `Vec` stored the head at index zero and implemented the
same logical order with `insert(0)` and `remove(0)`, shifting the entire growing
list on every operation.

Collapsed allocation free lists now store their logical head at the Vec tail.
Konclude's prepend/head-pop operations become Rust `push`/`pop`, preserving the
exact reuse order in O(1). Diagnostic getters reverse the internal vector to
retain the C++ head-to-tail view. The same representation is used for adjacent
concept, status-update, and individual-node `mRemaining*` free lists with the
same Konclude constructor pattern. Ordinary live traversed chains keep their
existing layout. The exact normalized input changes from 3,325 missing after
240 seconds to a complete match in 32.15 seconds.

Release validation is 1,475 passed, 0 failed, and 7 ignored. IBEX array job
48799766 attempted all 592 ORE ontologies at 240 seconds and 20 GB each. It
reports 574 completed, 18 timeout, and 514 exact Konclude matches, up from 511.
No prior exact ontology regressed and no disagreement count increased. Exactly
three results changed, all from incomplete to exact: 1016 recovers 2,510
missing pairs, 11623 recovers 3,423, and 9724 recovers 3,325.

The full causal record and reproduction artifacts are in
`docs/SOLVE-7914-9663-9724.md` and
`results/benchmarks/2026-07-14-9724-closure/`. These are fixpoint-preserving
storage, cursor, hashing, and lookup changes inside the Konclude-compatible
hypertableau port. They do not alter the CB calculus or require Lean
re-certification.

### Native RBox links and role-specific saturation successors close ore_ont_9663 (2026-07-14)

`ore_ont_9663` now completes through production `km classify` and matches
Konclude exactly: 725,040 non-self subsumptions on both sides, zero extra, zero
missing, and the same consistency and unsatisfiable-class results. The
promoted Rust 1.85 Bullseye binary has SHA-256
`dbc35ea3f19c5de9ef447ce274edeb69aeacd91867f3e4d51eaf879b6533e825`.
IBEX gate job 48797088 task 0 finished in 52.75 seconds at 3,189,032 KB. The
independent 9663 task in full-sweep job 48797094 matched again in 47 seconds at
3,147,948 KB.

The baseline was sound but incomplete: 685,932 pairs, zero extra, and 39,108
missing. Of those, 39,087 were 13,029 subjects each missing
`BFO_0000004`, `BFO_0000002`, and `BFO_0000001`. The first missing boundary
was the source RBox. Konclude stores object-property domains and ranges
directly on `CRole`, while KM's source-TBox bridge discarded their normalized
clause copies without constructing the native links. `TInput` now carries
explicit `role_domains` and `role_ranges` provenance from the frontend. Source
mode installs exactly those pairs on the role and inverse role, then suppresses
the concept-bearing clausal copies. It does not infer RBox provenance from a
guarded clause shape, because ordinary class-expression clausification can
produce the same shape. This first causal port reduced the miss from 39,108 to
633 pairs.

The residual witness combines `A ⊑ ∃r.B`, `B ⊑ ∃s.C`,
`r∘s ⊑ t`, and `Domain(t,D)`. KM's role-chain automaton was structurally
correct, but saturation reused the ordinary filler item. That node had already
initialized without role `s`, so it never loaded the generated range
propagation that carries `D` back to `A`.

The decisive change ports
`CTotallyPrecomputationThread.cpp:2057-2074` and
`CTotallyOntologyPrecomputationItem.cpp:731-739`. The seed builder now applies
Konclude's `hasRoleRanges` test over signed indirect super roles. When it holds,
KM interns a separate saturation item keyed by `(role, filler, polarity)`, uses
that item during dependency ordering, stores it in the restriction's
existential-successor reference, and initializes both ontology-side and
process-side items with the role. `createSuccessorForConcept` then reads the
same existential-specific item before its ordinary filler fallback. The
ordinary `(filler, polarity)` path remains unchanged for roles without ranges.
An adjacent exact port now also reports valid named concepts on intermediate
saturation substitute nodes; its isolated candidate did not alter 9663.

The final saturation phase answers 385 unsatisfiable and 57,385 satisfiable
subjects directly and sends 422 insufficient subjects to completion, with no
defer. Konclude reported 423 insufficient nodes, which independently confirms
that the repaired boundary is the one exercised by the ontology. Release
validation is 1,474 passed, 0 failed, and 7 ignored.

IBEX array job 48797094 attempted all 592 ORE ontologies and reports 574 ok,
18 timeout, and 511 exact Konclude matches, up from 508 exact matches in the
3215 baseline. No previously exact ontology regressed. Ontologies 8730, 11978,
and 9663 become exact, while 11745 improves from 15,350 extra and 1,213 missing
to one extra and zero missing. The already-open 9724 remains sound but partial:
its fixed-budget result moves from 3,140 to 3,325 missing pairs because the
exact port constructs 7,714 additional role-specific items generated by role
automata. Both variants stop at the 180-second outer-queue cap; instrumented
Konclude completes that work in 9.84 seconds. This records a remaining 9724
performance problem, not a false inference or regression of a solved ontology.

The detailed causal record and reproduction artifacts are in
`docs/SOLVE-7914-9663-9724.md` and
`results/benchmarks/2026-07-14-9663-closure/`. These changes construct the
Konclude-compatible terminology and saturation inputs. They do not change the
CB calculus or its derived clause set, so they do not require Lean
re-certification.

### Konclude KPSet phase barrier closes ore_ont_3215 (2026-07-13)

`ore_ont_3215` now completes through production `km classify` and matches
Konclude exactly: 3,923,171 pairs on both sides, zero extra, zero missing, no
unsatisfiable-class difference, and the same consistency result. Final IBEX
smoke job 48790271 finished in 129 seconds at 5,351,252 KB. Its independent
task in full-sweep job 48790295 matched again in 120 seconds at 5,357,524 KB.

The first exact KM/Konclude divergence was terminology shape. KM treated every
frontend definer as an active class and attached 18,323 implications to common
condition `C047449`; its saturation label grew to approximately 18,000 concepts,
while Konclude's matching label had 3. The bridge now follows Konclude's active
class set and source terminology representation, including the exact binary
trigger absorber mechanics: over-use complexity penalty, cached trigger-pair
reuse, decreasing complexity/address order, reusable left-deep implication
chains, and rounded-average disjunctive trigger complexity. Common-disjunct
extraction now uses reusable dense signed-concept sets instead of cloning large
visited sets.

After that repair, saturation finished in about 31 seconds and already held the
positive taxonomy, but KM still timed out on redundant classification work.
Instrumented Konclude gave the decisive counts: 54,974 class items, 36,651
directly derived satisfiability results, 18,323 completion satisfiability jobs,
18,323 callbacks, and zero calculated pairwise subsumption tests. Source
inspection localized the difference to the all-satisfiability-jobs barrier in
`COptimizedKPSetClassSubsumptionClassifierThread::createNextSubsumtionTest`.
Konclude waits for every model callback, builds an `owl:Thing`-rooted sparse
propagation graph, compares all completed child/parent possible maps, and only
then allows pair scheduling. KM had ported the local message handlers but
interleaved each subject model with pair tests while the propagation graph was
still empty.

The synchronous classifier now has the same two phases. Prepare runs every
residue model and delivers its deterministic, possible-subsumer, and
pseudo-model messages. A single global barrier then builds the propagation
graph and recursively invalidates parent candidates absent from completed child
maps. Verify examines only candidates that remain unknown. On 3215 this
propagates 202,002 false candidates and schedules zero pair jobs.

Supporting hot-path changes retain the same saturation fixpoint: integer-keyed
label hashing, a pre-allocation exact-duplicate descriptor check that preserves
the opposite-polarity clash path, an O(1) LIFO process-linker free list, and
cached diagnostic gates. The production race also now limits the speculative
CB fallback to one thread only for faithful synchronous bridges with at least
50,000 active classes. A controlled IBEX run showed the reason: the exact bridge
finished in 137 seconds with one CB competitor but exceeded 240 seconds when
the fallback occupied 15 cores. Smaller bridge races and all winner/fallback
semantics remain unchanged.

Release validation is 1,468 passed, 0 failed, 7 ignored. The final 592-ontology
IBEX sweep reports 574 ok / 18 timeout and 508 exact matches, compared with 569
/ 23 and 499 exact matches in the preceding feature sweep. No gold-matching
ontology regressed. In addition to 3215, 11315, 12414, 4054, 4755, 7127, 7581,
8068, and 8864 become exact matches. The detailed causal record and
machine-readable aggregate are in `docs/SOLVE-3215.md` and
`results/benchmarks/2026-07-13-3215-closure/`.

Controlled IBEX job 48790909 reran the nine changed correctness cases with the
preceding and final binaries under identical flags. All nine binary pairs
completed, with eight exact-match improvements, one reduced disagreement, and
zero exact-match regressions. This confirms the correctness changes separately
from full-sweep node timing.

These changes do not alter the CB calculus or its derived clause set, so they
do not require Lean re-certification. They change faithful terminology
construction, completion-classifier bookkeeping, fixpoint-preserving storage,
and race scheduling outside the Lean-certified core.

### Konclude equivalent-non-candidate hand-off closes the 5303 regression (2026-07-13)

The first 592-ontology IBEX sweep of the 7914 feature stack exposed one real
same-configuration regression: `ore_ont_5303` lost exactly
`CarbonHydrogenSubstructure ⊑ Hydrocarbon`. A controlled old-binary versus
candidate-binary run reproduced `match → incomplete(1)`. The entailment follows
from the named molecular-group hierarchy, the carbon and hydrogen component
existentials, `hasComponentPart ⊑ hasProperPart`, and the `Hydrocarbon`
equivalent definition.

The completion model was not incomplete. A direct pair test returned true, but
the nondeterministic root read-off did not contain `Hydrocarbon`. Konclude does
not restrict possible subsumers to that root label. Its binary absorber keeps
non-absorbed equivalent definitions available through the TBox
`mEquivConNonCandidateSet`; its satisfiability analyser filters that live set and
emits `CClassificationInitializePossibleClassSubsumptionMessageData`; the KPSet
classifier installs and schedules the surviving pairs.

KM had already ported each downstream data structure and message handler, but
the production bridge broke both hand-offs. It retained the three source
definitions (`eq=0/3`, including `Hydrocarbon`) as `CCEQ` without registering
them, then invoked the older analyser wrapper with an empty local map. The
targeted port now:

1. takes Konclude's non-candidate branch for a source `CCEQ` that cannot be
   fully absorbed (the optional partial-equivalence candidate optimization is
   not materialized by this bridge);
2. calls the live-ontology equivalent-non-candidate analyser wrapper; and
3. refreshes the synchronous subject candidate list from the delivered KPSet
   possible map before pair verification.

The real 5303 production trace now shows subject 7 receiving the initialization
message, scheduling `CarbonHydrogenSubstructure v Hydrocarbon`, and confirming
the pair true. `production_has=true` while the deliberately weaker raw read-off
remains false, which isolates the repair to Konclude's classification pipeline.
The environment-independent regression
`source_absorber_registers_unabsorbed_equivalent_non_candidate` covers the
source-preprocessing invariant. This is classification bookkeeping, not a
change to the CB calculus, so no Lean re-certification is required.

Final IBEX job 48737778 attempted all 592 ontologies: 569 ok, 23 timeout, with
499 exact Konclude matches. Relative to the immediately preceding
feature-enabled sweep, 5303 is the only signature change and improves from one
missing pair to exact. The 18-ontology same-flags panel reports zero
old-versus-final changes. A one-run 9663 timing difference did not reproduce:
the pre-fix feature binary and final binary both timed out at a 300-second
diagnostic cap with nearly identical memory.

### ore_ont_7914 closed by exact Konclude descriptor-chain port (2026-07-13)

`ore_ont_7914` now completes and matches Konclude exactly. The full run checks
all 93 completion residues, returns 141,517 subsumptions against the same
141,517 in gold, and has 0 extra, 0 missing, no unsatisfiable-class difference,
and no consistency mismatch. Slurm job 7936 finished in 2:30.56 at 18,882,684
KB. Targeted jobs 7934 and 7935 separately close the two prior false-positive
families. Final release validation on `ws`: 1,460 passed, 0 failed, 7 ignored.

The OR planning, OR-only dependency, and satisfiable-cache ports first changed
7914 from timeout to a terminating but unsound result with 29 extra
subsumptions. Cache tracing then found a precise contradiction: KM classified
branch-derived CCAND concept 45405 as nondeterministic, but replayed it from the
associated expansion cache as deterministic. Instrumented Konclude stored only
the corresponding branch-tag-1 descriptors as nondeterministic.

The final cause was a missing line in the Rust port of
`CReapplyConceptLabelSet::insertConceptGetClash`. Konclude prepends every new
descriptor with
`mConceptDesLinker = conceptDescriptor->append(mConceptDesLinker)`; KM replaced
the label head without linking the new descriptor to the old head. The severed
newest-first chain made the faithfully ported cache partition fallback wrap to
the head and duplicate a nondeterministic descriptor into the deterministic
suffix. `completion/u36.rs` now sets the new descriptor's `next` field to the
previous head before insertion. This is the exact C++ invariant, with no
ontology or concept conditional. The associated-cache allowance also now
matches Konclude's constructor default of one nondeterministic expansion.

Permanent tests cover production descriptor insertion, nondeterministic cache
prefix/suffix splitting, OR-only dependencies, and branch-open model read-off.
The full causal record, traces, source references, and job table are in
`docs/SOLVE-7914-9663-9724.md` and
`results/benchmarks/2026-07-13-7914-closure/`. Final IBEX job 48737778 ran a
Bullseye-linked binary over all 592 ORE pool ontologies at 240 seconds and 20
GB each. The final binary matched 7914 in its 78-second smoke task and in the
full sweep. No gold-matching ontology regressed in the corpus run, and the
same-flags controlled panel found no old-versus-final change.

### Source-terminology bridge solves 541 and 12653 in production (<1 s, 2026-07-10)

The disjunction-family blocker was not another completion-rule gap. Konclude
absorbs the normalized ontology concept graph before clausification, while KM's
bridge reconstructed that graph but still presented every generated definer and
recognition clause as an independent GCI. On the two target ontologies this was
the difference between Konclude processing 23/10 residual GCIs and KM processing
647/501 HT clauses.

The frontend now carries an env-gated normalized source-TBox side channel under
`KM_TRIGGER_ABSORB`. The bridge ports the relevant
`CConcreteOntologyUpdateBuilder` and
`CTriggeredImplicationBinaryAbsorberPreProcess` behavior:

- named-left inclusions become direct `CCSUB` unfoldings;
- pristine equivalent definitions use `CCEQ`, with fully triggerable
  definitions converted to `CCSUB` plus a reverse binary implication;
- property domains/ranges become role links rather than GCIs;
- only structural-left residuals reach full/partial binary GCI absorption.

The resulting preprocessing counters match Konclude: 541 has equivalence
absorption 1/2 and 22 absorbed residual GCIs (23 total before range movement);
12653 has 1/1 and 9 absorbed residual GCIs (10 total). The remaining search
correctness issue was sibling isolation: PathOfLength4 was falsely UNSAT under
the old mutable in-process OR stack, but SAT under complete branch-epoch COW,
matching Konclude's one-calculation-task-per-alternative behavior. COW is now
the trigger-absorption default. Saturation runs in an independent task unless
explicit satcache coupling is requested, and classification seeds its known
subsumers from the deterministic source `CCSUB` closure before verifying only
the residual candidates. The old reversed-disjunct second-model heuristic is
not used for source terminology.

`KM_TRIGGER_ABSORB=1` now enables the certified bridge racer and harvests its
sound+complete answer immediately (or receives no answer on defer). Release
measurements on `ws`, through `km classify`:

| Ontology | Wall | Peak RSS | Gold comparison |
|---|---:|---:|---|
| ore_ont_541 | 0.86 s | 428 MB | 164/164 local-name pairs, 0 missing, 0 spurious |
| ore_ont_12653 | 0.08 s | 9 MB | 10/10 pairs, 0 missing, 0 spurious |

541 emits 166 full-IRI pairs because it correctly distinguishes two different
classes both locally named `ProcessQuality`; projection to the ORE gold's local
names gives the exact 164-pair set. Default frontend JSON remains byte-identical
with the flag off. Validation: 1433 passed, 0 failed, 7 ignored.

### Saturation-first probe answering, waves 1-3 (`18c9a46` .. `c116a9c`, 2026-07-09/10)

The confirmed lever for the disjunction/cardinality timeout family (541, 12653,
...): Konclude decides ~95% of subsumption tests by its approximation
saturation before any tableau search. The 12 ported saturation units are now
WIRED in front of the bridge's completion probes, opt-in `KM_HT_SATURATION=1`
inside the `KM_HT_BRIDGE` arm (`18c9a46`): production config, per-
(concept,polarity) seeds, budgeted run (`KM_HT_SATURATION_BUDGET_S`, discard
on overrun), and `CPrecomputedSaturationSubsumerExtractor`-style consumption
(CLASHED = unsat-certain; completed and not INSUFFICIENT = sat-certain with
the exact subsumer row; residue unchanged to the probes). Five port bugs were
fixed on the way in, plus a default-path root-top fix (bridge probe roots were
created without TOP, silently weakening bottom-rule clash detection).

Wave 1 (`8481c9b` + `76cc6e0`): the precise ATMOST criticality test (collect +
simple/detailed mergeability + ancestor INSUFFICIENT marking replaces the
node-poisoning substitute) and a critical-queue misrouting fix. The s03
file-local CCT_DISJUNCTION/EQCANDIDATE tags were 4/5 but Konclude's enum is
2/3, so every OR critical was routed into the always-defer VALUE stub queue
and the precise OR test never ran. Found via per-type SAT-STATS counters.
After both fixes the family criticals are decided by the real tests and are
genuinely critical: the criticality-test path is exhausted as a lever.

Wave 2 (`1b57b9d` + `bf282e8`): the saturation-node coupling into the
completion probes, Konclude's production completion profile (expand created
successors from saturated labels, caching-blocking from saturation, and the
generating-existential absorption that terminates tree growth at cached
nodes). Saturation runs on the probe env; `reset_probe_env` carries the ~43
saturation arenas across probe resets (`adopt_saturation_state_from`).
Opt-in `KM_HT_SATCACHE=1` on top of `KM_HT_SATURATION=1`: measured on 12653,
coupled probes poison-defer at subject 1 vs 14 plain, because without the
extension-resolving refinement the replayed labels under-approximate
forall-restricted successors and caching fails to establish exactly where it
matters. Becomes profitable once `getSaturationResolvedIndividualNodeExtension`
is ported.

Wave 3 (`c116a9c`): the successor-EXTENSION machinery's wrong clashes (541
ext-ON: 11-13 satisfiable classes answered UNSAT-certain, nondeterministic)
ROOT-CAUSED via a 13-axiom ddmin reproducer and fixed. The watch-side
implication trigger check (`insert_concept_reapplication_return_triggered`)
faithfully ported the C++ positive-presence-only test, which is safe in
Konclude because absorption only builds positive-presence triggers, but the
bridge's clause encoding also emits negative-presence triggers; a label
carrying +C then satisfied a want-not-C trigger and a contrapositive
implication chain manufactured a clash on resolved extension nodes. Fix:
thread the wanted presence polarity (the inverse of the stored linker
negation, matching the already-polarity-aware insert-side reapply check).
Validation: reproducer 0/20 wrong (was 8/8); 541 extensions-ON three runs 0
wrong and 6-9 of 59 family subjects answered SAT-certain, the first sound
nonzero saturation coverage on the family; suite 1424/1424. `KM_HT_SAT_EXT`
stays opt-in: the extension fixpoint costs ~40s on 541 (vs 0.4s off) with
run-to-run coverage variance (HashMap-ordered succ-extension maps vs
Konclude's sorted CPROCESSMAP). Env-gated diagnostics kept:
`KM_SAT_CLASH_TRACE` (all CLASHED-set sites, indirect propagation edges,
implication executions), `KM_SAT_ADD_TRACE=<concept>` (backtrace on watched
adds), extended `KM_SAT_DEBUG` dumps (subject/name/concept tables).

Also closed: the suspected "plain bridge no longer closes 12653" regression is
NOT a regression. Bisect (1c931e7 / 18c9a46 / 8481c9b / HEAD) shows the
permanent poison-defer at every point; the recorded 10-20s plain closes date
from before `7a01372` restored the complete-or-defer contract (unrestored
advances poison SAT verdicts by design), and the 17s figures were COW+DDB
probe-harness measurements. The production baseline (bridge off) never
regressed.

### Unsat-cache learning: functional, zero reuse on the family (`1fc2618`, `9c03476`, `1c931e7`)

Konclude's nogood store (occurrence unsatisfiable cache) wired live into the
bridge: handler install, carry across probe resets, read probes at Konclude's
rule points, write counters. Two bugs made it real: bridged concepts carried
no TERMINOLOGY so the u22 validity guard rejected every line (fix: terminology
stamp sweep in bridge_tinput), and the write-slot ring had ONE slot so the
first write deadlocked the C++ concurrent-reader wait protocol in-process
(gdb-proven; Konclude sizes workers+2; fix: ring of 3 plus bounded rescan that
skips the write instead of hanging). Post-fix verdict: overhead ~zero (12653:
17.2s vs 17.0s in the COW+DDB probe harness) but 0 read hits on 12653/541 —
the family's nogood lines carry seed and branch-specific atoms and never recur
as a label subset, so this mechanism cannot prune the family (valid negative;
Konclude's family speed is saturation + absorption, not its unsat cache).
`KM_HT_UNSATCACHE` stays opt-in. Also in this arc: Arc-COW extended to the
remaining map-bearing node satellites (role_succ / distinct / succ_role
hashes).

### Bridge correctness campaign + production wiring (2026-07-06 .. 07-08)

The bridge went from "solves 12653 in a harness" to a production-wired,
complete-or-defer arm of `km classify`:

- **Production route + env reuse** (`ca772f1`, `067aaa4`): read-off soundness
  gate, one bridged env per classification with per-probe resets
  (byte-identical A/B vs fresh envs), universe filter, per-subject defer.
- **COW branch epochs** (`d5603a0`, `7549697`, `0c5848f`): complete
  per-alternative state restore via epoch journal + arena watermarks; 541
  probes collapse 1M+ chronological backtracks to 435; later localized to
  per-node Arc-COW label sets + processing queues (O(1) journal save, deep
  copy on write = Konclude's task-fork shape). Decisive measurement: the 541
  residual is SEARCH VOLUME, not restore cost.
- **DDB (dependency-directed backjumping)** made trustworthy: taint-loss root
  cause (`2a869e8` DetLink back-edges), wrong root-cancels closed by trigger
  deps (`93e62e4`), and the u29 wrong-UNSAT root-caused to leftover poisoning
  and gated on `unrestored_advance_count == 0` (`7c521cb`, found by ddmin
  264 -> 5 axioms).
- **Soundness fixes**: at-most polarity + nondeterministic merge branching +
  choose rule (`1497954`), ALL-rule dependency threading (541 spurious
  unsatisfiability, `a4a3ae6`), phantom card-defs delivered absorption-only
  (`84e38bf`, closed the whole COW oracle-anomaly family), read-off search
  bounded by the probe budget (`42a8b74`, `1d188d6`).
- **Complete-or-defer restored** (`7a01372`): unrestored advances phantomize
  existential successors, so the poison now defers SAT verdicts instead of
  trusting them. This is why 12653's plain-bridge close from the `067aaa4` era
  now defers by design.
- **At-most resume port** (`371f38f`, `KM_HT_ATMOST_REST`): Konclude's
  branchingMergingProcRest state machine (incremental link scan via edge
  watermark, persistent candidate lists, distinct-clique init clash).
- **Panel verdict** (`6ac4a31`, results/benchmarks/2026-07-08-bridge-panel/):
  KM_HT_BRIDGE=1 flips exactly one ontology ok->timeout and closes nothing,
  so the bridge arm stays OFF in production. Baseline 576/584 ok; km beats
  Konclude on BOTH medians (0.21s/33MB vs 0.25s/135MB), faster AND lighter on
  356/576.

### Orchestration speed wins: +55 beat-Konclude goal-wins (2026-07-07)

- **In-process CB engine** for small non-EL ontologies (`8847b85`, gated on
  no-internal-definer-disjunction `b2f58fd`): +25 wins (IBEX 48105343 era
  snapshots).
- **Frontend meta/clauses parsed with `from_slice` instead of `from_reader`**
  (`2b8f224`): serde's reader path was the bottleneck; ore_ont_10073 frontend
  19s -> 5s; +30 wins.
- **Blank-node meta filter** (`14af873`): `_:genid` nodes excluded from
  named/iri_map; WIN 272 -> 284, solved 576 held.

### konclude_ht bridge solves ore_ont_12653 sound+complete in 1.0 s (`d64e78b`)

ore_ont_12653 (production 240 s timeout, disjunction + qualified-cardinality
family) classifies missing=0 spurious=0 via the ported Konclude algorithm.
Three coverage ports (domain/range at link install, inverse-role hierarchy on
concrete inverse-role objects with both-polarity closure, first-class
qualified `≥n/≤n` from `card_defs`) plus a pairwise `bridged_unsat` fallback
for nondeterministic subjects. Validation: konclude_ht suite 1208/1208;
ore_ont_1016 read-off regression identical (32712/32739, spurious=0).
Instrumented diagnosis of the rest of the family: ore_ont_541 is pure
chronological-backtrack thrashing (nodes=4 flat, ~2^56 branch space) and needs
the u29 dependency-directed-backjumping port; ore_ont_7914 is model explosion
(46k nodes) and needs blocking/lazy-∀. Full recipes:
`docs/SOLVED-ONTOLOGIES.md`.

Follow-up (same day): model read-off soundness gate. `or_backtrack_count == 0`
is NOT a determinism witness — a drive can open OR branch points and commit to
first disjuncts without clashing, polluting the root label (86 spurious
subsumptions measured on ore_ont_3215). Read-off is authoritative only when
NO branch point was opened (`or_branch_open_count`); nondeterministic subjects
degrade to candidate extraction + exact pairwise verification.

### In-process frontend fast path for small onts (+47 beat-Konclude WINs)

`classify` forked the `ofn` subprocess even for trivial ontologies, where the
standalone parse is < 10 ms but the classify frontend phase is ~50 ms — the
fork/exec of the 4.4 MB binary plus the clause/meta file round-trip. On the ~125
near-tie onts (KM losing to Konclude by < 1 ms on ~0.14 s totals) that fixed
overhead was the whole margin. Onts under 2 MB now run the frontend IN-PROCESS
(`ofn_to_clauses` directly, same function the subprocess runs), writing the
clauses file and returning the meta — byte-identical output. Memory-safe: the
2 MB cap keeps the giants' multi-GB transient parse peak isolated in the
subprocess; the small-ont transient is tens of MB and is freed before the engine
runs. Opt out with `KM_NO_INPROC_OFN`.

Full IBEX panel (job 48088964) vs the absorbed-plain panel (48086814): **WIN
166 → 213 (+47); SLOWER 216 → 153; FAIL 8 → 8; 0 unsound.** Cumulative across
both orchestration fixes this cycle (vs the pre-fix baseline 48085418): **WIN
136 → 213 (+77), 24% → 37% beating Konclude on both speed AND memory; timeouts
9 → 8.** The +16 SLOW+MEM/MOREMEM shift is speed-losses changing category (the
in-process parse peak on the larger sub-2 MB onts), not WIN→loss regressions.

### Portfolio CB arm uses the absorbed-plain path (+30 beat-Konclude WINs, −1 timeout)

The certified-elc portfolio ran its CB arm via `run_engine_adaptive` on the
ABSORBED clause set directly, while `cb_stack` (the non-portfolio default) runs
CB via `race_absorbed_plain` — an 8 s PLAIN (un-absorbed) probe, then the
absorbed set. On onts where absorption makes the clause set harder for CB, the
absorbed-only run is far worse (ore_ont_1082: CB 44 s / 8.7 GB in the portfolio
vs 2.9 s / 130 MB via absorbed-plain). The portfolio CB arm now uses
`race_absorbed_plain`, the same path `cb_stack` uses. Same sound+complete engine
on output-preserving clause encodings, so the CB answer is unchanged; the elc
racing is untouched, so the portfolio's recoveries are preserved.

Full IBEX panel (job 48086814, all 584 onts, KM vs Konclude wall+peak+gold) vs
the pre-fix baseline (48085418): **WIN (faster AND less memory) 136 → 166 (+30);
SLOWER 233 → 216; SLOW+MEM 203 → 190; FAIL 9 → 8 (ore_ont_14459, a 153 MB
near-giant, recovered); 0 unsound, 0 regressions.** Example flips: 11502
1.56 s/307 MB → 1.32 s/66 MB (now beats Konclude 173 MB). The remaining 8 FAILs
(541, 3215, 7914, 9663, 9724, 10621, 12653, 14817) plus the 2 contested-correct
(2669, 15516) are unchanged.

### SWRL DL-safe rules default-on, rule-gated (+3 ORE: 2669, 15516, 10906)

Three ORE timeouts are SWRL ontologies KM already solved correctly but only
under the opt-in `KM_HT_RULES` flag. The flag is now DEFAULT-ON (opt out with
`KM_NO_HT_RULES`), with the whole feature gated on ACTUAL DL-safe-rule
presence so it is provably inert on every rule-free ontology:

- Frontend `collect_rules` runs by default but returns empty on a rule-free
  ont, so `ht_rules` stays false and the clause output is byte-identical.
- `cb_to_ht` derives `rules_active = ht_rules && !rules.is_empty()`, which now
  gates the ABox-nominal seeding, the ground-fact interception, and — the old
  blocker to default-on — the emelim suppression. On a rule-free ont emelim
  still runs exactly as before.
- The rules-consistency check short-circuits ONLY on a detected inconsistency
  (⊥ subsumes all ⟹ the empty-subsumption verdict is complete). A CONSISTENT
  rule ontology falls through to normal classification so its hierarchy is
  still computed; DL-safe rules range only over named individuals and cannot
  change a TBox subsumption, so the fall-through is sound + complete.

Validation — all 6 corpus onts carrying `DLSafeRule`, default vs
`KM_NO_HT_RULES`: **2669** (240 s timeout → inconsistent, 0.17 s), **15516**
(→ inconsistent, 0.16 s), **10906** (→ inconsistent) all now correct
(genuinely inconsistent; HermiT agrees, gold wrong — see
`docs/CONTESTED-GOLD.md`); 13129 consistent 83 subs == 83 subs (identical, no
regression); 12451 and 10860 unchanged timeouts. +3 recoveries, 0 regressions,
1390/1390 unit tests green.

### HT: first-class cardinality route default-on (+3 ORE) and functional-role tagging (+1, gated)

The Konclude-port first-class `≥n`/`≤n` number rules (`KM_HT_CARD`) and the
propagation-based `≤n` recognition (`KM_HT_CARD_RECOG`, with SHIQ non-shared ∀
handling and mode-5 blocking) are now DEFAULT-ON; opt out with `KM_NO_HT_CARD` /
`KM_NO_HT_CARD_RECOG`. Validation: full 584-ont km-only IBEX panel with the
flags (job 48067625) — 574 ok, 573 gold-MATCH, 1 DIFF (10702, pre-existing
nominal incompleteness), 0 MATCH-to-DIFF regressions; recovers **ore_ont_1603
(21.7 s), 9540 (20.8 s), 7499 (82.5 s)**, all previously 240 s timeouts. A
default-config confirmation panel (48076591) reproduces the result with no env
set. A 156-pair flag-portfolio sweep (48066078: 13 timeout onts x 12 configs)
established these are the only flag-recoverable timeouts besides the contested
SWRL pair (15516/2669 via `KM_HT_RULES`, correct-but-gold-wrong; kept opt-in
since enabling it also disables complementary-definer elimination globally).

`KM_HT_CARD_FN` (new, opt-in): the frontend additionally tags
`FunctionalObjectProperty(R)` as a first-class global `⊤ ⊑ ≤1 R.⊤` — a fresh
universal marker concept asserted as a ⊤-fact with a max-CardMeta whose marker
and filler are that concept, so the HT `≤n` merge folds functionality instead
of branching over the raw `R(x,y0) ∧ R(x,y1) → y0 = y1` Eq clause (which is
kept: the CB engine consumes it, and it is redundant-but-sound on the HT).
**ore_ont_541: timeout in every prior config → 21 s, gold-exact.** Kept gated
OFF: its own 584-ont corpus panel (48080229) found the flag NET-NEGATIVE —
572 gold-MATCH vs 573 for the default (card without CARD_FN), because tagging
every functional-role ontology card-routable regresses ore_ont_1016
(MATCH → DIFF, a correctness break on 1016's functional roles) and ore_ont_7581
(MATCH → timeout, the extra markers + emelim-disable push it over budget) to
recover only 541. So 541 is not cleanly recoverable this way; CARD_FN remains a
diagnostic opt-in, not a default.

Also: `transitive_close_subs` now closes the confirmed subsumption relation at
the HT worker's serialization boundary (both the Ht and legacy-Tableau paths).
Phase 2 tests only candidates from one captured model root label plus a
told-clause closure, so an inferred (domain/range-derived, non-told) subsumer
absent from that model could yield `A ⊑ B` and `B ⊑ C` without the entailed
`A ⊑ C`. Closing is unconditionally sound (subsumption is transitive; the pass
only adds entailed pairs). Benchmark-inert (the ORE harness canonicalisation
already closes) but makes the raw JSON output correct on its own.

Diagnosis note: ore_ont_7499's apparent 3297-pair incompleteness against gold
is a localname-collision artifact, not a reasoning gap — the ontology carries
one axiom in the `purl.org/obo/owl/CHEBI#` namespace while the BFO upper
hierarchy lives in `purl.obolibrary.org/obo/CHEBI_...` with no bridging axiom;
KM correctly keeps the namespaces distinct and matches gold after localname
canonicalisation (same artifact class as ore_ont_12698's residual 18).

### HT/QoSat: QO hybrid router (`KM_HT_QO_ROUTER`) — sound certify-or-defer race arm

Wires the validated hybrid certify path into production as a structurally-routed,
sound certify-OR-DEFER race arm behind one flag (default off):
- `quasi_order_classify` gains a certify-only mode: a structural pre-gate defers
  when the clause set has no inverse bridge, and after the kpset attempt it defers
  (no funnel) when it cannot certify — emitting an answer ONLY when kpset certifies
  (sound+complete by construction).
- The tableau worker, in certify-only mode, returns no answer on a deferral (no
  fallback to branching/legacy tableau) so the orchestrator's CB engine decides.
- `spawn_ht` detects inverse BRIDGE clauses (cb_to_ht reports `inverse=false` for
  that encoding) and routes only faithful, nominal-free, inverse-bridge onts to the
  hybrid+certify-only arm; non-inverse HT-routable onts keep their normal branching
  path. The CB-vs-HT race runs in "race" mode so the fast certify beats a CB that
  would time out.
- The router runs the certify arm in correctness-aware FALLBACK mode (CB preferred
  whenever it finishes; certify taken only when CB errors/exceeds `KM_HT_BUDGET_S`).
  This is necessary because the kpset certify is NOT a guaranteed completeness
  oracle — on ore_ont_15098 it reports `kp_miss=0` but yields 939 where the truth
  is 951; fallback keeps CB's correct 951, race mode wrongly let the faster
  incomplete certify win. Sound regardless of the gap: the certify is relied on
  only where CB produces no answer at all (e.g. 7581's timeout).
- Router-mode corpus sweep (unimatrix job 7369, real production pipeline, only
  `KM_HT_QO_ROUTER=1`): **561 ok / 559 clean / 21 timeout; 0 regressions vs
  baseline.** 7581 recovered (565317=gold, 0/0, 166 s); 15098 km=951=gold (CB wins);
  the 2 gold-gaps (11745 +5/-1, 6999 −1) are pre-existing (parallel artifact /
  datatype gap, identical to baseline). 21 timeouts are the known-hard
  disjunction-family / giant set the hybrid does not target. 131 tests pass.

### HT/QoSat: corpus validation of the hybrid (0 regressions) + INVCOMPOSE trigger-rebuild fix

Full ORE-2015 sweep (unimatrix job 7322) comparing the HYBRID
(INVCOMPOSE+FPROP+SAT+KPSET) vs PRIOR-2a (funnel alone), both forced-QO + VERIFY,
each ont scored vs Konclude gold AND vs the other config (582/592):
- **0 regressions** — the hybrid is never worse than prior-2a on any ont.
- **7581 recovered** — hybrid 565317 = gold (0/0) in 32.7 s; prior-2a times out.
- All 14 gold-gap onts are `agree = true` (identical output in both configs) —
  pre-existing QO limitations (unsat under-detection, partial answers, the 6999
  datatype gap), CB-handled in production, not introduced by this change.
- Cost: 3 large CB-territory onts (11395, 3905, 3377=4.49M subs) time out where
  prior-2a finishes ~110 s — INVCOMPOSE+SAT overhead ⇒ the hybrid must be ROUTED
  to its Horn-inverse certify fragment, not blanket-enabled.
- Bug found+fixed by the sweep: INVCOMPOSE swapped `self.clauses` without
  rebuilding the Ht tableau triggers → per-concept verify panicked on ore_ont_10127
  (`fire_anchor_concept` out-of-range). Fixed by `rebuild_triggers` (98077ba);
  10127 now gold-exact.

### HT/QoSat: hybrid certifies 7581 sound+complete in 31s (4x) — `fprop` + `fcheck` + `sat` + `kpset`

Closed most of the 126s → Konclude-~10s gap. The key was Konclude's G1 (a filler
label is never read as a named subsumer) realised via `sat_mode` separate
per-(concept,role) filler nodes, plus a forward-broadcast store for the composed
inverse clauses.

- **`fprop` (`KM_HT_QO_FPROP`)** — forward-broadcast mirror of `prop` for
  head-on-TARGET Horn NF4 (the shape `compose_inverse` emits). FIXES the
  `KM_HT_QO_INVCOMPOSE` divergence: the composed clauses re-fired per edge; now
  they broadcast once per (source, role) and converge at forward-only cost.
- **`fcheck` (`KM_HT_QO_FCHECK`)** — composed clauses in containment-CHECK mode.
  Established that WRITING the composed head to a SHARED filler over-derives
  (1.34 GB), so the inverse head must not be written as a subsumer (Konclude G1/G3).
  Sound but, at filler granularity, defers (1581 false insufficiencies on shared
  fillers); reachability routing recovers nothing (0/72989, dense graph).
- **Hybrid `INVCOMPOSE + FPROP + SAT + KPSET`** — the sound+complete fast path.
  Composable inverse consumers (110k of ~110k on 7581) become forward clauses
  written to SEPARATE filler nodes (sound — named self-nodes stay inverse-clean,
  G1); residual non-composable bridges are kpset containment-checked; certify iff
  `kp_miss = 0`. A `count_inverse_bridges` guard makes the bare write path defer
  (not silently drop) on any residual bridge.
- **Measured ore_ont_7581 (ws):** `QOKP certified sound+complete (kp_miss=0)`,
  **31.3 s / 1.0 GB, km = 565317 = gold, 0 unsound / 0 incomplete.** 4x faster
  than the 126 s pseudo-model-merge path, within ~3x of Konclude's ~10 s, lowest
  memory of any path. All gated (default off), 131 tests pass. Remaining gap is
  constant-factor (saturation throughput + ~43k extra filler nodes), not a missing
  mechanism. Next: corpus regression (unimatrix) before default-on routing.

### HT/QoSat: 2b levers 1 & 2 toward Konclude ~10s — both quick forms REFUTED (findings)

Two attempts to close the 126s → ~10s gap (the 90-104s is building 63 real
`consistent(A)` pseudo-model tableaux; per-A timing shows a few are intrinsically
slow, 45-64s, large DETERMINISTIC inverse expansions).

- **Lever 2 — inverse re-encoding (`KM_HT_QO_INVCOMPOSE`, `compose_inverse`).**
  Resolves each bidirectional inverse bridge into its single-role consumers as
  forward clauses, drops the bridges (sound: resolvents; real ∃-edges untouched;
  130 tests pass). 7581's part_of/has_part inverse is bidirectionally load-bearing
  and all ~110k consumers are single-role NF4, so it applies cleanly. **Net-negative:
  the gate saturation DIVERGES** — the reversed-edge NF4 (`∃r.D⊑E`, head-on-source)
  is `prop`-optimised (computed once per (filler,role), broadcast), but the composed
  forward-∀ clause (head-on-target) re-fires per edge. So avoiding reversed edges is
  strictly slower; the reversed-edge + `prop` encoding is the efficient one and the
  shared-filler write is intrinsic to the inverse regardless of encoding. Kept gated
  (default off) as a documented negative result.
- **Lever 1 — faster models.** `KM_HT_PAR=48` ≈ `PAR=16` (103s vs 104s) — not
  thread-bound (allocator/memory contention; RSS 2.5→6.7 GB). The candidates provably
  require the exact tableau (the inverse-augmented saturation over-approximates so it
  can't refute a candidate; forward under-approximates so it can't confirm). The only
  real lever is a satisfiable-expander cache made sound under inverse (KM's
  `KM_HT_SATCACHE`/`SATFOLD` are the no-inverse versions) — the substantial remaining
  port. The certified 126s under-budget result stands.

### HT/QoSat: 2b P2 — pseudo-model merge certifies 7581 sound+complete UNDER budget (`KM_HT_QO_PMMERGE`)

Port of the concept part of Konclude's pseudo-model refutation
(`isPseudoModelSubsumerPossible`,
`COptimizedKPSetClassSubsumptionClassifierThread.cpp:1626`). For each tight
inverse-only candidate `(A,B)` from the verify funnel, instead of the blowing-up
`consistent(A ⊓ ¬B)`, build ONE satisfiability model of `A` (`model_root_pos` =
`consistent(&[A])`, far easier than `A ⊓ ¬B`) and **refute `A ⊑ B` iff `B` is
absent from that model's root label** — sound (`B` false in a real, inverse-aware
model of `A` ⇒ `A ⋢ B`). Survivors (B present, undecided) fall through to the full
tableau; refuted candidates are dropped with no tableau test. Gated, default off;
130 cargo tests pass (new: `pmmerge_model_root_refutes_nonsubsumer`).

**Result on ore_ont_7581 (ws): SOUND + COMPLETE + CERTIFIED, UNDER the 240s
budget.** `565317 = gold, 0 unsound / 0 incomplete`, **129s / 2.5 GB** (vs 2a's
**244s**, over budget). The pseudo-model merge refuted **all 177** tight candidates
→ **0 survivors → 0 `consistent(A ⊓ ¬B)` tableau tests** — the hard inverse blowups
that wrecked 2a are never reached (verify stage 0.37s). This is the first time KM
certifies 7581's completeness within budget rather than trusting the forward-only
result.

Remaining gap to Konclude (~10s): the pseudo-model pre-filter spends ~90s building
63 full `consistent(A)` models. Baking the result-identical incremental
blocking/obligation speedups into the model-builder workers (`set_fast_tableau`)
shaves only ~7s — the cost is intrinsic model size. Building the pseudo-model from
the (forward) saturation instead would be **unsound** (the forward label
under-approximates inverse-entailed subsumers; "B absent ⇒ A⋢B" would refute real
subsumptions on load-bearing-inverse onts). Konclude itself builds pseudo-models
from per-concept SAT completions and fast-paths them with a cached ⊤-saturation;
KM's `KM_HT_SATCACHE` is sound only for ALC(H) no-inverse, so it cannot fast-path
7581. The genuine levers to ~10s are a sound inverse-aware fast-sat cache, or a
cb_to_ht inverse encoding that avoids materialised reversed edges. See
`docs/KPSET-PLAN.md`.

### HT/QoSat: 2b Phase A — Konclude G2/G3 inverse-criticality containment check (`KM_HT_QO_KPSET`)

Port of Konclude's saturation criticality
(`isCriticalALLConceptDescriptorInsufficient`,
`CCalculationTableauApproximationSaturationTaskHandleAlgorithm.cpp:3451) into
`QoSat`. Gated, default off; zero baseline risk (129 cargo tests pass, incl. two
new KPSet tests; the forward-only and verify paths are untouched).

The mechanism (Konclude G2 "from a successor propagate status, never labels" / G3
"insufficient → tableau"): KM now KEEPS the inverse-bridge clauses (materialises
the back-edges, recorded in `inv_edges`), but every concept-head write whose
firing matched an inverse back-edge becomes a **containment check** rather than a
write — `kp_check_head` / `kp_write`, deferred to the saturation fixpoint
(`kp_finalize`, Konclude's `checkCriticalIndividuals` post-pass). The would-be
operand is never added to the shared model; if the target already carries it (the
forward closure forced it) the check passes, otherwise `kp_insufficient` is raised.
Because nothing is written across a reversed edge, the cross-concept shared-filler
conflation (the 6.5M spurious facts on 7581) cannot form.

**Result (ore_ont_7581, ws):** the inverse-AWARE pass no longer blows up — whole
`km classify` runs at forward-only cost (**37s / 1.0 GB**, vs the old
inverse-augmented **111s / 6.5M-fact** pollution), and it is SOUND (never
over-derives; unit tests + gold-exact fallback, 565317 = gold, 0 unsound / 0
incomplete).

**It does not yet CERTIFY 7581.** `kp_miss = 929558` over `inv_edges = 898356`:
KM's cb_to_ht encodes inverse roles as materialised reversed edges, and the 129k
`∃r2.D ⊑ E` clauses fire across them at SHARED fillers, producing ~930k
predecessor-dependent consequences that are not forward-present (all spurious,
since NOINV = gold). The containment check correctly refuses to write them, but the
single global `kp_insufficient` bool is too coarse — one miss at any shared filler
defers the whole classification — so KPSet defers and the pipeline falls back to the
gold-exact forward-only result. Reaching Konclude's insufficient ≈ 0 needs the other
half of the port (study doc P2): **per-node insufficiency** (certify the CLEAN
concepts) + **per-concept possible-subsumer tracking with pseudo-model-merge
refutation** (`isPseudoModelSubsumerPossible`) to prune the spurious possibles
before any tableau test. See `docs/KPSET-PLAN.md`.

### HT/QoSat: verify funnel 2a — structural suspect selection + parallelism (511s → 244s)

Two speedups to the `KM_HT_QO_VERIFY` certification funnel, both sound, both gated:

1. **Structural suspect selection** replaces the inverse-augmented global pass that
   selected suspect concepts (measured **111s** on 7581) with an O(nodes+edges) scan
   of the forward model: a concept is a suspect iff its forward closure can reach an
   edge on an inverse-having role — the only way inverse can affect its
   classification (the `r⁻` back-edge is created from a forward `r`-edge). Sound
   over-approximation; **111s → 0.03s** (flags all 72,989 concepts on 7581, which is
   fine — they funnel to the cheap per-concept stage). `KM_HT_QO_GLOBALSEL` restores
   the old inverse-global selection.
2. **Parallel work-stealing** (per-thread `QoSat` / `Ht`, the `classify_parallel`
   pattern, `KM_HT_PAR`) for the per-concept inverse de-conflation (**~330s → 7.7s**)
   and the candidate verification.

Net on 7581: **511s → 244s**, sound+complete (gold-exact: all 177 tight candidates
verify as non-subsumptions, result = forward `L` = gold).

**Remaining wall (the lever for 2b).** Candidate verification is still ~226s even on
16 threads — only ~1.5× from parallelism — because the 177 tight candidates are the
HARD inverse-dependent pairs and a few of their `consistent(A ⊓ ¬B)` complete-tableau
tests blow up (~hundreds of seconds each), the same complexity as the original 7581
problem; parallelism cannot shrink a single slow test. Deciding those in a sound
*saturation* instead of the blowing-up tableau is exactly Konclude's KPSet (G1/G2/G3)
— see `docs/KPSET-PLAN.md`. So 2a brings the certified path to the budget edge and
confirms the KPSet extension (2b) is necessary, not optional, for fast+certified.

### HT/QoSat: sound+complete verify funnel (correct, but bounded by inverse-saturation cost)

Adds a sound+complete certification path behind `KM_HT_QO_VERIFY` on top of the
forward-only global gate, plus the measurements that show why certified-complete is
*not* fast on 7581. The funnel (`qo_classify_global_fwd` verify-prep):

1. forward-only global pass → sound subsumer lower bound `L` (10s, gold-exact);
2. one inverse-augmented global pass SELECTS suspect concepts (those whose
   inverse-augmented closure exceeds `L`) — a sound superset of the concepts whose
   true classification could differ from forward-only;
3. a per-concept (single-seed) inverse saturation runs ONLY on the suspects and
   de-conflates each to its TIGHT candidate set (single-seed avoids the
   cross-concept filler conflation that bloats the global set);
4. the caller confirms each tight candidate with the complete tableau
   `consistent(A ⊓ ¬B)`. Result = `L ∪ confirmed` = sound + complete.

On 7581 the funnel is correct — it collapses the **6.5M** global candidate pairs
(across 10635 suspects) down to **177** tight candidates, all of which verify as
non-subsumptions (forward-only is complete here). Verification itself is cheap
(measured ~0.02–0.26s per candidate; the 560s in the prior per-concept VERIFY was
the saturations, not the verifies).

**But the certified path is >280s on 7581, and the cause is fundamental.** The
inverse-augmented saturation pollutes catastrophically: the global inverse pass
alone takes **111s** (vs 10s forward-only) building a 6.5M-fact model, and the
per-concept inverse saturations *thrash* (16M edge-ops for a single 71-node
concept). KM's inverse handling reads a shared filler's runtime *label* across
back-edges (an EL backward-link read), so inverse back-edges blow up propagation.
Forward-only (which drops those edges) is the only fast saturation. **The necessary
lever for fast+certified on inverse onts is a sound, efficient inverse saturation
(Konclude's KPSet G2: from a successor propagate only status flags, never labels) —
a substantial algorithm extension, not a routing tweak.** Gated off
(`KM_HT_QO_VERIFY`), zero impact on the 568 baseline. See project_km_7581_qosat.

### HT/QoSat: single-pass forward-only QO gate — 7581 saturation matches Konclude

The per-concept forward-only gate (below) decided 7581 by running one single-seed
saturation **per concept** — 73k saturations, ~109s. `qo_classify_global_fwd`
replaces that with **one** forward-only global saturation seeding every concept as
its own self-node (shared `∃`-fillers), then reads each concept's subsumers off its
own self-node label. This is Konclude's architecture
(`CCalculationTableauApproximationSaturationTaskHandleAlgorithm` = one
approximation saturation; `CPrecomputedSaturationSubsumerExtractor` = subsumers
from a concept's own node). Tried first under `KM_HT_QO_PC`; falls through to the
per-concept gate only when the global pass cannot cleanly decide (a parked
disjunction, `∀`/range filler pollution `qo_insufficient`, or an out-of-fragment
bail). Same soundness/completeness profile as the per-concept gate (sound always;
complete when inverse is non-load-bearing — true for 7581).

Measured on `ws` (same hardware as Konclude):

| | wall | peak RSS | vs gold |
|---|---|---|---|
| Konclude v0.7 | 9.7s | 2.5 GB | — |
| KM QO saturation core (`km tableau` on the TInput) | **10.3s** | 0.69 GB | gold-exact |
| KM end-to-end `km classify` (CB disabled) | **24s** | 1.0 GB | 565317=565317, 0/0 |

So the QO saturation core **matches Konclude** (10s vs 9.7s) at *lower* memory;
end-to-end is 24s (8.6s frontend + 10s saturation + ~5s I/O of the 174 MB output)
versus Konclude's 9.7s. 127 cargo tests pass; 7581 byte-exact to gold.

**Why not a certified-complete verify pass (measured, not done).** Forming the
inverse-only candidate set from a *global* inverse-augmented pass is infeasible: on
7581 the inverse global saturation over-derives **6.5M** spurious candidates
(cross-concept shared-filler pollution), so the complete-tableau verify cannot
finish. A per-concept inverse pass bounds the candidates (~177) but costs one
saturation per concept (~109s) plus a tableau test per candidate (~3s) ≈ 600s — not
Konclude-competitive. A cheap *structural* certificate ("the reversed roles are
never read by a rule body") also fails: 7581's reversed roles are consumed 100k+
times yet contribute nothing (NOINV = gold). So certified completeness under
load-bearing inverse stays the open problem; forward-only is shipped as sound (and
complete on the inverse-inert fragment that includes 7581).

**Harness note.** The Rust orchestrator reads `KM_ENGINE` for the engine-binary
override, not `KM_ENGINE_BIN` (config.rs:84). Scripts/docs that set
`KM_ENGINE_BIN=/bin/false` to disable CB were silently running the real CB engine,
which (on 7581, a CB timeout) starved the niced HT racer and made fallback wait out
`ht_budget_s` (225s) before taking HT's ready answer — the apparent ~238s. With the
correct `KM_ENGINE=/bin/false`, CB errors in 0.25s and the QO answer flows at 24s.

### HT/QoSat: forward-only per-concept gate makes 7581 sound + complete (gold-exact)

`ore_ont_7581` (73k-concept Horn-ALCHQ giant, a CB-engine timeout) now classifies
through the per-concept QoSat gate **sound and complete, byte-exact to Konclude
gold**: `km = 565317, gold = 565317, unsound = 0, incomplete = 0` (validated
end-to-end via `oracle/ore/ore_canon.py`). The gate was previously complete but
produced 106 spurious subsumptions. Behind `KM_HT_QO_PC` (opt-in, not in the
default config), so zero impact on the 568 baseline. 127 cargo tests pass.

**Root cause (pinned, supersedes the earlier range / cardinality / canon-artifact
theories).** The tableau input carries 4 inverse-bridge clauses (a single role
head with arguments swapped versus a body role, `r1(x,y) → r2(y,x)`, encoding the
declared inverse pairs). These create model-specific reversed back-edges
(`filler → r2 → root`); the 129286 NF4-backward clauses then read the shared
concept-node's runtime label across those back-edges, deriving seed-specific
consequences as global subsumers (`b ⊑ ∃r2.D` holds only because `root → r1 → b`
in that one model). This is the shared-filler-in-cycle pollution, attributed to
inverse — there are only 4 range clauses, so range was never the cause. Proof:
dropping the inverse-bridge clauses yields gold exactly, so 7581's inverse is
declared but non-load-bearing (removing it loses zero real subsumptions).

**Fix.** `QoSat::new_opts(clauses, skip_inverse)`: `skip_inverse` drops the
inverse / symmetric bridging clauses. The shared-node saturation may read a
successor's runtime label only across genuine forward `∃`-edges, never across an
inverse back-edge, so forward-only is sound (monotone: dropping clauses never
over-derives) and complete whenever inverse is non-load-bearing.
`qo_classify_perconcept` returns the forward-only result by default. With
`KM_HT_QO_VERIFY` it also runs the inverse-augmented saturation (a complete
superset) and confirms each inverse-only candidate `(A,B)` with the complete
tableau `consistent(A ⊓ ¬B)` — sound + complete + general — but the per-candidate
full tableau is too slow on a 73k giant, so verify stays opt-in. Also ports
Konclude's per-creation-role range folding (`range_class` / `filler_node` /
`node_range`, fillers keyed by `(concept, range-class)`; test
`qopc_range_no_cross_role_pollution`); sound and reduces to the old behaviour when
no range clauses exist, though inert on 7581.

This matches Konclude's saturation (verified against its source):
`getRoleSuccessorALLConceptExtensionData(creationRole)` is per-creation-role
range folding, `isCriticalALLConceptDescriptorInsufficient` is the insufficiency
residue, and KM's defect was the G2 violation (reading a successor's label,
model-specific across inverse back-edges).

Open: 7581 runs ~283 s on `ws` (saturation ~109 s; the rest is frontend parse of
the 37 MB OWL), over the 240 s budget there; the benchmark-host timing is not yet
confirmed. Forward-only is sound everywhere but silently incomplete if inverse is
load-bearing on some other `KM_HT_QO_PC`-routed ont, so a cheap sound completeness
check (the full-tableau verify is too slow) is the remaining work.

### Hypertableau toward SHIQ: sound inverse + functional-merge primitive, two routing-gate fixes, and the Konclude saturation diagnosis (foundations, gated)

Groundwork for solving the disjunction / SROIQ family (`ore_ont_1603, 12653,
16444, 7581, 6934, 9540, 10702, 10908, 15672`) by extending the `Ht`
hypertableau from ALC(H) toward SHIQ, following HermiT's calculus and Konclude's
saturation architecture. Everything here is **gated** (`KM_HT_NUMBER`,
`KM_HT_FORCE`), **zero production impact**, and validated by unit tests; no
ORE coverage change yet — this lands the validated base plus the diagnosis that
re-targets the remaining work.

**Inverse roles in `Ht` — sound, unit-tested.** The `cb_to_ht` inverse bridging
clauses (`r(x,y) → r⁻(y,x)`) already propagate through the existing
`role_triggers → fire_anchor_edge → HeadItem::Edge` path; the prior "inverse is
inert" assumption was wrong about the mechanism. Two tests
(`inverse_role_propagates_universal_back`, `inverse_role_consistent_without_clash`)
confirm `∀r⁻` propagates back along the materialised inverse edge with no
over-propagation. `in_edges` now carries a `DepSet` (the shared structural change
for inverse soundness and node merging).

**Qualified-number node merge (≤n / functional).** Replaced the `apply_head`
`Eq`-head soundness bail with a node-merge primitive (`Ext::merge_into` +
`resolve` + `Trail::Merge`, modelled on HermiT's `MergingManager`): the victim's
concept label and incident edges are copied onto the lower-id survivor under the
union dependency, trail-recorded so backtracking undoes the whole merge; merged
victims are excluded from obligation expansion and blocking. A single `Eq` head
(functionality / ≤1) is a unit merge; multi-`Eq` (≤n, n≥2) still bails soundly.
Three tests (`functional_merge_forces_clash`, `functional_merge_consistent_when_compatible`,
`merge_inverse_existential_terminates`). A gated `RMF_STEP_CAP` bounds the body
matcher so an explosive join falls back soundly to CB instead of hanging.

**Two routing-gate fixes (the reason nothing reached `Ht` before).**
- `tableau.rs` `run_json` had a second in-fragment gate
  (`!inp.number && !inp.inverse && nominals.is_empty()`) independent of the
  `race.rs` routing guard, so every inverse/number ont fell through to the legacy
  tableau (which hangs on real ORE onts) and never reached `Ht`/QoSat. It now
  honours `KM_HT_FORCE`, so the engine actually runs on inverse/number onts for
  measurement.
- `QoSat` (the non-branching saturator) capped at `QO_NODE_CAP = 8000` nodes,
  tuned for the tiny 5303-family. Since QoSat seeds one shared node per concept,
  this bailed instantly on a real ontology (7581 has 72 989 concepts) → fell back
  to the per-concept branching classify, which hangs. The cap now scales with the
  concept count.

**Diagnosis (Konclude trace of 7581).** Konclude classifies 7581 in 5.6 s with
expressiveness `SRIF` (inverse + functional + chains + transitivity; no qualified
cardinality, no nominals): "*ontology has been sufficiently saturated, extracting
data for classification*" + 525 ms classification, i.e. essentially **zero**
tableau tests — the non-branching saturation is sufficient. With the two gates
fixed, KM's QoSat now runs on 7581 and is **bounded** (~73k nodes, no divergence)
but **too slow** (naive worklist + an `O(nodes)` match scan for unbound-source
role atoms; ~860k pending edges). It is a scale/efficiency problem, not soundness
or termination. The next lever is to make QoSat's saturation edge-indexed — the
same ELK backward-link-propagation optimisation already in `elc` — or to extend
`elc` to SRIF and route such onts there.

### QoSat saturation made edge-indexed (the elc backward-link optimisation, ported)

Removes the two `O(nodes)`/`O(#role-clauses)` scans that made QoSat diverge at
the 73k-node scale the 7581 diagnosis identified, porting the exact two index
structures `elc` already uses for ELK backward-link propagation. **Result-identical
by construction** (same clauses fire, same matches found — only located without
the full scans), so it is purely a speed change; gated paths (`KM_HT_QO`,
`KM_HT_HARVEST`) keep their semantics.

- **Incoming-edge index (`QoSat::in_edges`).** `match_body`'s unbound-source role
  case (`r(x, tn)` with `tn` bound, `x` free) scanned all nodes
  (`for sn in 0..label.len()`) to find predecessors of `tn` — `O(#nodes)` per
  match, the dominant cost on transitive / role-chain onts. It now reads
  `in_edges[tn]` (the `(role, source)` list maintained alongside `out_edges`),
  so predecessor enumeration is `O(in-degree)`. The index is trail-recorded and
  rolled back with its out-edge (residue-test DFS stays consistent).
- **Role-keyed clause firing (`QoSat::role_clause_trig`).** The edge worklist
  cloned the entire `role_clauses` list and fired every one on each new edge.
  Role clauses are now indexed by the exact role(s) in their body, so an `r`-edge
  fires only clauses mentioning `r` (a clause without `r` cannot anchor — a
  guaranteed no-op), and clones a tiny per-role bucket instead of the whole list.

New test `qosat_edge_index_role_chain` drives both paths through a transitive
`r`-chain (`A ⊑ ∃r.B, B ⊑ ∃r.G, r∘r ⊑ r, r(x,z) ⊓ G(z) ⊑ H`) and asserts the
closure is unchanged (`H` derived at `node(A)`). Also removed the per-node
`self.global.clone()` in the node-drain loop (an `O(#nodes × |global|)`
allocation), result-identical.

**Measurement (IBEX, 7581, `KM_HT_FORCE`+`KM_HT_QO`, CB isolated).** This
re-targets the prior diagnosis. With the indexes in, 7581 QoSat saturation still
does **not** converge in 420 s (≈1 GB, CPU-bound). Split drain-loop counters
(`QODRAIN`/`QONODE`/`QOEDGE`) show the run never leaves the **literal**
(concept-clause) propagation phase: one `QODRAIN` tick (2M lit-pops), **zero**
node-loop or edge-loop pops. So the role/edge phase the indexes optimise is not
even reached within budget — 7581's wall is the `O(#seeded-nodes × concept-clause
fires)` volume of saturating one shared node for each of its 72 989 concepts
against 455 583 clauses, upstream of the indexed edge phase. The edge index is
correct and necessary (and a clean win on transitive/role-chain onts that *do*
reach the edge phase), but it is not by itself the 7581 lever. The genuine next
lever is architectural, not more saturation indexing: don't seed + saturate 73k
independent nodes — either extend `elc` to SRIF and route such onts to its
told-subsumer single pass, or make the gate per-concept (saturate only the
concept under test). This is the saturation core Phase 5's lazy per-concept gate
needs; the indexing is a prerequisite, the node-count is the remaining work.

### Two attempts at a Konclude-fast 7581 saturation: per-concept QoSat gate (sound, too slow) + elc inverse edges (fast, UNSOUND, reverted)

Following the edge-index measurement (the all-nodes saturation never reaches the
edge phase on 7581), both architectural options the prior entry named were built
behind flags and measured head-to-head on 7581 (IBEX, CB isolated, gold compare).

**Per-concept QoSat gate (`KM_HT_QO_PC`) — sound, kept, too slow.** Instead of one
global saturation seeding all 72 989 concepts, classify by running one fresh
single-seed QoSat saturation per query concept and reading its subsumers off
(`QoSat::reset` reuses the clause indexes; `complete_roles` re-fires role clauses
for guard-after-edge completeness; `node_cap` raised). Clash ⇒ unsat; sufficient ⇒
exact subsumers; insufficient / `Eq`-head ⇒ defer to fallback (sound). Five unit
tests. **Result: timeout** at 280 s (1.78 GB) — the trace never logs even a
5000-concept progress tick in 200 s (< 25 concepts/s), because per-concept
saturation with no told-subsumer sharing re-walks shared sub-closures (≈ O(N²) on
deep hierarchies). Sound but not the lever; kept gated for the per-concept residue
path it still enables.

**elc inverse-role edges (`KM_ELC_SRIF`) — fast but UNSOUND, reverted.** Recognised
inverse bridges `R(x,y)→S(y,x)` as an inverse map and materialised the reversed
edge `(d,S,c)` for each `(c,R,d)` so the existing backward-link / chain / hierarchy
rules fire on inverse edges. **Result: 66 s but wrong** — the EL saturation derives
`⊤⊑⊥` (declares 7581 inconsistent; gold is consistent, 565 k subsumptions). Root
cause: the EL completion rules (R⊥-edge, NF4, NF7) assume an edge `(c,R,d)` came
from an existential `c ⊑ ∃R.d`; a materialised inverse edge breaks that invariant,
so a `⊥` filler propagates back unsoundly. Naive edge reversal is not a sound
encoding of inverse roles in the shared-context model. **Reverted** (`80001cc`);
sound ELI needs a separate backward-concept propagation channel (Kazakov's
consequence-based Horn-SHIQ calculus) — a larger effort.

**Verdict for 7581: neither wins as built** — the per-concept gate is sound but
too slow, the elc inverse extension is fast but unsound. Both were flag-gated and
off by default, so neither changed corpus behaviour (the per-concept gate stays in,
gated; the elc inverse path is reverted). The real lever remains a sound, shared
(told-subsumer) ELI saturation — efficiency of elc with the soundness of the CB
engine — not a quick variant of either.

### Routing: EL-safe giants retry the repair certificate before CB — recovers 15803 + 6212 (565 → 567)

A head-to-head against ELK and Konclude on our 22 remaining failures (their
recorded `peak_mb`/`wall_s` in the bigsweep) showed that **8** of them ELK
classifies *correctly* (gold-match) in seconds at <3 GB while KM times out — and
two, **15803** and **6212**, are EL-safe **>100 MB giants**. For giants the
`elc`-portfolio is suppressed (racing CB and `elc` concurrently OOMs on a
>100 MB ont), so an EL-safe giant with a non-EL TBox residual (a covering
disjunction here) fell to *bare* `elc` with the certificate **off**, bailed
before saturating, and went to the CB engine — which blows up to 18 GB and times
out at 240 s.

Fix (`orchestrate/mod.rs`): when the bare-`elc` attempt on an EL-safe giant
returns "not EL", **retry `elc` with the repair certificate** (`KM_ELC_CERT=2`),
bounded by the existing `elc_force` wall (100 s) and RSS (14 GB) budgets, before
falling through to CB. When the canonical EL model certifies the residual — an
inert / covering disjunction whose EL answer is already complete, exactly what
ELK computes by dropping the non-EL axioms — `elc` answers soundly in EL time and
memory. The retry runs `elc` alone (sequential), so it does not reintroduce the
concurrent-race OOM the giant suppression avoids; the pure-EL giants (8737,
16744, no residual) solve on the first attempt and are untouched.

Result (full `km classify`, default config, gold = Konclude):
- 15803: 240 s timeout / 18 GB → **20.7 s / 1.26 GB, gold-clean** (2 432 194 subs)
- 6212: 240 s timeout / 18 GB → **76.8 s / 1.24 GB, gold-clean** (243 963 subs)
- 8737 / 16744: unchanged, gold-clean.

The other 6 ELK-correct failures (1603, 12653, 6934, 10908, 16444, 7581) are
`el_rbox_safe=False`: their residual is an uncheckable shape (nominals / inverse)
on which the certificate bails, or it saturates then fails — they remain CB/HT
work. The other 14 of the 22 are cases where ELK only *approximates* (drops the
non-EL axioms and disagrees with gold), so they are not EL-recoverable. Note: on
the genuine EL giants KM now uses **less** memory than ELK (8737: ELK 16.4 GB JVM
vs KM 5.5 GB).

### `elc` ELK backward-link propagation + parse-tree discard — 8737 classify 63s → 22s, peak 9.7GB → 5.5GB

Ported ELK's core EL++ saturation optimisation (the *backward-link propagation*
join, "The Incredible ELK" §5) into `elc`, after mapping the ELK Java source
(`ContextImpl`, `SubsumerBackwardLinkRule`, `SubsumerPropagationRule`,
`PropagationFromExistentialFillerRule`). Both changes are **result-identical**
(113 tests pass; 8737 and 16744 both gold-clean, 0 unsound / 0 incomplete).

**Backward-link propagation (time).** After the filler-label indexing, the
Edge-NF4 rule still rescanned `role_supers(r) × nf4_label[d]` per edge — 4.33B
hashmap *probes* on 8737 (`KM_ELC_PROFILE`), most of them missing. ELK instead
keeps, per context, a *propagation* store keyed by role. `elc` now maintains
`prop[(d, r)] = {E : ∃r.X⊑E, X∈label[d]}` keyed by the **exact** edge role
(role-subsumption is already handled by the pre-existing edge-lift, which
materialises every super-role edge as its own worklist item). A new edge `(c,r,d)`
fires `prop[(d,r)]` with a single hashmap lookup; a new filler-subsumer at `c`
registers its conclusions into `prop[(c,·)]` and fires the exact-role backward
links already at `c`. Each (backward link, propagation) pair fires exactly once,
whichever is created second — the same join ELK's two rules perform. Edge-rule
hashmap lookups collapse from **4.33B to 23M** (one `prop.get` per edge); the old
`(role,filler)->[sup]` index is removed. **8737 classify 63s → 22.4s.**
A propagation-Set dedup (ELK's `propagatedSubsumers_` is a Set) was implemented
and measured: bucket-duplication on 8737 is <0.5%, so it only added a `contains`
cost — reverted.

**Parse-tree discard (memory).** ELK drops the OWL parse tree once axioms are
indexed; `elc` was holding the full input — millions of `JClause`, each owning
`String` IRIs — alive through saturation (the `&[JClause]` borrow kept it pinned
in `run_elc`). `to_nf` already interns the EL part into `nfs` (u32-keyed) and
clones the non-EL part into the residual, so the original clause set is dead from
there. `classify` now takes the clauses **by value** and drops them right after
`to_nf`, before saturation, so the parse tree never coexists with the peak
saturation state. **8737 peak RSS 9.7GB → 5.5GB (−43%)**, 16744 likewise; the
explicit dealloc adds a few seconds of allocator work on the giants (the OS would
otherwise reclaim it at process exit) but the giants sit far under the 240s
timeout, and the headroom matters under the parallel memcap.

### `elc` NF4 saturation: filler-label indexing — 8737 classify 84s → 63s

Profiling `elc` on the EL giant 8737 (the slowest EL-routed ORE ont) showed the
saturation is entirely NF4 (`∃R.D⊑E`): the Edge rule scanned **8.6 billion**
`(super_role, d_super)` probes (the whole subsumer label `sub_super[d]` per edge)
and the Sub rule another **1.68 billion** (`KM_ELC_PROFILE` counters; `perf` is
unavailable on the cluster). NF2/NF7 were zero.

ELK only ever propagates over *existential fillers*, so the label entries that can
fire NF4 are exactly the ones that are NF4 fillers. Two changes, both
**byte-identical** (113 tests, same 409836 subjects on 8737):
- **Edge rule** scans `nf4_label[d]` — the maintained subset of `sub_super[d]`
  whose members are NF4 fillers (`is_filler` set once at init; the subset is
  appended in `add_sub`) — instead of the full label. 8.64B → 4.33B probes (about
  half of 8737's label entries are not fillers).
- **Sub rule** is gated on the new subsumer `d` actually being an NF4 filler
  (`nf4_by_filler`), so the predecessor scan runs only when it can fire, not on
  every Sub item. 1.68B → 505M.

8737 classify **84.3 s → 63.3 s (−25%)**, no result change. (An earlier attempt
that iterated the NF4 axioms per edge instead was *slower* — 8737 has many NF4
axioms per role — and was discarded; the filler-label subset is `⊆ sub_super[d]`,
so it is never worse than the original.) A gated `KM_ELC_PROFILE` prints the
per-rule scan counters.

### EL++ reflexive roles in the EL completion (`elc`) — ELK-guided

Native support for `ReflexiveObjectProperty` in the EL fast path, so ontologies
whose only non-EL RBox feature is reflexivity route to `elc` instead of the CB
engine. Studied ELK's source first (`liveontologies/elk-reasoner`): it normalizes
`Reflexive(R)` to `⊤ ⊑ ∃R.Self` and decomposes that into a self-loop link at every
context (`IndexedObjectHasSelfDecomposition`), letting the ordinary composition /
range rules fire over it.

The port mirrors that semantics by **seeding self-edges**: `to_nf` parses the
frontend's reflexive fact `[] → R(x,x)` into a `reflexive_roles` set (instead of
dumping it to the residual), `build_idx` closes it up the role hierarchy
(`R(x,x) ∧ R⊑S ⟹ S(x,x)`), and `classify_inner` adds a self-edge `(C,R,C)` at
every satisfiable concept node. Every existing rule (NF4 `∃R.D⊑E`, NF7 `R∘S⊑T` in
**both** chain positions, ⊥-edge, role-lift) then fires through the normal
fixpoint — no new rule logic. Because a materialized self-edge feeds NF7 in both
directions, this also covers the reflexive-role-plus-chain case ELK marks only
partially supported.

Routing: `rbox.rs` splits the old shared `"reflexivity"` fence into
`ReflexiveObjectProperty` (now EL-safe, admitted by `el_rbox_safe` /
`el_rbox_safe_relaxed`) and `IrreflexiveObjectProperty` (the `R(x,x)→⊥` constraint,
still fenced to CB).

Validation: 2 new `elc` unit tests (NF4 elimination + reflexive∘chain), full suite
113/113. On the ORE corpus the change is confined to the 13 reflexive ontologies —
4 newly route to `elc` (10326, 13078, 8298, 869). The 2 *scored* ones are
gold-clean **byte-identical** (8298 12200/12200 subs, 869 12224/12224; 0 unsound /
0 incomplete) and now finish in ~0.25 s / 42–65 MB on `elc`. Full-corpus
regression sweep: 0 unsound / 0 incomplete (the 9 remaining reflexive onts keep
their CB routing unchanged).

### HT speed: blocking refinements + the per-build floor — 5303 10s→8s seq, 5s→4s par

Two more refinements to incremental subset blocking (`KM_HT_INCRBLOCK2`), both
result-identical (`KM_HT_INCRBLOCK2_CHECK` asserts equality with the full scan every
pass: 0 mismatches over all ~250k recomputes; subs 238/238; 111 tests):
- backtrack now rebuilds only the affected **suffix** — track the smallest node
  whose subset-blocking label changed (a concept removed, or the node removed) and
  set `i2_lo` to it, instead of forcing a full rebuild (`i2_lo = 0`) every backtrack.
- `i2_recompute` clears/retains only the posting-list slots that ever received an
  entry (`i2_touched` + a dedup bitmap), instead of scanning the whole
  `2x|concepts|` slot table on every pass.

Standalone 5303: 10s → 8s single-threaded, 5s → 4s on 8 threads. Corpus-clean
(5303 + the emelim canaries + sampled normals, 0 unsound / 0 incomplete).

**Two larger levers investigated and ruled out — with data:**
- **"Build the deterministic core once, clone per test"** (HermiT/Konclude-style
  amortization of a query-independent backbone). `KM_HT_COREPROBE` shows the
  empty-seed (⊤+TBox) model of 5303 is a **single node**, and the per-concept
  models (256–3064 nodes) share **0%** of their nodes with it — every model is
  100% derived from its own seed concept, so there is no backbone to amortize.
  Consistent with the HermiT trace (it builds 134 fresh models in 0.94s, ~7ms each,
  with no core-sharing). Not viable here.
- **Cutting the blocking suffix further.** `KM_HT_STATS` reports
  `calls / full_rebuilds / avg_suffix`: 249k recomputes, only 1.3% full rebuilds,
  avg suffix 98 nodes. The suffix is already minimal: subset blocking is a
  *sequential dependency* (`blocked[n]` = does any earlier UNBLOCKED node's label
  contain n's), so a change at position `lo` can flip every later node and
  `[lo..nn]` is the smallest correct recompute. `lo` stays low only because the
  live-disjunction family resolves ⊤-disjunctions on mid-id nodes throughout the
  search — intrinsic, not an artifact. Cutting further would need a different
  blocking *signature* (positive-only — changes which nodes block, an ALC+⊔
  completeness risk) or bitset labels (a large `Ext` refactor), not a cheaper
  recompute.

Net for the live ∀+⊔ family's canonical member: **ore_ont_5303 went from a 207s
timeout to ~4s** (parallel) across this work, all sound + complete + result-identical
to the reference search; HermiT (~0.94s) is ~4x off, the practical floor for the
sound+complete subset blocking that this fragment requires (the cheaper core-hashing
modes explode on it).

### HT speed: incremental ∃-obligations (KM_HT_INCROBLIG) — 5303 10s seq / 5s par

With blocking fixed, profiling (`KM_HT_STATS` now splits the per-test wall into
block / prop / expand) put **72% of the wall in the obligation loop** of
`process_obligations`: it re-scanned EVERY accumulated ∃-obligation on every
saturation pass — 240M iterations on 5303 (~933 per pass), each re-running
`has_rsucc` (an out-edge scan). 92% of obligations sit on blocked nodes (skipped
every pass) and most of the rest were already discharged — pure rescan.

Two parallel structures make the loop incremental:
- `node_obligs[n]` indexes a node's obligation positions, so a pass gathers only
  the obligations of currently-UNBLOCKED nodes (the few that can expand), processed
  in index order so the expansion sequence — and the result — matches the flat scan.
- `oblig_sat[i]` marks an obligation discharged (a successor exists), so even among
  unblocked nodes a satisfied obligation is skipped without an edge rescan. Both are
  pruned/cleared on backtrack (a removed edge can un-satisfy one → re-verify).

Together the obligation loop drops from **240,853,407 to 3,155,424 iterations
(76x)** and from 25.8s to 2.3s (11x). Standalone 5303: **25s → 10s single-threaded,
~5s on 8/16 threads**; RESULT-IDENTICAL (subs 238/238, set byte-identical to the
flat scan), 111 tests pass. From the original 207s timeout this is ~40x; HermiT
(~0.94s) is now ~5x off. Wired ON in `orchestrate/race.rs` `spawn_ht`.

### HT speed: incremental subset blocking (KM_HT_INCRBLOCK2) — 5303 25s seq / ~10s par

Profiling the solved-but-slow 5303 (KM_HT_STATS) located the residual cost
exactly: **blocking recompute was 65% of the per-test wall**, and the models are
only ~313 nodes, 92% blocked — **tighter than HermiT's 690-node models**. So KM
was never over-expanding (it folds more than HermiT); the gap was that
`compute_blocked` rescanned every node on every saturation pass (O(n²) per build).
A battery (all under the EAGER+NEGTRIED+ORD=1 combo) confirmed the only viable
lever: the O(n)-hashed blocking modes (core / pairwise) explode the model
(24684 / 14631 nodes, timeout) — **only subset blocking folds 5303** — and
`KM_HT_WITREUSE` is both incomplete (236 ≠ 238) and slower. So subset blocking had
to be made cheap, not swapped out.

`KM_HT_INCRBLOCK2` does exactly that. Blocking is strictly by an EARLIER node
(`m < n`), so `blocked[n]` depends only on nodes `<= n`. Tracking `i2_lo` = the
smallest node id whose label changed since the last compute (a fresh
`add_concept`, a new node, or a backtrack → 0) means a recompute re-evaluates only
the suffix `i2_lo..nn` in id order — a forward pass equal to a full pass because
every node `< lo` is unchanged. In tableau the frontier (label growth + new nodes)
sits at high ids, so the suffix is usually tiny. The posting lists hold only
**unblocked** candidate blockers (the prior `KM_HT_INCRBLOCK` kept all nodes and
was slower on heavily-blocked models).

**Result-identical** to the full scan: `KM_HT_INCRBLOCK2_CHECK` asserts equality
on every pass — 0 mismatches across all 94 5303 builds, output set byte-identical
(238/238 gold-clean), 111 tests pass. Blocking dropped 65% → 23% of wall;
standalone 5303 **54 s → 25 s single-threaded, 24 s → 10 s on 8 threads, 9 s on
16**. Wired ON in `orchestrate/race.rs` `spawn_ht` alongside the search combo
(respecting env overrides). HermiT is ~0.94 s, so KM is now ~10x off (from
~25-50x); the remaining cost is propagation + expansion (the next frontier).

### ore_ont_5303 SOLVED: sound + complete via HT search discipline + fast blocking

`ore_ont_5303` (the canonical ALC(H) member of the live ∀+⊔ disjunction family,
KM's longest-standing timeout) now classifies **sound + complete** — 238/238
subsumptions byte-equal to Konclude gold, unsound=0 incomplete=0 — for the first
time. Standalone HT: **207 s → 23 s single-threaded → ~10 s on 8 threads.** The
+1 completeness gap (CarbonHydrogenSubstructure ⊑ Hydrocarbon) vanished under the
new search; no frontend / transitivity fix was needed.

The gap was never algorithmic — HermiT classifies all of 5303 in ~0.94 s (traced:
134 SAT tests, ~129 backtracks/test). It was **search discipline that KM had but
left OFF by default**, plus a per-step blocking cost:

- **Search combo (the lever).** `KM_HT_EAGER` (fire ⊤-disjunctions only on
  unblocked nodes) + `KM_HT_NEGTRIED` (HermiT startNextChoice: assert ¬D_di after
  a disjunct clashes so siblings unit-propagate) + `KM_HT_ORD=1` (least-failing-
  first disjunct order). Each is inert alone; together they cut the hard concept
  from 6779 backtracks to **41** (fewer than HermiT). Wired ON for the HT racer in
  `orchestrate/race.rs` (respecting explicit env overrides). Sound + complete:
  these reorder / unit-propagate a complete search, never changing SAT/UNSAT.
  Model-shaping levers (pairwise blocking, trigger absorption, harvest) and
  contrapositive determinism were measured and do NOT crack 5303 — search
  ordering does. Conflict learning / QO / SATFOLD remain dead-ends
  (`docs/5303-ATTEMPTS.md`).

- **Inverted-index subset blocking (per-step cost).** `compute_blocked` mode 1
  (subset, the only mode that folds the family enough) was an O(n²) pairwise scan
  recomputed every propagation pass — ~73 % of the per-test wall. Replaced with a
  posting-list intersection over a **reused, concept-id-indexed flat buffer**
  (`BlockBuf`, no per-call HashMap alloc/hashing): a node is blocked iff it
  appears in the posting list of every concept of an earlier unblocked node, so
  only the rarest concept's list is scanned. **Result-identical** to the O(n²)
  scan (canonical set-equal confirmed; old scan kept under `KM_HT_BLOCK_SLOW`).
  114 s → 23 s on 5303; speeds every HT-routed ont.

- **Parallel classify (`KM_HT_PAR=N`).** `Ht::classify`'s 94 per-concept SAT
  tests + Phase-2 confirmations now run across N worker threads via dynamic
  work-stealing (shared atomic index; each worker builds its own `Ht`, 512 MB
  stack for the deep ORD=1 recursion). Set-identical to sequential (a true
  subsumer is in every model's root label; Phase 2 confirms), no Lean re-cert
  (a scheduling change over the same search). The HT racer defaults `KM_HT_PAR`
  to the core count; `nice` keeps it yielding to CB on CB-winning onts.

No soundness regressions: the emelim canaries (9024/12141/541/11460/15491/4604/
9635) and sampled normals stay gold-clean. Lean re-certification deferred (HT and
`cb_to_ht` are not the certified CB calculus).

### QuasiOrderClassification (KM_HT_QO): validated as a dead-end for the disjunction family, gated OFF

The QO driver (`hypertableau.rs::quasi_order_classify` + `QoSat`, ~1265 lines)
ports the Konclude/HermiT architecture both trace docs identify as the reason
Konclude solves the live ∀+⊔ family in <0.2 s: ONE non-branching global
shared-node saturation (disjunctions parked, never case-split; common-disjunct
consequences harvested deterministically), then sat/unsat + possible-subsumers
read off that single model, with a real residue SAT test ONLY for the
"insufficient" concepts that still anchor open parked disjunctions. The premise
is that ~95% of concepts are decided for free.

**That premise is false for this family — proven, not assumed.** Added the
`KM_HT_QO_TALLY` diagnostic (counts dead/sufficient/insufficient per ont without
bailing on the first residue test). On the target onts (IBEX job 47644078):

- **5303**: global model builds, but `queries=94 dead=3 suff=0 insuff=91`,
  median 17 / max 18 open disjunctions per insufficient concept. EVERY concept
  needs a full branching residue SAT test — zero QO leverage. The 22 global
  ⊤-disjunctions saturate every node, so no concept is ever "sufficient".
- **10702 / 1603 / 12653 / 541**: the non-branching global park-saturation
  itself does not terminate in budget (the ∃-chain / transitive blow-up).

**Validation sweep (job 47644343, 587 onts × 2 arms over `km classify`):** arm
`qo` (default-on) vs arm `noqo` (`KM_NO_HT_QO`) differ on exactly 2 onts — 9024
and 12141 both go gold-clean → incomplete-by-623-subsumptions under QO. QO
recovers 0, regresses 2, introduces 0 new unsoundness, no timeout change. So
default-on QO is a strict −2.

**Decision: gated OFF.** `orchestrate/config.rs` `ht_qo` is now opt-IN
(`KM_HT_QO` env), was opt-out (`KM_NO_HT_QO`); the HT racer reverts to the
validated `Ht::classify` (the 565 gold-clean baseline). All QO code stays behind
the flag, inert by default, kept for the record. Build green, 111 lib tests pass.
Confirms the structural diagnosis (`project_km_5303_diagnosis`,
`project_km_family_diagnosis`): this family needs HermiT-grade absorption +
model-based classification, not the QO harvest. The naive `qo_branch_dfs`
residue search (chronological backtracking, depth-64 guard) is itself strictly
weaker than the `Ht::classify` it falls back to.

### Live-disjunction family (5303): decision-on-demand + contrapositive enrichment (in progress, all gated default-off)

Attack on the live ∀+⊔ family (5303/10702/1603/9540). Two mechanisms added, both
sound clause-level enrichments, gated, default-off (no production impact, no Lean
re-cert until empirically validated):

- **`KM_HT_DOD`** (`tableau.rs`): DPLL-style unit propagation over disjunctions —
  inside the saturation fixpoint, a fired disjunction whose disjuncts are all
  refuted but one asserts that survivor deterministically (sound resolution, dep =
  body ∪ refuting deps), one with all refuted clashes; only ≥2-open disjunctions
  branch. The branch loop also skips refuted disjuncts (deps folded into the
  no-good). `KM_HT_CONTRA` companion: contrapositive Horn clauses for clash clauses
  (`A⊓B⊑⊥ ⇒ A→¬B, B→¬A`) so negative literals propagate and feed unit propagation.

- **Key finding:** `run_json` (`tableau.rs:4482`) routes every ALC(H) KB to
  `hypertableau::Ht`, not the legacy `Tableau`, whenever `KM_HT=1` (always set by
  the orchestrator). The family runs on `Ht`. `Ht` already implements
  decision-on-demand (`eval_disj`: Clash/Unit/Branch) plus `KM_HT_WATCH`,
  `KM_HT_NEGTRIED`, `KM_HT_EAGER`, but a clash clause only `raise_clash`es when
  both literals are present — `Ht` never derives the negatives its unit-propagation
  needs. The contrapositive generator was therefore ported into **`Ht::new`**
  (`hypertableau.rs`, `KM_HT_CONTRA`); the `tableau.rs` DOD/CONTRA remain for the
  out-of-fragment fallback. Build green, 111 lib tests pass.

- **Konclude divergence trace:** `docs/konclude-trace-5303.md` (showboat,
  verify-clean) traces Konclude vs KM from source on 5303: Konclude keeps one
  shared node per concept (not model-size), parks disjunctions and never splits
  (harvesting subsumers via common-disjunct extraction), and SAT-tests only the
  INSUFFICIENT residue (~5%); KM's HT builds a model-sized graph and case-splits.
  CONTRA/DOD make individual disjunctions cheaper but do not change that structural
  blow-up — empirical CONTRA×WATCH/NEGTRIED/EAGER measurement on `Ht` underway.

### Hybrid CB/HT main reasoner: KM_HT hypertableau fills CB's coverage gap (monotone-safe)

The ported HermiT-style hypertableau (`hypertableau.rs`, `KM_HT`, driven via
`cb_to_ht`) is sound on its routable fragment (lossless conversion, no inverse,
no nominals; ALCQ allowed) and classifies central-blow-up / context-explosion
ontologies the CB engine times out on. Verified gold-clean through the *same*
`ore_canon.canonicalize` that produces the gold signatures (`engine/py/ht_check.py`):
HT is sound everywhere (no wrong subsumption) but incomplete on the live
disjunction family, with no structural rule separating its complete from its
incomplete onts — so it can never safely replace a CB answer.

`owl_classify` gains `_spawn_ht` + `_race_cb_vs_ht` (gated `KM_HT_RACE`). CB is
the certified primary on one fewer core; the HT racer (single-threaded, niced)
fills only CB's gap:

* `KM_HT_MODE=fallback` (default): HT's answer is used only on a CB failure /
  `KM_HT_BUDGET_S` timeout — monotone, cannot regress a CB-solved ontology.
* `KM_HT_MODE=race`: first valid finisher wins (faster, but can take an
  HT-incomplete answer).

Full ORE sweep (587 onts, 240 s / 20 GB, gold byte-clean; jobs 47570890 /
47571283 / 47571284): base 558, **fallback 562 (+4: ore_ont_4604 9635 11460
15491, 0 regressions)**, race 559 (+3, 2 regressions). Fallback deployed as the
new main hybrid; race not used. HT engine brought from the `ht-port` branch (3
files; CB core unchanged), all gated/inert by default. See `docs/HYBRID-CB-HT.md`.

### Tableau race un-shadowed by the absorption portfolio + gate relaxation for faithfully-encoded number/inverse/nominals (KM_TAB_FEAT)

Side-by-side ORE benchmark (Konclude/ELK/HermiT/KM, one ont per job, all
reasoners sequential on the same IBEX node, 600 s / 56 GB) showed KM and HermiT
time out on DISJOINT sets: 17 onts time out KM but HermiT solves (the live ∀+⊔
disjunction family), 12 time out HermiT but KM solves (near-Horn throughput).
Attacking the HermiT-solves-KM-does-not set surfaced two issues:

1. **The tableau racer was dead in production.** Routing was
   `if KM_ABSORB_PORTFOLIO and KM_ABSORB: _race_absorbed_plain(...)` /
   `elif KM_TAB_RACE: _race_cb_vs_tableau(...)` — mutually exclusive, and the
   production config sets both absorb flags, so `KM_TAB_RACE` was never reached.
   `_race_cb_vs_tableau` now takes an `engine_run` callable and the absorb
   portfolio runs *inside* the tableau race (the tableau is lazy/niced/
   single-threaded, so it costs ~nothing on onts the engine finishes fast).
2. **The race gate deferred on any number/inverse/nominal flag**, even when
   cb_to_ht encoded the feature losslessly (`dropped==0`, `fenced==[]`).
   `KM_TAB_FEAT` lets the tableau race those when nothing was dropped; soundness
   is validated by gold comparison.

Diagnosis of the 15 gold-having targets (none out-of-fragment — all
`dropped==0, fenced==[]`): with the race reached + gate relaxed, **9635 is
recovered gold-clean** (0.4 s, 159 subsumptions, byte-identical to Konclude
gold). The other 14 still time out at 600 s: KM's cache tableau does not
converge on them (5303/9024: 4–5 M dpll steps, depth 400–760, 1000+ restarts;
1603/12653/15672: number/nominals route to the non-cache careful/expand path
which does not terminate). Closing those needs HermiT-grade tableau search
(anchored/pairwise blocking + dependency-directed backjumping), not a gate flag.

### Cache-tableau convergence control — Glucose dynamic restart + no-good DB reduction (KM_TAB_CONV)

Targets the live `∀ + ⊔` disjunction family (5303, 1603, 12141, 10702, 9540, …):
onts the cache tableau reaches but where the DPLL search *oscillates* and never
converges (5303: ~8 M dpll steps, depth 483, still times out). The machinery
that should help — Luby restarts, VSIDS, phase saving — already existed but was
gated off and "recovered 0", because two things were missing:

1. **Unbounded no-good store.** `learn_cap` defaulted to 2 000 000 and
   `check_nogood` runs on *every* DPLL step over the watch lists, so the store
   itself made each step super-linear. Added **size/quality-based DB reduction**
   (`maybe_reduce`): once the store passes `reduce_at` (30 000), keep all "glue"
   (size ≤ 2) lemmas plus the shortest half and rebuild the watch index. Sound —
   a no-good is an entailed lemma, so dropping it only loses pruning.
2. **Pure-Luby restarts fight the deep ∃-chain cache.** A fixed schedule
   restarts mid-chain and discards the conditional pseudo-model cache, forcing a
   full re-walk. Replaced with a **Glucose dynamic restart** (`note_conflict`):
   restart when the *recent* conflict quality (proxied by reason size, smaller =
   better) is materially worse than the global average — the oscillation
   signature — **unless the search is currently deep** (the blocking rule: it is
   building a large model, so do not throw the deep chain's cache away just as it
   converges). Driven off *every* resolved conflict, tainted or not, so it
   engages on the imposed-disjunction (∀+⊔) family where global learning rarely
   fires; VSIDS activity + phase saving still accumulate across restarts to
   redirect the fresh search.

`KM_TAB_CONV=1` bundles the stack (VSIDS + phase + dynamic restart + reduction);
individual flags (`KM_TAB_DYNRESTART`, `KM_TAB_REDUCE`, `KM_TAB_VSIDS`,
`KM_TAB_PHASE`, tunables `KM_TAB_DYN_MARGIN`/`_BLOCK`/`_WIN`, `KM_TAB_REDUCE_AT`)
still override. All of it is pure search-order / redundant-lemma management — it
cannot change the SAT/UNSAT verdict — so no Lean re-cert. Reached in the pipeline
via the existing `KM_TAB_RACE` cache racer (which inherits the job env). Default
OFF pending the IBEX A/B (disjbase vs disjconv, jobs 47529537/8).

### Auto-route KM_SEQ_ORDER by DISJ_INT — self-selecting Sequoia ordering (+6, net faster, gold-clean)

Commit `9aee987`. Rather than ship `KM_SEQ_ORDER` default-on (which taxes
near-Horn onts — 6423 went 6 s → 126 s forced), the engine now decides per
ontology. `Reasoner::saturate` computes **DISJ_INT** (does any clause head hold
≥ 2 concept literals with ≥ 1 internal/normaliser definer?) and calls
`calc::set_seq_order_auto`, enabling the Sequoia definer ordering only when
DISJ_INT ≥ 1. Env still wins: `KM_SEQ_ORDER` forces on, `KM_NO_SEQ_ORDER` forces
off. Both orderings are complete (named concepts stay mutually incomparable
either way), so the router only selects the faster validated regime — no Lean
delta beyond the definer-ordering follow-up already noted below.

Why DISJ_INT is the right feature (`results/seqorder-routing-20260615.txt`,
full-corpus DISJ_INT × regression wall-deltas): `KM_SEQ_ORDER` only changes
derivation when same-term literals include internal definers, so it helps exactly
the onts with definer-disjunctions and merely adds `is_internal` overhead on the
rest. The rule keeps all +6 recoveries and 7/11 speedups, avoids 27/28 slowdowns
(incl. the 6423 +120 s outlier, DISJ_INT = 0 → off); only 18/540 passers route on.

Confirmed two ways on IBEX (new binary, 83 cargo tests pass):
- **Auto sweep, no env flag** (47522857, 587 onts): **546 MATCH, 0 DIFF**,
  gained the same +6 (5107 6246 6682 10908 11016 11291), lost none — set
  *identical* to forced-on. `results/auto-route-confirm-20260615.txt`.
- **Same-sweep base(forced-off) vs auto A/B** (47523500, 2×587, same nodes):
  base 540 / auto 545 MATCH, both 0 DIFF, lost none; on the 540 both-pass onts
  **auto is net −24.6 % wall** (1968 s vs 2610 s) — it captures the
  disjunction-ont speedups while routing pure-Horn onts off (6423 back to 13 s).
  10908 (~190 s) is borderline: ok in the dedicated sweep at 133 s, timed out
  under the heavier 2-arm contention here; base misses it too, so not a
  regression. `results/auto-route-AB-20260615.txt`.

Combination round 2 (47521666, `results/combo2-20260615.txt`): `seqorder` ×
{corecap, earlyunsat, unitsfirst, split, tabrace} recovered **0** of the 29
hardest remaining onts — the residual (disjunction-convergence + throughput
memory) is algorithmically hard, not reachable by composing these performance
levers. (The memory levers do reduce RSS — corecap/units/split flip 15491/10860
memout→timeout — just not enough to finish.)

Deploy: the auto-routing binary is the deliverable (no config change needed —
auto is the default). ws was down this session, so it was built on IBEX; a
production rollout means deploying the rebuilt binary to unimatrix and a
confirmation sweep.

### KM_SEQ_ORDER regression sweep: +6, zero regressions, gold-clean (deploy gate PASSED)

The portfolio (below) found `KM_SEQ_ORDER` recovers +6 onts. Before deploy, the
open risk was whether the Sequoia ordering regresses any currently-passing ont
(memory had it OOMing 5303). Regression sweep (IBEX job 47520358, 1174 jobs = 2
arms × 587 gold onts, 240 s / 20 GB, `KM_ABSORB=1`; raw =
`results/regress-seqorder-20260615.txt`, script `…-20260615.sbatch`):

| Arm | GOLD=MATCH | NOSIG | DIFF (unsound) |
|---|---|---|---|
| base       | 540 | 47 | 0 |
| seqorder   | 546 | 41 | 0 |

- **GAINED** (seqorder ok, base not): 5107 6246 6682 10908 11016 11291
- **LOST / regressed** (base ok, seqorder not): **NONE**

`KM_SEQ_ORDER` **strictly dominates** base on the full gold corpus: +6, 0
regressions, 0 unsound (every one of its 546 answered onts is byte-identical to
Konclude). 5303 stays a non-ok in both arms (it is in neither MATCH set), so its
known OOM is not a regression. This is the strongest validation available — not
just "no regression vs KM base" but "matches the gold reasoner on every ont it
answers." **Verdict: deploy `KM_SEQ_ORDER=1` in the production config** (expected
554 → 560 on the unimatrix pipeline; production sweep validates at scale).

Soundness/completeness note (`engine/src/calc.rs:481`): `KM_SEQ_ORDER` keys the
literal order on named-vs-auxiliary (Sequoia's `ContextLiteralOrdering`): named /
query concepts stay mutually incomparable at the bottom (the unrestricted
`CompletenessProp` regime the Lean proof certifies, so the forward `⊤→B(x)`
readout remains complete), and only internal definers are totally ordered above
(ordered resolution, resting on Sequoia's published SROIQ-classification
completeness). The definer-ordering restriction is the one piece not covered by
KM's current Lean proof; a follow-up Lean cert of ordered resolution on definers
is warranted, but the corpus-wide gold-clean result is decisive empirical backing.

### Candidate portfolio vs the 36 failing onts (branch `portfolio-candidates`, IBEX)

Method (user-directed): instead of deep-diving one improvement, implement several
gated candidates in one binary and race them — and the existing flags — against
the exact failing set on IBEX, gold-compared at 240 s / 20 GB, then combine the
winners. Self-validating: a wrong arm shows as GOLD=DIFF, never a false win.

Failing set = the 36 onts where Konclude=ok but KM≠ok in sweep 6524 (554 ok / 34
timeout / 2 memout): 10621 10702 10860 10908 11016 11291 11460 1194 12141 12653
14817 15491 15516 15672 15803 1603 2669 3215 4604 4669 5107 5303 541 6246 6682
6934 7246 7499 7581 7914 8737 9024 9540 9635 9663 9724.

New gated candidates (all default OFF/inert; commit `31764e0`):
- `KM_CORE_CAP=K` — cap the central successor core size; excess fact triggers
  ride back as `p→p` hypotheses (completeness-safe), bounding the core-growth
  cascade (the shared root cause of the throughput and disjunction blow-ups).
- `KM_SEED_FROM_SUBSET` — seed a grown-core successor from its (subset-core)
  predecessor-in-the-chain instead of re-deriving; sound, fixpoint-preserving.
- `KM_TODO_UNITS_FIRST` — work off empty-body (fact) clauses first; confluent.
- `KM_EARLY_UNSAT` — clear a context's todo once it derives ⊥ (subsumes all).

Portfolio arms (14): base, corecap4, corecap8, seedsubset, unitsfirst,
earlyunsat, combo(all 4), nocentral(ST), highcap(MSG_CAP=200M), split, seqorder,
notrigskip, threads16, tabrace(cache tableau).

**Results (IBEX job 47519642, all 504 jobs complete; raw =
`results/portfolio-20260615.txt`, script = `results/portfolio-20260615.sbatch`):
9 GOLD=MATCH, 0 GOLD=DIFF (zero unsound across the whole grid), 495 NOSIG.**
6 distinct onts recovered out of 36:

| Ont | Recovered by | Fastest wall | Base |
|---|---|---|---|
| 5107  | seqorder, combo, unitsfirst | 28 s  | timeout |
| 6246  | seqorder (137 s), tabrace (31 s) | 31 s | timeout |
| 6682  | seqorder | 24 s  | timeout |
| 10908 | seqorder | 197 s | timeout |
| 11016 | seqorder | 1 s   | timeout |
| 11291 | seqorder | 1 s   | timeout |

Per-arm recovery count: **seqorder = 6** (all of them), combo = 1, unitsfirst = 1,
tabrace = 1 — and every non-seqorder win is a subset of seqorder's. So the entire
portfolio collapses to a single lever: **`KM_SEQ_ORDER` recovers +6, gold-clean.**
The four new candidate flags (corecap/seedsubset/unitsfirst/earlyunsat) recover
nothing seqorder doesn't, and corecap/highcap/threads16/notrigskip recover 0.
`seqorder` also flips 2 base memouts into the converged set (base: 2 memout / 33
timeout → seqorder: 1 memout / 6 ok / 29 timeout), so total-order resolution both
bounds memory and converges faster on these. 11016/11291 finish in 1 s, meaning
base's per-context ordering was the entire problem there, not the instance size.

`KM_SEQ_ORDER` overturns the prior 6246 verdict (memory had it as a "genuine
timeout, not recoverable"; total-order resolution cracks it at 137 s, 31 s under
the cache-tableau race). 8737 reports STATUS=error in every arm — it is a giant
absent from the IBEX corpus (already `ok` in production via `elc`), not a failure.

Caveat before deploy: `KM_SEQ_ORDER` is known to OOM 5303, so it cannot go
default-on without a regression check on the 554 currently-passing onts. Next step
is a full-corpus sweep with `KM_SEQ_ORDER=1`; if it regresses passers it ships as a
router/race (run on the failing tail only, additive-by-construction like
`KM_ABSORB_PORTFOLIO`), otherwise default-on. Either way the +6 are sound (every
recovery is byte-identical to Konclude gold).

Why this replaced the shelved single-candidate work: the shared-successor parallel
strategy was **measurement-falsified** this session (`KM_CTXSPLIT` diagnostic,
commit `2674a11`). On 9663 the clause arena is only 6–8 % of memory; ~half is
per-context `head_indexes` across ~79k contexts, and single-thread central exceeds
20 GB at convergence (115 GB at 4M messages), so query parallelism only multiplies
per-context memory. The cluster is intrinsic-scale, not parallelizable-duplication.

### Absorption portfolio deployed + validated: sequential plain/absorbed (545 → 554, gold-clean)

`KM_ABSORB_PORTFOLIO` (in `owl_classify.py`, gated; enabled in the `kmpf` sbatch
alongside `KM_ABSORB=1` and the `ofn-absorb` frontend) runs the absorbed clause
set as the primary and, *sequentially* (one engine resident at a time, to respect
the 20 GB memcap), probes the plain clause set first for `KM_ABSORB_PROBE_S` (8 s)
to catch the absorption-cliff cases before committing to the absorbed run. A
concurrent race is ruled out by memory: legitimate absorbed runs already reach
~18 GB, so a second engine alongside blows the cap (the concurrent variant caused
7 memouts in cancelled sweep 6338).

Validation sweep **6524** (sequential portfolio) vs the 545 baseline:
**554 ok / 34 timeout / 2 memout**, gold table **554 agree / 0 unsound /
0 incomplete / 0 both** — fully gold-clean at corpus scale. **+10 recovered**
(1340, 2397, 3905, 4205, 6212, 7775, 12698, 14450, 16303, **16444**); **−1
regressed: ore_ont_6246**. Net **+9 (545 → 554)**.

6246 is the lone miss and the gap to the intended +11/−0: its plain run is
sub-second on an idle node but pathologically slow under contention, and the
8 s wall-clock probe landed on a busy node (node007), missed, took the absorbed
path, and blew to 18.6 GB / timeout. The probe is wall-clock so it is node-load
sensitive; the clean fix is a cheap static plain/absorbed router (decide from the
clause set, not from a timed race) rather than widening `KM_ABSORB_PROBE_S` (which
would delay the genuinely absorbed-only onts). The 2 memouts (10860, 15491) were
already not-ok in the baseline, not regressions. The portfolio is verdict-equal by
construction (absorption is equisatisfiable; whichever clause set answers first is
sound + complete).

### Frontend absorption: polarity-gated definitional clausification (+10 ORE coverage, 545 → 555)

`KM_ABSORB` (default off) extends the clausifier's polarity pre-pass to And/Or/Not
definers and emits only the definition direction the concept's polarity needs
(Plaisted-Greenbaum): `Q → C` only when C occurs positively, `C → Q` only when it
occurs negatively; unseen concepts (e.g. ABox assertions) keep both directions.
This drops, at the source, the unguarded excluded-middle disjunction `⊤ → Q ∨ A`
emitted for every reified negation that never appears on a subclass LHS (the
disjointness idiom `X ⊑ ¬A`), and turns an LHS disjunction into Horn rules.

Measured (`ofn`, on vs off): ore_ont_1340 104 → 0 disjunctive heads, 3905 106 → 0,
14450 106 → 0 (fully Horn); residual disjunctions are genuine RHS disjunctions and
are untouched (5303 38 → 37, so 5303 still times out — needs CB ordered resolution).

Validation sweep 6304 (`KM_ABSORB=1`, tableau race off) vs the 545 baseline:
**555 ok / 34 timeout / 1 memout**, gold table **0 unsound / 0 incomplete / 0 both**
(verdict-preserving confirmed at corpus scale — the synthetic definers are never
query targets, so their polarities are fixed by the ontology). 11 recoveries
(1340, 3905, 14450, 12698, 16303, **16444 the long-standing memout**, 2397, 4205,
6212, 7775, **8737 a giant**); 1 regression: **ore_ont_6246** goes 0.35 s/78 MB →
18.5 GB OOM/timeout — dropping the (PG-redundant) AND def directions on a DOLCE-
style covering+disjointness TBox perturbs the CB engine into a blow-up. Net +10.
Kept gated pending a safe deployment (absorbed/plain portfolio for +11/-0, or a
fix for the 6246 cliff) — see memory `project_km_absorption`.

### Tableau Tier-1 search heuristics: VSIDS + phase saving + Luby restarts (gated; not a coverage win)

`KM_TAB_VSIDS` / `KM_TAB_PHASE` / `KM_TAB_RESTART` (all default off) add CDCL-style
search control to the label-caching tableau's per-node DPLL. Pure decision-order /
redundancy, so no Lean re-cert; 2313 stays byte-identical under every combination.
Empirically they reduce distinct-seed count ~26 % and learn 5× more no-goods on
ore_ont_5303 but recover none of the 7 cache-eligible ORE timeouts: their wall is
the ∃-chain seed-space explosion (depth ~483, tens of thousands of incomparable
successor labels), not per-node propositional search. Kept as gated infrastructure;
the live-disjunction family needs disjunction reduction at the source (absorption,
above) or CB-side ordered resolution.

### CB-vs-tableau race hardened: provably zero-cost to the engine

`_race_cb_vs_tableau` now starts the engine first at full cores and spawns the
tableau lazily off the critical path (`KM_TAB_RACE_DELAY`, default 30 s) at
`nice 19`, with robust cancellation. An ontology the engine finishes within the
delay pays zero tableau cost. (A faithful same-node/same-binary A/B showed the
prior race was already net-neutral on the sweep, exonerating it as a regression
cause; the apparent 18-ont drop vs the stale 564 baseline was the Jun 12-13
correctness commits, not the race.)

### Direction C cache path: taint-aware learning + incremental pruning + pseudo-model caching (recovers ore_ont_2313)

Profiling the label-caching tableau (`KM_TAB_CACHE`) on the live-∀+⊔ family
(ore_ont_5303) pinned the wall: a deep ∃-chain (∃-depth 96 → 226+) of
*incomparable* node labels, where (a) no-good learning was disabled at exactly
those nodes and (b) blocking-SAT seeds were recomputed endlessly (cache stuck
~200 against 100k+ seed evaluations). Four sound, gated optimisations, validated
set-identical to the trusted `expand_inc` on 19 in-fragment ORE ontologies (0
wrong answers, 0 panics); commits `dbb474a`, `8231873`.

- **Taint-aware global learning at imposed nodes** (the key algorithmic lever).
  Learning was gated to `key.imposed.is_empty()`, which switches it off at every
  deep ∃-chain node (all carry imposed universals). Replaced with per-literal
  taint propagation in `close_dep`: a derived literal is tainted iff its
  derivation used an imposed (node-specific) clause, and a conflict is learned
  globally iff its whole derivation is untainted (provable from the TBox alone) —
  sound even under imposed constraints, which a coarse "any imposed fired" flag
  would wrongly forbid. `succ_conflict` and `first_disj` report taint;
  `local_search` threads it. On 5303 this breaks the hard-stop at ∃-depth 96 and
  the search advances to 144+ (no-goods 166 → 800+).

- **Pseudo-model caching of blocking-SAT verdicts.** The `used: bool` blocking
  flag became `block_level: usize` = the shallowest stack level any blocking in a
  subtree relied on (`blocked()` returns the deepest blocking ancestor for
  locality). (1) *Self-contained*: a subtree that only blocks on itself-or-deeper
  (`block_level >= own level`) is a self-contained finite cyclic model → cache
  unconditionally. (2) *Conditional*: a seed satisfiable only by blocking on an
  ancestor at level i is cached in a `cond` map valid while that ancestor is on
  the stack (purged on its pop) — every lookup then happens inside the ancestor's
  subtree, which is discarded if it fails. This caches the deep chain whose
  verdicts depend on a stable shallow ancestor, turning re-search into hits.

- **Incremental eager ∃-pruning** (`KM_TAB_EAGER`, default on). The eager
  successor check ran ~59 `build_succ` calls at every one of >1M DPLL steps. A
  step adding no *trigger* literal (one that can change an obligation or fire a
  universal) leaves obligations + successors unchanged, so the rescan is skipped.
  Plus a per-role uni index for `build_succ`. ~1.77x throughput on 5303.

- **Disjunct ordering** (`KM_TAB_ORD`, default 0 = program order). Floats vacuous
  `∀r.L` markers first (`ORD=1`). Measured: program order beats the shallow-model
  bias on 5303 (depth 363 vs 96); pure reordering, set-identical.

**Results (cache path, ord=0):** RECOVERS **ore_ont_2313** — a live-∀+⊔ family
timeout — finishing with 13967 subsumptions **byte-identical to the Konclude gold
signature**. Recovers ore_ont_2066 and ore_ont_5089 (previously timed out on the
cache path). 5303 runs ~3x faster (2.5M → 8M DPLL/280s, ∃-depth 483) but still
does not finish — the search accelerates and deepens yet oscillates rather than
converging (590k no-good hits); 1603, 12141 also still time out. The family is
not fully closed within budget: the residue is Konclude-grade search control, not
a missing soundness/completeness mechanism. Diagnostics: `KM_TAB_HB`,
dpll/depth/cache counters. `engine/py/tab_emit.py` emits a cached TInput from an
ontology for standalone cache-path tuning.

### Direction C: label-caching (global-caching) tableau (`KM_TAB_CACHE`, gated OFF)

A from-scratch rewrite of the tableau's non-careful (ALCH, no inverse / number /
nominals) path from a single global DFS over one shared completion graph into a
**label-keyed global-caching** decision procedure (Goré–Nguyen). The motivating
fact: in ALCH without inverse roles, a node's satisfiability depends ONLY on its
concept label, so a label proven (un)satisfiable stays so wherever it recurs — the
result caches across every node AND across every classify query. `expand_inc`'s
no-good learning could not exploit this because its no-goods were over node-
INSTANCE `(node, literal)` decisions (commit 16ec50b, measured insufficient).

Design (in `tableau.rs`, behind `KM_TAB_CACHE`; `build_cprog` falls back to the
complete `expand_inc` on any clause outside the recognised shapes, so soundness is
never at risk):
- **Two levels.** Level 1 (per node, transient, never cached): a propositional
  DPLL over the node's disjunctions. Level 2 (cached across nodes + queries): the
  satisfiability of each ∃-successor *seed* (its filler plus the universals
  propagated onto it), keyed by `CKey`.
- **`∃r.C ⊑ D` internalisation.** The someValuesFrom-on-LHS clauses
  `r(x,y) ∧ C(y) → D(x)` (82 of them in ore_ont_5303) become the disjunction
  `D ⊔ ∀r.¬C`, the universal disjunct represented as a synthetic marker concept
  carrying a `Uni` that pushes `¬C` to the node's r-successors when chosen.
- **Sound cycle handling without an SCC pass.** UNSAT seeds are always cached
  (sound: unsat under optimistic blocking ⇒ unsat in every context); a SAT verdict
  is cached only when its witness used no on-stack blocking (`used == false`) — a
  genuine finite model, sound to reuse anywhere.
- **Eager ∃-pruning** (every active obligation's successor checked at every DPLL
  level, sound because a partial node-set imposes fewer universals), **subset
  blocking** over the ancestor stack (sound GFP blocking for ALCH; Dickson's lemma
  bounds every ∃-chain), and a **semi-naive indexed `close()`** (Horn closure fires
  only clauses a newly-derived literal triggers; ~50× over the naive scan).

**Correctness validated:** 16 tableau unit tests pass through the cache path; on 5
real ALCH ORE ontologies (ore_ont_11949/9509/10309/13503/2485) the cached
classification is **set-identical** to the validated `expand_inc` output (132 / 81
/ 6 / 113 / 1 subsumptions). No regression to the default build (66 + 16 tests).

**Conflict-directed backjumping + label-based no-good learning (per-node DPLL).**
`local_search` now tracks, for every derived literal, the set of source concept
literals (seed-base + disjunction decisions) it depends on (`cdep`, maintained on a
trail so branches undo in place instead of cloning the working set). On a clash —
complementary pair, ⊥-clause, or an unsatisfiable ∃-successor — the conflict is
that source-literal reason. When asserting a disjunct `d` yields a conflict not
mentioning `d`, the choice was irrelevant and the search backjumps past the whole
disjunction. When every disjunct of a node fails, the resolved conflict
(`guard ∪ ⋃(conf_i \ {d_i})`) is learned as a no-good. Crucially these no-goods
range over CONCEPT LITERALS, not node instances, so one no-good prunes EVERY node
whose label contains it — the cross-node generalisation the earlier
`(node, literal)` learning (16ec50b) lacked. Learning is restricted to nodes with
no imposed clauses (where the derivation is node-independent), keeping it sound.
Validated: 16 tableau tests + the 5 real ALCH onts still set-identical to
`expand_inc` (a trail-undo bug that briefly produced unsound extra subsumptions on
ore_ont_9509/10309 was caught by the A/B and fixed — a clashing literal must be
trailed before the early return). Measured on ore_ont_5303: learning fires hard
(134 no-goods, ~9.7k prune hits) yet the ontology still times out — the search
backtracks through an exponential per-node region at ∃-depth ~226 that learning
prunes but does not eliminate, and smaller no-goods (`KM_TAB_LEARN_MAX=64`)
generalise better than large ones. The production-stack optimisations are in place
and sound but do not close this family within budget; this is the 5th technique to
reach the same wall.

**Recovery of the live-`∀ + ⊔` timeout family = 0** (honest negative result). On
ore_ont_5303 the checker builds a genuinely deep ∃-chain (>1000 successors) whose
labels are pairwise incomparable, so subset blocking rarely fires — the same
deep-model wall that already makes 5303 a timeout for `expand_inc` itself. The
per-node propositional search (120 disjunctions on the ⊤ node) is partly tamed by
eager pruning but the combined depth × width is not. On three other ALCH onts
(8937 / 1420 / 4856) the cached path is *slower* than `expand_inc` (deep-recursion
+ eager re-checking underperform the global DFS), so it is not a strict win and
stays gated OFF. The architecture is sound, validated, and the foundation for a
caching tableau; closing the gap to Konclude on this family needs the full
production-reasoner stack (dependency-directed backjumping + label-based learning
inside the per-node DPLL, smarter blocking), a multi-session engineering effort
rather than an algorithmic gap. This is the 4th approach (CB resolution, CB
splitting, tableau no-good learning, caching tableau) to hit the same wall on this
family; KM stays sound + complete on everything it finishes.

### Direction B: disjunction case-splitting (`KM_SPLIT`, increment 1, gated OFF)

The algorithmic lever for the live-`∀ + ⊔` timeout family (the largest timeout
group, out of parallelism's reach). Design: docs/DISJUNCTION-SPLITTING.md.
Instead of unrestricted resolution on incomparable disjunctions (the blow-up),
classify a query by semantic case splitting: branch on a derived fact-disjunction
`⊤ → l1(x) ∨ … ∨ lk(x)`, intersect the forced units over the open branches, and
close a branch on `⊥`. Each branch runs the tame ordered-resolution closure (a
per-thread `BRANCH_ORDERED` total order); the fallback runs the complete
(unordered) regime — ordered resolution alone is incomplete (the `KM_ORDERED_ALL`
verdict), so the two must be separated per-run, not by a process-global flag.

`classify_assume(query, assume)` runs a branch closure on a fresh engine
(isolation by construction) and reads `ClosureFacts` (forced units, split-point
disjunctions, `⊥`). A **conservative completeness guard** sets `foreign` →
fall back to the complete default engine whenever ANY context holds a
disjunction that is not a query-context body-empty concept-on-x fact-disjunction
(a conditional/role/equality disjunction, or a successor-context disjunction):
the total order could hide a forced unit there and the propositional-on-x driver
does not split it. So `KM_SPLIT` is **SOUND + COMPLETE on every ontology** — the
recovered fragment is the queries whose only nondeterminism is concept
disjunctions on `x` over Horn successors; everything else falls back.

Validation (66+16 tests; A/B vs the default engine):
- **14/14 byte-identical** on the finishable small onts (the guard only ever
  increases fallback, and fallback == default).
- **ore_ont_13383: identical**, where split fully classifies all 368 queries
  with **0 fallback** — the splitting itself (not the fallback) yields the
  correct complete answer on a real named-disjunction ontology.
- Honest correction: an earlier pre-fix run appeared to "solve" 5107 — that was
  the incomplete ordered *fallback* finishing fast with WRONG answers; with the
  per-run ordering fix 5107 correctly falls back to the complete engine.
- **Recovery on the disjunction timeout family: 0** (5107, 5303, 12698, 2313,
  …). Their hard nondeterminism is at the successor/conditional level, so they
  either fall back (→ complete-engine timeout) or the per-branch closure itself
  times out. Recovering them needs **structural splitting** — splitting
  disjunctions inside successor contexts and conditional disjunctions, with
  branch-scoped messaging — which is increment 2 (the genuinely multi-session,
  Lean-cert'd core). Direction A (ordered + selection + residue readout) layers
  on increment 2.

Increment 1 lands the correct splitting machinery and the soundness+completeness
guard; it is a no-op on the benchmark (falls back on the hard family) and stays
default OFF.

**Increment 2 — structural splitting (`d57e30d`).** Generalises the split from
query-root fact-disjunctions to disjunctions in ANY context, keyed by the
context's core (`branch_decisions: core → assumed disjunct facts`, seeded when a
context with that core is created; cores are deterministic given the decisions,
so the same successor context arises and gets the same seed across the
fresh-engine-per-branch runs). This is how a disjunct is assumed in a SUCCESSOR
context — the structure the live-`∀ + ⊔` family actually has (`A ⊑ ∀R.(C ⊔ D)`).
SOUNDNESS guard `chain_unique_contexts`: split only contexts reachable from a
root by single successor edges — the central strategy merges contexts by core,
so a context reached by ≥2 edges represents successors that could pick disjuncts
independently and a shared split would force them to agree (unsound). Everything
else (non-chain-unique, role/eq/non-central disjunctions) falls back.

Validation: 66+16 tests; **14/14 byte-identical** A/B; 13383 identical. SOUND.
Recovery on the timeout family: still **0**.

**Increment 3 — unit-propagation mode + the measured ceiling of lazy splitting
(`079da53`).** The Hyper resolvent builder, under the split regime, suppresses
resolvents that combine ≥2 derived disjunctions (the fact×fact multiplication),
so a branch's per-context clause population stays tame and exhaustive splitting
recovers the suppressed derivations. Sound (14/14 A/B; 13383 identical, full
split / 0 fallback). But it still recovers **0** of the timeout family, and the
node-rate + fixpoint instrumentation shows WHY — two failure modes, both fatal
to *lazy* splitting (saturate to fixpoint, THEN read + split disjunctions):
- 5303/5107/12698/10702: the per-query closure (saturate + inter-context
  message fixpoint) does not complete (<100 split nodes, no progress markers in
  40 s) — the blow-up is in computing the closure ITSELF, before any disjunction
  is available to split. Splitting on top of a closure that never finishes can't
  help.
- 2313: the split loop completes but all 1688 queries fall back (disjunctions in
  non-chain-unique contexts, which the soundness guard refuses to share-split) →
  the complete default engine then times out.

Conclusion: recovery requires splitting **interleaved** with saturation (decide
before the closure explodes) — an incremental decision trail with backtracking —
which fights the monotone append-only arena (retraction). That architecture is a
hypertableau, and the measurement **tilts the Direction C verdict toward a
dedicated/standalone tableau** rather than retrofitting interleaved retraction
into the CB engine. Increments 1–3 land the sound splitting machinery + the
unit-prop component a future interleaved version reuses; all gated `KM_SPLIT`
OFF, no benchmark change.

### Parallel-speed work: dynamic query scheduler (landed) + the parallelism ceiling

Speed push aimed at the timeout tail, learning from Konclude (whose two main
speed sources are aggressive parallelism + lazy tableau-with-caching for
nondeterminism). Findings, with a thread-scaling probe (job 6227, node005,
KM_THREADS ∈ {1,8,16}, 480 s / 220 GB) partitioning the failures by family:

**Lever 1 — dynamic work-stealing query scheduler (LANDED, `7bc8611`).**
The old parallel path split the named concepts into `threads` static
contiguous chunks, one fixed engine each; when the hard query concepts cluster
in the named ordering they land in one chunk and serialise the whole run
(measured on ore_ont_12141). Replaced with `threads` long-lived engines
draining a shared atomic cursor in guided-size grabs (large early for low
contention + intra-engine cross-query context sharing, shrinking to 1 at the
tail), so a finished worker steals the next. Pure scheduling change — each
engine is independent and a query's subsumers don't depend on co-classified
queries (run_for contract), so the partition-independent union is confluent:
no Lean re-cert. `KM_STATIC_SCHED` restores the old path for A/B. Validated:
66+16 cargo tests; subsumptions byte-identical across KM_THREADS=1 / dynamic-8
/ static-8 on 8 onts (16461, 16076, 7270, 7482, 10019, 8169, 13018, 9635).
Also split `apply_pred` into `pred_payload` (reads only the immutable sender)
+ `apply_pred_payload` (mutates only the target) — output-neutral, isolates
the one sender/target aliasing read as a precondition for a future parallel
message-apply phase.

**Lever 2 — intra-saturation parallelism: scoped, then shelved as low-ROI.**
Konclude parallelises the saturation itself; KM only parallelises *across
queries*. The missing piece (concurrent context saturation) is the only lever
for "one giant saturation" onts that query-parallelism can't split. But two
facts make it a poor investment under the real benchmark limits (240 s, 20 GB):

- *Cost:* the saturation core touches the shared arena + intern tables
  directly across ~70 sites (only 6 are the `&[ContextClause]` slice
  signatures; the rest are `saturate`/`add_clause`/`hyper`/`intern_cc`/
  `cc_find` reaching `self.cc_arena` directly). True parallel saturation means
  parameterising that whole core over an arena+intern abstraction (each worker
  sees committed-global ++ its-own-new clauses) or a locked concurrent context
  graph — a multi-session, Lean-adjacent refactor needing iterative validation.
- *Payoff (probe 6227 + memory facts):* the speed-recoverable set is ~1 ont.
  - 12141 + the disjunction family: timeout at 1/8/16 threads, and 8/16
    threads **explode to ~204 GB** — parallelism-resistant *and*
    memory-explosive; needs the algorithmic lever (ordered resolution /
    tableau / BCP), not threads.
  - 16444 (59 GB) and 9724/GALEN (27 GB): both **over the 20 GB memcap**, so
    they are memouts regardless of speed.
  - 16303: th=1 and th=16 both timeout at an **identical 4.93 GB peak** — the
    textbook family-B signature (query-parallelism completely inert; one giant
    saturation). The lone genuine intra-saturation target: fits the memcap but
    needs ~8–10× scaling to clear 240 s.

  Conclusion: bank Lever 1; **shelve Lever 2** (multi-session core refactor,
  memory-neutral, reaches ~1 ont); the productive next lever is the
  disjunction family's algorithmic fix (the largest timeout group, provably
  out of parallelism's reach).

### Sweep 6016: the first fully clean correctness table (datatypes included)

Full sweep with the datatype layer + chain-domain default + Phase-2 engine
(binaries `ofn-dt` / `kobayashi-marust-p2`): **545 ok / 45 timeout /
1 memout; vs Konclude gold 545 agree / 0 incomplete / 0 unsound /
0 both-disagree** — every completed ontology byte-equal to gold, with no
exclusions (ore_ont_6999's datatype gap closed). Zero status regressions vs
sweep 5976 and two recoveries (ore_ont_2397, ore_ont_8737 timeout → ok), so
the new clauses cost nothing net. The 3524 giant's stdout-runaway recurred
mid-sweep and is now fixed at the root (`KM_EMIT_CLAUSES` gating below).

### Nominal-mode r-Pred announcement guard (10594 livelock fix)

The Phase-2 per-source r-Pred path let body-empty ground clauses pass the
body-discharge check vacuously, spraying every ground fact to every context
with a root edge (ore_ont_10594, ~1900 individuals: 3.5M+ Pred messages,
ok → timeout under `KM_NOMINALS`). Restored the announcement guard (an edge
per mentioned individual) with additional nominals (id ≥ `nom_base`) exempt —
they are exactly what Nom conclusions carry and what no context can have
announced. 10594: timeout → 192 s, now faster than the Phase-1 engine on the
same host with identical published output.

### Datatypes: data-property axioms + a concrete-domain oracle

Closes the datatype gap (the last incomplete-vs-gold ontology): ore_ont_6999
is now byte-equal to gold — `Distortion_Type_Affine ⊑ =2 affc2` with
`Functional(affc2)` is correctly unsatisfiable. Two layers, both frontend
(no calculus change, no Lean re-cert needed):

1. **Axiom translation** (`parse.rs`; previously every `Data*` axiom was
   dropped): functionality → role functionality, sub/equivalent/disjoint
   data properties → the role counterparts, ranges → `∀p.__dt__D`,
   `DatatypeDefinition` → concept equivalence. Unqualified data cardinalities
   now count ALL successors (`⊤` filler — the old `__dt__val` filler made
   `≤ n` blind to `DataHasValue` successors). Complex ranges are keyed by
   canonical text (one shared `__dt__opaque` could invent subsumptions
   between different facet restrictions) and typed literals are re-glued
   with their `^^datatype` / `@lang` suffix (the tokeniser splits them off,
   which collapsed same-lexical different-type values).
2. **Pairwise oracle** (`frontend/datatypes.rs`): for the `__dt__` concepts
   occurring in the clause set, decide — per the OWL 2 datatype map — value
   membership, value (in)equality (exact rationals across the decimal tower
   and dyadic float/double, strings, booleans), range subsumption and
   disjointness (integer-tower bounds, string-family tower, partition
   disjointness, interval separation), and finite covers (boolean, DataOneOf,
   small integer intervals): `__dt__D(x) → ⋁ __dt__val__vᵢ(x)`, which with
   value disjointness gives finite-range counting through the engine's
   ordinary equality reasoning. Every relation is emitted as a plain concept
   clause; unknown decisions emit nothing (the old sound abstraction).
   `KM_NO_DATATYPES` disables the oracle pass for A/B.

82 cargo tests pass (5 new oracle tests). Full-corpus validation sweep
pending; built and validated on unimatrix while ws was unreachable.

### Nominals Phase 2+3: Join, r-Succ (*), the Nom rule, and Lean certification

Completes the ALCHOIQ calculus implementation behind `KM_NOMINALS` (Table 3 of
arXiv:1805.01396; design + status in `docs/NOMINALS-CB.md`):

- **Nom** (additional nominals): in the ground context, a hyper-match with
  `σ(x) = o` whose head a-equalities instantiate to `y ≈ y` / `y ≈ f(o')` no
  longer drops them as tautologies (the exact O+I+Q incompleteness) but
  replaces them with `⋁_{k} y ≈ o'_k` over fresh interned additional nominals.
  The disjunction width is `K + K''` (`K + 1` = max neighbour-variable index,
  `K''` = distinct pinned `f(o')` terms): the certified covering bound is the
  sum, and the paper's bare-`K` statement is too narrow whenever `K'' > K`.
  Budgeted (`KM_NOM_BUDGET`, default 4096) with an explicit incompleteness
  warning on exhaustion. Two enabling fixes: the ground context's Hyper now
  considers the side clause at non-side body positions (given-clause
  semantics — provably redundant elsewhere, the Nom trigger here), and the
  symmetric-group strict pruning admits the equal-`y` assignment there.
- **Join**: in-context resolution on ground atoms (cases 1+2 via new
  ground-body/bridge indexes and a `pred_local` refire on ground maximal
  heads; case 3 = provider over `x` + an `x ≈ o` bridge, fired from all three
  arrival orders).
- **r-Succ condition (*)**: pushes are blocked when a subsuming-modulo-merge
  clause shows the element may itself be a nominal (defer to equality
  reasoning).
- **r-Pred pipeline**: per-atom multi-edge discharge (different `A_i` over
  different individual-labelled edges of one source), verbatim `C_i` copies,
  and no edge requirement for head individuals — the old head filter made
  every Nom conclusion undeliverable.
- **Lean (Phase 3)**: `lean/ContextCalculus/Nominals.lean` (sorry-free)
  certifies soundness of all four rules and the grounded substitutions;
  `nom_cover`/`nom_sound` prove the covering bound and the
  conservative-extension soundness of Nom (the interpretation of the fresh
  constants is constructed).
- `owl_classify._run_engine`: the stdin writer thread raced
  `communicate()`'s flush on fast engine exits (`ValueError: I/O operation on
  closed file`); `communicate(input=…)` now owns the write.

Validation: 61 + 16 cargo tests (4 new engine-level tests incl. the paper's
Example 3 and a no-counting negative control); all six pipeline probes match
HermiT (`nom1`, `nom2`, `nom_dl8`, `nom_neg1`, `nom_unsat`,
`nom_oiq_funct` — the last is Example 3 as OWL, the first KM result that
*requires* additional nominals). Inert without individuals: every new code
path is gated on the ground context / ground atoms, and without `KM_NOMINALS`
the reasoner drops individual clauses, so SRIQ-fragment output is unchanged.
60-ontology corpus A/B with this binary pending.

### Chain-domain recognition validated corpus-wide; now DEFAULT ON

Full sweep 5976 (`KM_CHAIN_DOMAIN=1`, all 591 gold-comparable ontologies):
**543 ok / 46 timeout / 2 memout; vs Konclude gold 542 agree / 0 unsound /
1 incomplete / 0 both-disagree.** The single incomplete is `ore_ont_6999`,
whose one missing subsumption (`Distortion_Type_Affine`) is the known
*datatype* gap (identical in the old config) — within SROIQ-minus-datatypes
the corpus is now **0 unsound, 0 incomplete vs gold**, the first fully clean
correctness table. `ore_ont_11745` confirmed fixed at full scale (ok,
unsat=1592, gold-equal).

Landing: the pass is now default-on (`KM_NO_CHAIN_DOMAIN` opts out for A/B
debugging), per the completeness mandate and the disjunction-ordering
precedent. Cost vs the 5941 baseline: `ore_ont_2313` and `ore_ont_8737`
(chain-heavy; 8737 ran ~206 s before) go ok → timeout — honest resource
limits, not silent approximation.

### Frontend: role-chain recognition for pure-domain consumers (`KM_CHAIN_DOMAIN`)

Recovers `ore_ont_11745`, the last unsound-vs-gold ontology: with the flag,
full 11745 is byte-identical to Konclude gold (438277 subsumptions, 1592
unsatisfiable classes, `GO_0008046` correctly unsatisfiable). It was a genuine
unsat under-detection (HermiT-confirmed; an 18-axiom witness reduced from a
STAR module), not the parallel-pipeline artifact earlier assumed.

Root cause: `chain_clauses` / `transitivity_clauses` run inside `augment`
(frontend pass 1) and recognise a chain `R∘S⊑T` only when a TBox consumer
carries a concept on the chain target. A *pure-domain* consumer
`T(x,y) → D(x)` (from `ObjectPropertyDomain(T, D)`) has no such concept and is
added only in pass 2, so the chain feeding a domain restriction was never
recognised. In 11745, `GO_0008046` is a molecular_function (a `SubClassOf`
chain) and, via a transitive `part_of` chain plus `part_of∘ricdo⊑ridpo` with
`domain(ridpo) = biological_process`, also a biological_process; the two are
disjoint, so the class is unsatisfiable. KM reached the chain filler
(`__trans__part_of__GO_0048856`) but never composed it with the domain
restriction, so it missed the clash and emitted the class's ordinary
superclasses (scored as unsound, though KM never derived anything false).

Fix (gated by `KM_CHAIN_DOMAIN` while validated corpus-wide; reordering the
passes is blocked by the `reg.short` name-assignment byte-identity invariant):
`augment` now also returns the detected `ChainInfo`, and after
`domain_range_clauses` are built, `domain_consumer_chain_clauses` emits the
missing recognitions for pure-domain consumers of chain targets — the
`__chain__S__` recognition (any `S`-edge) plus the `R`-composition, and when
`R` is transitive the full `__trans__` up-propagation so the chain composes
across `part_of` hops. Additive and sound (only fresh recognition clauses;
standard chain unfolding, no calculus change, no Lean re-cert): off-flag output
is byte-identical. Reproducers:
`oracle/ontologies/{11745_unsat_core,chain_domain_propagation}.ofn`. Tests:
`domain_consumer_chain_recognition`, `domain_consumer_transitive_chain_recognition`.

### Nominals: grounded CB reasoning (`KM_NOMINALS`, default off) — Phases 0+1

KM's prior nominal handling replaced `{o}` with a fresh concept proxy
`__nom__o` and lifted unconditional ABox facts; sound but incomplete whenever
the singleton property matters. Minimal witness (HermiT-confirmed,
`oracle/ontologies/nom_merge_sub.ofn`): `A ⊑ ∃r.({o}⊓B)`, `A ⊑ ∃r.({o}⊓C)`,
`B⊓C ⊑ E`, `∃r.E ⊑ G` entails `A ⊑ G`, which the proxy misses (the two
successors stay distinct). 60 of the 592 benchmarked ORE ontologies use
`ObjectOneOf`/`ObjectHasValue`.

Implements the ALCHOIQ consequence-based calculus (Tena Cucala, Cuenca Grau,
Horrocks, IJCAI 2018; arXiv:1805.01396) behind `KM_NOMINALS`, mapped in
`docs/NOMINALS-CB.md`. Phase 0 (frontend): under the flag, `augment` emits the
DL7/DL8 defining clauses `⊤ → __nom__o(o)` and `__nom__o(x) → x ≈ o` plus the
ground ABox clauses, and fences ontologies with individuals off the elc path;
off-flag the output is byte-identical. Phase 1 (engine):

- Term space re-encoded to `z < y < x < o_k < f(x) < f(o)` (individuals below
  the Skolem terms, `f(o)` composites packed positionally), a pure id-space
  relabeling validated byte-identical vs the prior binary on `ore_ont_16461`
  and the cardinality probes. The order satisfies Def 3 of the calculus given
  the existing predecessor-trigger-bottom refinement.
- One ground (nominal root) context `v_r` is the only place Hyper grounds the
  central variable (`σ(x) ∈ Σo`); it is created eagerly when ground facts
  exist and holds all ground inference. Ground ontology facts seed `v_r`
  fully and every other context on demand (first clause mentioning the
  individual).
- The Su^r forms (`B(o)`, `S(x,o)`, `S(o,x)`) push their y-form to `v_r` over
  individual-labelled edges (r-Succ); `v_r`'s ground conclusions flow back
  through the existing Pred machinery (r-Pred), with an edge-coverage
  discipline that kept a naive version from livelocking. `x ≈ o` crosses an
  `f` edge as `f(x) ≈ o`, which the receiver's Eq rule rewrites into ground
  atoms. A `v_r` empty clause is global inconsistency.

All five witness probes pass (HermiT-checked): `nom_merge_sub` and the DL8
merge derive the expected subsumption, the two-distinct-nominals negative
stays underivable, and `{o}⊑B, {o}⊑C, B⊓C⊑⊥` is reported inconsistent.
Off-flag and SRIQ-path output are unchanged (every new branch is unreachable
without individuals in the clause set). Known cost on the flagged path:
ABox-heavy ontologies slow down (`ore_ont_10594` 0.6 s → 85 s) — perf and the
remaining rules (Join, the r-Succ side condition, Nom) plus Lean
re-certification are future phases before the flag can default on.

### Frontend: AtMost recognition (`≤n r.F` on the LHS could never fire)

The mirror of the AtLeast gap below, found by inspection: the AtMost
clausification emitted only the constraint direction, so nothing could ever
derive the reified Q and `≤n r.F ⊑ G` was silently incomplete (not
exercised by ORE gold so far). Fix: excluded-middle recognition — fresh NQ
with `⊤ → Q ∨ NQ`, `Q ⊓ NQ ⊑ ⊥`, and NQ ⊑ ≥(n+1) r.F (n+1 witnesses with
pairwise inequalities); a context that refutes the witnesses derives Q.
Polarity-gated (the `⊤ → Q ∨ NQ` split fires in every context): emitted for
negative or unseen occurrences, skipped only when the pre-pass proves the
occurrence positive-only. Probes: `∀r.⊥ ⊢ ≤1 r.J` (vacuous) and
functionality ⊢ `≤2 r.J` (merge-derived) both derive G; negative probes
stay sound. In-corpus clause changes are confined to current timeouts
(10702, 1194, 14817). Test:
`frontend::normalise::tests::atmost_recognition_polarity_gated`.

### Frontend: ≥n recognition clause for n ≥ 2 (the 16461 min-cardinality gap)

The clausifier (`normalise.rs`, `Concept::AtLeast`) emitted the recognition
direction of a reified `Q ≡ ≥n r.F` only for n == 1 (the plain ∃-recognition
clause). For n ≥ 2 no clause could ever derive Q, so a qualified
min-cardinality on the LHS of a subsumption never fired: ore_ont_16461's
single missing subsumption, reproduced in a 21-clause probe (`P ⊑ ∃r.J1,
P ⊑ ∃r.J2, J1⊑J, J2⊑J, Disjoint(J1,J2), ≥2 r.J ⊑ G ⊬ P⊑G`).

Fix: emit the standard contrapositive clausification `¬Q ⊑ ≤(n-1) r.F`, i.e.
`r(x,y0) ∧ F(y0) ∧ ... ∧ r(x,y_{n-1}) ∧ F(y_{n-1}) → Q(x) ∨ ⋁_{i<j} yi≈yj` —
the same clause shape the AtMost branch already produces and the engine's
Hyper + Eq/Factor machinery already reasons over (multi-neighbour-variable
bodies, equality heads). No calculus change, no Lean re-cert: only the input
clause set is completed; the emitted clause is the definitional-extension
direction of the reified Q and is logically equivalent to `≥n r.F ⊑ Q`.
(n == 0 falls out correctly as `→ Q(x)`, since `≥0 r.F ≡ ⊤`.)

The probe now derives P ⊑ G. Frontend output is byte-identical on
ontologies without min/exact-cardinality ≥ 2 (checked on 10); 27 corpus
ontologies are affected and were re-validated against gold. New tests:
`reasoner::tests::min_cardinality_recognition` (engine-level, the probe) and
`frontend::normalise::tests::atleast_two_recognition_clause`.

**Polarity gating**: the recognition clause is pure cost when the `≥n`
occurs only positively (RHS — intro direction suffices), and on
existential-rich ontologies it feeds the live-disjunction blow-up (a single
unqualified `≥5 setting-for` recognition clause on ore_ont_15672/DOLCE
doubles the pipeline wall time: the resolvent residues create new Hyper
providers, mutually incomparable under subsumption). The pre-pass
(`mark_polarity`) now records each AtLeast's polarities; recognition is
emitted unless the concept is PROVEN positive-only (negative or unseen ⇒
emit, so coverage gaps keep the complete behaviour). Even gated,
ore_ont_15672's genuinely-negative `≥5` (an EquivalentClasses conjunct)
keeps its recognition clause and the ontology joins the live-disjunction
timeout family — recovering it is the ordered-resolution workstream, not a
cardinality issue. Test:
`frontend::normalise::tests::atleast_recognition_polarity_gated`.

### Engine: symmetric-group pruning in the Hyper join

The recognition/at-most clause shape is fully symmetric in its neighbour
variables, so the backtracking join enumerated every permutation (and every
equal-term repeat) of each candidate combination — `k^n` assignments where
`C(k,n)` are distinct, ruinous for n ≥ 4. `OntologyClause` now precomputes
its exchange-invariant variable groups (pairwise swap-invariance,
union-find; transpositions of a connected component generate its full
symmetric group), flagging groups whose head carries an equality for every
pair. The join prunes assignments whose group terms are not sorted (strictly
sorted for flagged groups: an equal-term assignment makes some head equality
`t≈t`, a tautology `build_hyper_resolvent` drops). Side-clause variables are
exempt (the side clause is pinned to its body position and not
interchangeable with worked-off candidates). Output-preserving: every pruned
assignment is a permutation of a kept one and yields the identical canonical
resolvent (heads/bodies are sorted and deduped; `Lit::eq` normalises
orientation), so the derived set is unchanged — no Lean re-cert.

### Engine: central-strategy successor cores must hold facts only

With the recognition clause in place, n = 2 worked but n ≥ 3 still stalled
(probe: P with 3 pairwise-disjoint r-successors, `≥3 r.J ⊑ G` ⊬ P ⊑ G; the
real ore_ont_16461 needs n = 4). Trace: P's context correctly derives
`⊤ → A2(f1) | A3(f1) | Q` by paramodulation, but the central strategy had
pushed the disjunctively derived triggers A2(f1), A3(f1) into the successor
CORE alongside the fact A1(f1). The `[A1,A2,A3]`-core context derives ⊥, and
apply_pred conditions the push-back on the whole core — a clause
`A1(f1) ∧ A2(f1) ∧ A3(f1) → ⊥` that would have to cut TWO literals of the
same disjunction at once, which no resolution step can do. The per-disjunct
refutations (`A1 ∧ A2 → ⊥`, `A1 ∧ A3 → ⊥`) were unavailable because the
hypothesis clauses `p → p` added by apply_succ were subsumed by the
over-large core's `⊤ → p`. The legacy non-central strategy (empty cores,
pure hypotheses) does not have the bug — KM_NO_CENTRAL=1 derives G on every
probe, confirming the diagnosis.

Fix: a successor core now contains only the σ-image of FACT triggers (unit
clauses `⊤ → p(f)` in the predecessor); disjunctively or conditionally
derived triggers still travel as Succ messages (edge bookkeeping +
hypothesis `p → p` at the target) but stay out of the core, so their
consequences return conditioned on `p` alone and each disjunct is cut
individually. Context identity (`central_successor_for_core`) keys on the
fact core; hypothesis-only trigger growth keeps the same target and sends
just the new triggers. No calculus-rule change (Hyper/Pred/Succ/Eq schemata
untouched, no Lean re-cert, same category as the central-strategy landing):
cores shrink, so the context invariant (core ∧ body → head entailed) is
preserved, and every previously derived consequence is still derived — the
fact-trigger cores reproduce the old behaviour exactly on ontologies where
all succ triggers are facts (the common case: existential successors).
New test: `reasoner::tests::min_cardinality_recognition_three_witnesses`.
With both fixes the full ore_ont_16461 derives the gold-only subsumption
`Patient1 ⊑ Systemic_JIA_Patient` (≥4 hasAffectedJoint.Joint over 5
pairwise-disjoint joint successors).

### Engine: clause interning (Pred pipeline + global arena) — peak RSS −77%

KM_MEMSTATS accounting (new, diagnostics-only) on ore_ont_9944 at fixpoint
showed each derived clause stored 5+ times across the engine: per-context
`neighbor_pred` copies of back-substituted pred clauses (11.4M instances,
2.06 GB — only 388k distinct, 29x duplication), a full clause copy per
(edge, clause) in `pushed_pred`, full copies in `pred_pool`/`succ_pool` and
`clause_keys`, the `max_head` duplicate, and `Msg::Pred` carrying a cloned
neighbour core + clause per queued message (13.8M messages). On top of that,
the seeded shared closure was cloned into every context (8009 root contexts).

Two interning stages, both representation/sharing only (the derived clause
set is unchanged, so no Lean re-certification — skipping a duplicate Pred
arrival only skips re-deriving clauses `add_clause` would dedup anyway):

1. **Pred pipeline** (`228067f`): engine-level `pred_interned` table;
   contexts hold u32 ids and `neighbor_pred_seen` dedups duplicate arrivals
   (real, from a successor's pre-/post-growth contexts under the central
   strategy). `pushed_pred` keys by (edge → `pred_pool` index). `Msg::Pred`
   carries `{to, from, edge_label, pool_idx}` (24 B, no heap); the sender's
   pool entry and core are immutable, so apply-time resolution reads exactly
   the send-time snapshot. 9944: 8.50 → 4.99 GB, wall 2:58 → 2:26.

2. **Global clause arena**: `cc_arena: [Vec<ContextClause>; 2]`, content-
   interned, split by ordering domain (root / non-root — the same
   (body, head) caches a different `max_head` under the two orderings, so
   the domains are never crossed). `worked_off`/`todo`/pools become Vec of
   u32 arena ids; `clause_keys` becomes HashSet of the id (the id IS the
   content key); head indexes store ids; the shared closures seed ids
   instead of cloning clauses per context. 6.08M worked-off instances
   collapse to 193k distinct (31x). 9944: 8.50 → **1.99 GB peak (−77%)**,
   wall 2:58 → **1:56 (−35%)**, output identical (315,940 subsumptions,
   exact set match). 49+16 cargo tests pass.

This is the lever for the 9724 (GALEN) memout, which churns >82 GB
unconverged on the old representation.

### Engine: complete disjunctive case analysis (same-term literals incomparable)

The context literal ordering (`calc.rs pred_lteq`) imposed a total order on
same-term concept literals (iri id + internal-definer-low), applying the
mutually-incomparable refinement only in root contexts. That total order is
incomplete for disjunctive consequence finding: once a disjunct stops being
maximal it is never resolved, so a head disjunction never fully case-splits.
Minimal probe (CB engine): `A ⊑ ∃R.(C⊔D), C⊑E, D⊑E, ∃R.E⊑G ⊬ A⊑G` (the engine
derives `C(f)|Q_2(x)` and stalls). This is the root cause of the incomplete
disjunctive ORE ontologies (12698's `∃`-filler disjunction + transitive role).

Fix: concept literals on the same term are mutually incomparable in every
context, so Hyper fires on every disjunct and the case split completes. This
matches the Lean completeness proof, which models Hyper as resolution on an
arbitrary atom (`CompletenessProp.lean`) with no ordering assumption -- the total
order was never part of the certified calculus. Sound by construction (ordered
resolution is sound for any selection). Validated on probes + ORE 2313 / 12698
minimal cores; 65 tests green; Horn (single-head) reasoning is unaffected.

TRADEOFF (sweep 5814): genuinely-disjunctive ontologies now explore all branches,
which is heavy (12698 ~16-19 GB). About 10 ontologies regress ok→timeout/memout.
This is fundamental -- completeness on disjunctive inputs requires full case
analysis -- and is recoverable only by performance work (stronger redundancy on
disjunctive clauses, or decoupling Hyper-maximality from Succ-trigger selection),
not by weakening the ordering. `KM_DUMP_WO=1` dumps every context's worked-off
clauses (debug, env-gated). `KM_NO_PRUNE=1` disables inert inverse/role-bridge
pruning (diagnostic; pruning is sound -- disabling it does not recover the
remaining inverse-role / GALEN incompleteness, which is a separate engine gap).

### Frontend: handle EquivalentObjectProperties (was silently dropped)

`EquivalentObjectProperties(R1 … Rn)` had no parse arm in either the AST path
(`parse.rs`) or the streaming RBox builder (`rbox.rs` `rbox_node`), so role
equivalences were dropped. Every inference that bridges two equivalent roles was
lost. Minimal witness extracted from ORE `ore_ont_2313` (`ddmin`, oracle =
HermiT entails `C ⊑ D`), a 3-axiom core:

```
SubClassOf(TO_0000059, ObjectSomeValuesFrom(BFO_0000050, TO_0000056))
EquivalentObjectProperties(BFO_0000050, PPIO_0000091)
ObjectPropertyDomain(PPIO_0000091, PPIO_0000069)
⟹ TO_0000059 ⊑ PPIO_0000069
```

The existential uses `BFO_0000050`; the domain is stated on the equivalent
`PPIO_0000091`. Without the equivalence the two roles never connect, so the
domain never fires on the existential's Skolem edge. `2313` was missing 88 such
subsumptions.

Fix: expand `R1 ≡ … ≡ Rn` into pairwise both-direction inclusions. `parse.rs`
emits the AST `RoleInclusion`s (so `normalise` produces the subrole clauses that
reach the reasoner); `rbox_node` emits matching `Subrole` records (routing /
relevance / domain-range). Any inverse member fences the axiom to the CB engine.
`2313` now matches gold exactly (88 missing → 0, 0 extra). 57 ORE onts contain
the axiom; the change is sound (role equivalence = mutual inclusion) and can only
recover entailed subsumptions. Tests green.

### Correctness tail: sound datatype-ABox precheck + complex-domain clausification

Resolved the four "unsound vs gold" ontologies and recovered one incomplete one.
The headline result is that KM was never unsound on the four flagged ontologies:
they are all genuinely **inconsistent**, and the gold signatures were wrong.

**Proof the gold was wrong.** Delta-debugging (`ddmin` over the axioms, oracle =
HermiT-reports-inconsistent) reduced each of `8941` / `13912` / `15516` / `2669`
to a 2–8 axiom inconsistent core. Running those cores through HermiT *and*
Konclude directly, both reasoners report inconsistent (Konclude prints
`EquivalentClasses(Thing Nothing ...)`). The recorded gold said "consistent"
because of two benchmark-harness bugs, both fixed:
- `ore_canon.py` canonicalised Konclude's `Thing ≡ Nothing` (its encoding of an
  inconsistent ontology) into "consistent with N unsatisfiable classes". It now
  maps `owl:Thing` in the `owl:Nothing` SCC — and any `consistent=false` — to the
  uniform empty inconsistent signature.
- `ore_runone.py` recorded Konclude's exit-0-with-empty-output on a SWRL
  `DLSafeRule` parse failure (`15516` / `2669`) as a bogus "consistent". It now
  flags Konclude "All parsers failed" as `error` (excluded from comparison).
The gold was regenerated for every affected ontology.

**KM side (`frontend/data_abox.rs`).** The CB engine drops the ABox, so these
asserted-data clashes never reached saturation. A new sound precheck detects:
- range-vs-literal clash: a `DataPropertyAssertion` whose literal value-space is
  disjoint from a (possibly sub-property-inherited) `DataPropertyRange`
  (`8941`: `xsd:string` range carrying a language-tagged literal — an
  `rdf:PlainLiteral`, never in the string value space);
- functional-data clash: `FunctionalDataProperty` with two provably-distinct
  values on one individual;
- an at-most-1-driven ground individual merge (closing role assertions under
  symmetry / inverse / sub-roles and domain/range typing) feeding a
  `DataMax`/functional clash or a `DifferentIndividuals` violation (`13912`:
  symmetric `Owner` + domain `Photo` + `Photo ⊑ =1 Owner` merges two photos,
  then `Photo ⊑ ≤1 url` clashes their distinct urls);
plus an asserted-member-of-unsatisfiable-class rule (`asserted_classes` on the
ofn meta; `owl_classify` makes the ontology inconsistent when a class proved
unsatisfiable has a provable asserted member). Every clash is an OWL 2
entailment; caps degrade to "not detected" (incomplete, never unsound).

**Incompleteness.** `parse.rs` now clausifies a COMPLEX
`ObjectPropertyDomain`/`Range` on a named role as the equivalent class axiom
(`∃R.⊤ ⊑ C` / `⊤ ⊑ ∀R.C`) instead of dropping it as `complex-domain`. The
named-class case stays on the rbox path (byte-identical). Recovers `ore_ont_4827`
exactly (the olia `domain(hasCase) = Adjective ⊔ ...` chain via `∃hasCase.Self`).

**Validation.** 19 new `data_abox` unit tests; full suite green. Whole-corpus
frontend differential: clause + meta output byte-identical on every ontology
except those newly flagged inconsistent; all newly-inconsistent ontologies
confirmed inconsistent by HermiT/Konclude (zero false positives). Remaining
incomplete onts are deeper engine gaps: `16461` (1 nominal subsumption, CB drops
individuals); `2313` / `12698` / `9944` (existential-superclass `∃R.C`
propagation).

### EL completion: clone-free hot loop (recovers giant ore_ont_8737)

The `elcomplete` worklist saturation cloned a state collection on every
Sub/Edge item to satisfy the borrow checker. On the transitive ORE giants this
dominated: transitivity is encoded as NF4, so the existential rules fire on
huge predecessor and superclass sets, and each firing paid a full-set clone.
Three changes remove the per-item allocations:

- `in_edges` is `Vec<Vec<(parent,role)>>` instead of `Vec<HashSet<...>>` — a
  pair is appended only in the `edges[parent].insert` success branch, so
  duplicates were already impossible and the set bought nothing. The Sub-side
  NF4 rule and ⊥-edge back-propagation iterate it by index (new entries pushed
  during the loop are picked up by the growing bound), clone-free.
- The Edge-side NF4 rule collects conclusions into a reused `nf4_buf` during a
  read-only scan of `sub_super[d]`, then applies them (replaces a full-superset
  clone per edge).
- NF4/NF7 rule blocks are skipped outright when their indexes are empty.

Schedule-only change: the same conclusions are derived, possibly in a different
order; the fixpoint is unchanged (saturation is monotone + confluent), so no
Lean re-cert. Validated: 53 unit tests; gold-identical signatures on controls
16744 / 10016 / 1559 / 13482.

Effect: `ore_ont_8737` classify 252 → 221 s standalone; in the benchmark
pipeline it went **timeout → ok at 205.7 s** (9.5 GB peak), signature
byte-identical to the Konclude gold. `ore_ont_16744` pipeline 167 → 151 s.

**Full-sweep confirmation (job 5690): 564 ok / 26 timeout / 1 memout**, vs
gold 554 agree / 6 incomplete / 4 unsound / 0 both-disagree — agree +1 (the
recovered 8737), no regression anywhere. All three 3M-axiom giants (8737,
15059, 16744) now classify within budget via the EL path.

### EL fast path: optional canonical-model completeness certificate (`elc`)

`elcomplete::to_nf` no longer aborts on the first non-EL clause: it collects the
non-EL clauses into a *residual* and still saturates the EL subset. With
`KM_ELC_CERT=1`, `classify` then checks every residual clause against the
saturated **canonical model** (domain = satisfiable concept nodes; `x_C ∈ D^I`
iff `C ⊑ D` derived; `(x_C,x_D) ∈ R^I` iff edge `(C,R,D)` derived). If all hold,
`I ⊨ O` for the full ontology, so the EL classification is exact (sound AND
complete) for subsumption, unsatisfiability, and consistency; any failure (or a
work-budget overrun) returns `None` and the caller falls back to the CB engine.
Never an approximation. 7 unit tests; the certificate logic is a calculus-logic
addition and needs Lean certification of the canonical-model lemma (deferred).

**Default OFF.** On ORE 2015 every non-EL residual is a live covering
disjunction (`⊤ → A ⊔ B`), a non-inert inverse bridge, or multi-successor
functionality — none of which the canonical EL model satisfies — so the
certificate never passes there (verified: fails at residual clause 0 on
4205/6212/15803/7127/7246/11311), and attempting it would saturate the large EL
subset before failing, stealing time from the CB fallback. With the flag off,
routing is byte-identical to before (`to_nf` returns a non-empty residual ⇒
`classify` returns `None` ⇒ same exit-3 fallback). The capability is for
near-EL ontologies whose non-EL part IS model-satisfiable.

Also in `elc.rs`: read stdin as raw bytes + `serde_json::from_slice` (skips the
whole-buffer UTF-8 validation and a second allocation; lower peak memory), and
`KM_ELC_TIMING=1` per-stage timing. The timing showed the ORE giant
`ore_ont_8737` is **saturation-bound** (read 0.5 s, parse 8 s, classify 252 s,
serialise 2.8 s) — its 240 s timeout is the EL completion itself, not I/O, so it
needs a faster (parallel, ELK-style) completion, not an I/O fix. `ore_ont_16744`
classify is 83 s.

Goal: close the remaining ORE 2015 coverage gap to Konclude (was 551/590 ok;
40 failures = 21 timeout + 19 memout). Diagnosis, fixes, and benchmark deltas
tracked here.

### Frontend (`ofn`): inverse-role bridge clauses (8+ incomplete → agree)

`InverseObjectProperties(R, S)` was parsed into `hooks.role_inverses` — which no
code consumed — and `ObjectInverseOf(R)` in concepts became a fresh role
`__inv__R` with no clause linking it to `R`. The engine has no inverse machinery
of its own, so inverse-role semantics was silently dropped. Diagnosed on the
SWEET cluster (`14896`/`3795`/`4834`/`6060`/`7025`/`7320`, 24 byte-identical
missing subsumptions each): the gold derivation `Age ⊑ Set` needs
`temporalPartOf ⊑ subsetOf`, `inverse(subsetOf) = supersetOf ⊑ setRelation`,
`range(setRelation) = Set` — i.e. range of a superproperty of the inverse.

`normalise.rs` now emits the two bridge clauses `R(x,y) → S(y,x)` and
`S(x,y) → R(y,x)` per inverse pair (the same swapped-orientation shape as
symmetric roles, which the engine already propagates; verified on `14896` where
the engine derives exactly the 24 gold subsumptions once the bridges exist).

Two hardening fixes rode along: `elc`'s NF6/NF7 recognizers ignored variable
wiring (a bridge clause would parse as a FORWARD role inclusion — unsound; a
chain could bind in listed order, not chain order) and now check the wiring
explicitly, rejecting anything else to the CB engine (exit 3). `el_rbox_safe`
is also forced false whenever an inverse pair was registered, covering bare
`ObjectInverseOf` which produces no rbox record.

Clause output is byte-identical on ontologies without inverse constructs;
inverse-bearing ones gain only the bridge clauses. Harness-validated: the six
SWEET-cluster ontologies plus `3050` and `8999` flip incomplete → AGREE
(8 of the 17 incomplete; the rest have other causes). Sound by construction
(the bridges are the first-order semantics of the axiom; saturation only gains
derivations). No Lean re-cert (frontend/input clauses; calculus untouched).

### Frontend (`ofn`): sound ABox-inconsistency precheck (4 unsound → agree)

Re-diagnosed the 8 "unsound vs gold" ORE ontologies. The dominant cause is NOT
the nominal/number under-detection previously assumed: for `6720`, `15288`,
`443`, `7052` the **ABox** forces an individual into two disjoint named classes,
so the ontology is **inconsistent** (HermiT agrees; Konclude and ELK report all
classes unsatisfiable). KM missed it because the CB engine drops every
individual/ABox clause (`reasoner.rs` maps `Ind`/`Aux` terms to `None`), so the
clash never reaches saturation — KM emitted the full taxonomy of subsumptions,
which the aggregator scored as spurious "extra" subsumptions.

Witness (`6720`): `lemon_slice` is asserted both `fruit` (⊑ `non_alcoholic_-`
`ingredient`) and `sparqling_wine` (⊑ `alcoholic_ingredient`), and those two are
`DisjointClasses`.

New `frontend/abox_consistency.rs`: a sound, conservative precheck over the
parsed ontology. It closes ABox membership under the named subclass/equivalence
hierarchy, object-property domain/range, and `SameIndividual`, then reports
inconsistency iff some individual is provably in both ends of a named
`DisjointClasses`/`DisjointUnion` pair. Only NAMED classes participate (complex
operands and complex assertion concepts are skipped), so every fire is a genuine
OWL entailment — no false positives. The flag rides the `ofn` meta as
`abox_inconsistent`; `owl_classify` short-circuits to an inconsistent result
(empty subsumption set, matching the gold reasoners) without invoking the
engine. Cost is one TBox scan and an early-out (`None`) unless the ontology has
named-class disjointness, so the giants (no disjointness, no ABox) pay nothing.

Clause output is untouched (byte-identical); the only meta change is the added
`abox_inconsistent` field. Corpus-wide the flag fires only on the four family
ontologies plus two non-gold ontologies (`11305`, `11457`, both genuinely
inconsistent), and no ontology Konclude classifies consistently. Soundness vs
gold: **8 unsound → 4 unsound** (remaining: `7901` datatype empty data-range,
`8941` ALC `∀`-driven, `15516`/`2669` complex-boolean over-derivation); agree
530 → 534. No Lean re-cert (frontend, not calculus).

### Frontend (`ofn`): streaming parse + compact clause set (giant ontologies)

The three 3M-axiom giants (ore_ont_8737, 15059, 16744; 450–580 MB OFN) memouted
**in the frontend** at ~20 GB before the reasoner ever started. Three changes,
all output-preserving (byte-identical clause+meta JSON to the old frontend on the
full ORE corpus and on all three giants), cut the frontend peak ~5.5x:

- **Zero-copy tokeniser / parser** (`sexpr.rs`): tokens are now `&str` slices into
  the source produced by a lazy iterator, instead of a `Vec<String>` with a heap
  allocation per token. The parse tree (`Node`) borrows those slices. The
  whole-document token vector and its per-token strings are never materialised.
- **Streaming document walk** (`parse.rs` `for_each_ontology_child` /
  `parse_axioms`): each `Ontology(...)` child is parsed, turned into SROIQ
  axioms, and dropped, so the whole-document AST is never resident. The RBox /
  declared-class side scans re-stream the (cheap, zero-copy) parse instead of
  retaining and **deep-cloning** the AST across `normalise`/`augment` (the old
  `onto_nodes = args.clone()` was itself an O(document) copy). `reg.short` call
  order is preserved, so assigned internal names are identical.
- **Compact `DLClause`** (`clauses.rs`): `body`/`head` are sorted-deduped
  `Vec<Atom>` (canonicalised in the constructors) instead of `BTreeSet<Atom>`.
  A `BTreeSet` node over-allocates even for a 1–2 atom clause; on 3M clauses that
  dominated memory. `Ontology` also stores axioms behind `Rc` so the dedup set
  shares the allocation instead of cloning every axiom.

Measured on ore_ont_8737 (472 MB): frontend peak **19.2 GB → 3.6 GB**, wall
45 s → 20 s (per-stage `VmHWM` via `KM_OFN_TIMING`: normalise 9.4→2.6 GB,
augment 18.6→3.5 GB). Result: **ore_ont_15059 recovered** (was memout; now ok in
70 s / 5 GB, signature identical to the Konclude gold — consistent, empty
#UNSAT). 8737 and 16744 now reach the reasoner (frontend no longer the wall) but
are **not** EL-safe (inverse roles), so they route to the context engine and
remain time-bound there — the engine-scaling residual, not the frontend.

### Result (ORE 2015, 240 s / 20 GB, gold = Konclude 587 ok)

| build | ok | timeout | memout | vs baseline |
|---|---|---|---|---|
| baseline (16-thread, pre-fixes) | 551 | 21 | 19 | — |
| + Hyper join + adaptive retry | 553 | 33 | 5 | +2, 0 regressions |
| + message batching | 554 | 31 | 6 | +3, 0 regressions |
| **+ streaming frontend (final)** | **555** | 32 | 4 | **+4, 0 regressions** |

Recovered: 2397 (fully correct), 9944, 9724 (sound but CB-incomplete on
number/inverse), and 15059 (the giant — see the frontend section; agrees with the
Konclude gold). Soundness preserved: vs gold the correctness profile is unchanged
(530 agree, 17 incomplete, 8 unsound — the pre-existing CB nominal/number
under-detected-unsat cases — both-disagree = 0); the one newly-classified
ontology (15059) agrees with gold, and no previously-agreeing ontology regressed.
All landed changes (Hyper join, batching, streaming frontend) are
output-preserving, so they change *whether* an ontology finishes in budget, never
*what* it derives. km has the lowest median peak memory of the five reasoners
(45.9 MB; Konclude 65, Sequoia 536).

Residual is genuinely hard for the CB engine: live-`∀+⊔` disjunction
(message-traffic explosion — Sequoia, the same calculus, solves these via more
mature redundancy/ordering), the two remaining giants (8737, 16744 — frontend now
fits, but they are not EL-safe so they route to the context engine and time out
there), four CB-engine ~20 GB memouts (10781, 15491, 16444, 6682), and role-chain
propagation volume. The hypertableau (`tableau_cli`) is NOT a fallback: it errors
or hangs on real ORE ontologies (validated only on small synthetic + kinship).

### Hyper rule: backtracking join instead of full cartesian product
- `engine/src/engine.rs` `hyper()` / new `hyper_join()`: the Hyper rule used to
  build a candidate list per body position and iterate the **full cartesian
  product**, attempting unification per combination and discarding the ones that
  fail cross-position variable consistency. On number restrictions
  (`R(x,y1) ∧ C(y1) ∧ R(x,y2) ∧ C(y2) → …`) that is `(#successors)^k`
  combinations, almost all immediately discarded.
  Measured on ore_ont_13912: **738171 enumerated, only 2462 unifiable (99.7 %
  waste)**.
  Replaced with a backtracking join that extends the central substitution one
  body position at a time and only descends into candidates consistent with the
  bindings already made (shared neighbour variables bound earliest). Yields the
  **identical resolvent set** — the skipped combinations were exactly the ones
  that fail `unify` — at a fraction of the enumeration. Same ont: 738171 → 59410
  combinations (12×). All `cargo test` pass (incl. `factor_number_restriction_clash`,
  `existential_subsumption`). No change to soundness/completeness; pure
  enumeration optimisation.
- Added env-gated `KM_PROF` diagnostics (per-query seeding + message-loop
  progress, per-rule saturate counters). Off by default, no hot-path cost.

### Message loop: batched propagation
- `engine.rs` `run_for`: the inter-context message fixpoint used to `saturate`
  *and* `propagate` the target after **every** message. On disjunction/role-chain
  ontologies that re-scans each context's predecessor-edge and Succ/Pred pools
  thousands of times (ore_ont_5303: ~86 k propagate calls). Applying a message
  never enqueues new messages (only `propagate` does), so the loop now **drains
  the whole pending batch**, saturates each target, records the touched contexts,
  and propagates each **once** per round. `apply_succ`/`apply_pred` return the
  touched context instead of propagating inline. Fixpoint unchanged (saturation
  is monotone and confluent — the schedule does not affect the derived set);
  ~1.5× faster message throughput. Recovers ore_ont_9724; all `cargo test` pass;
  vs gold no new unsound/incomplete.

### Threading: adaptive parallel-then-single-threaded-retry (memory-aware)
- Root cause: `reasoner.rs` `saturate()` splits the named queries into
  `available_parallelism` chunks, each a full `Engine` that **re-derives the
  shared successor contexts**. On existential-heavy ontologies this multiplies
  the dominant cost by the thread count. Measured on ore_ont_2397 (ALCH): 1
  thread = 9 GB / 138 s **SUCCESS**, 8 = 40 GB, 16 = 84 GB, 64 = 20 GB **MEMOUT
  @ 9 s**.
- A *blanket* `KM_THREADS=1` is **net-negative**: it recovers the memory-bound
  onts but regresses the speed-bound ones (measured: −12 onts that needed
  parallelism for speed now time out, vs +1..4 memout recoveries). Parallelism
  is genuinely valuable for throughput; it is only harmful (memory) on the
  existential-blow-up onts.
- Fix (`owl_classify.py` `_run_engine_adaptive`): run the **default parallel**
  attempt under an RSS watchdog (`KM_PAR_MEM_GB`, default 18 GiB, just under the
  20 GiB benchmark memcap) that kills *only the engine child*; on overflow,
  **retry single-threaded** (one engine, successor contexts shared, far lower
  memory). Keeps parallel speed for the speed-bound onts (no regression) and
  recovers the memory-bound onts via the fallback. RSS (not virtual address
  space) is monitored so legitimate large parallel runs are not falsely tripped.
  An explicit `KM_THREADS` bypasses the adaptive logic.
