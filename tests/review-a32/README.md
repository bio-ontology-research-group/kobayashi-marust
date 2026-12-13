# Review Round 10 (`a32`) Minimal Witness Suite

Minimal, self-contained witnesses discovered during **Frontend Review Round 10 & Whole-Branch Pre-Merge Gate** against `km-dev-a22-m13/km` (source HEAD `a8039f19e` / production `16cf2eb09`), pre-branch baseline `km-dev-a19-m6/km` (`41fd93404`), prior-round `km-dev-a22-m11/km` (`6dd40a3af`), `km-dev-merge2/km`, HermiT, JFact, Konclude, and Python `xml.parsers.expat`.

Full report: `/mnt/data2/leechuck/tmp/km-v210/agents/a32/REPORT.md`.

## Section A: Merge-Blocking Regressions vs Pre-Branch Baseline `km-dev-a19-m6` (`41fd93404`)

| File | Category | Expected (Oracles / Baseline `a19-m6`) | HEAD `km-dev-a22-m13` |
|---|---|---|---|
| `R1_ipv4_prefix_regname_valid_iri.ofn` | RFC 3987 `IriHost` PEG ordering (`3c0add73e`) | H/J/K=`CONS`; `a19`/`m11`/`merge2`=`CONS/CONS` | Strict **`RC2`** (lenient `CONS`) |
| `R2a_ipvfuture_nonascii_illegal_iri.owx` | RFC 3987 §2.2 non-ASCII `IPvFuture` (`3c0add73e`) | H/J OWX=`ERR`; `a19`/`m11`/`merge2` strict=`RC2` | Strict **`CONS`** (illegal IRI accepted) |
| `R2b_ipvfuture_nonascii_illegal_iri.ofn` | RFC 3987 §2.2 non-ASCII `IPvFuture` (`3c0add73e`) | `a19`/`m11`/`merge2` strict=`RC2` | Strict **`CONS`** (illegal IRI accepted) |
| `R3a_owx_lenient_annot_gt_iri.owx` | Lenient OWX `AnnotationAssertion` with `>` in IRI | K=`CONS`; `a19`/`merge2` lenient=`CONS` | Lenient **`RC2`** (refutes `REPORT5.md:43`) |
| `R3b_owx_lenient_axiom_ann_lf_iri.owx` | Lenient OWX axiom `<Annotation>` with `&#10;` in IRI | K=`CONS`; `a19`/`merge2` lenient=`CONS` | Lenient **`RC2`** (refutes `REPORT5.md:43`) |
| `R4_owx_lenient_nodeid_schemeless_hash.owx` | Lenient OWX `<AnonymousIndividual nodeID="a#b"/>` (`7713547e6`) | H/J/K=`CONS`; `a19`/`merge2` lenient=`CONS` | Lenient **`RC2`** |
| `R5_owx_nested_element_in_literal.owx` | Nested XML `<bogus/>` inside `<Literal>` | H/J=`ERR`; K/`a19`/`merge2`=`INCONS` | **`CONS`** (silently swallows child element) |
| `R6_explain_lenient_synthetic_axiom_leak.ofn` | `km explain` under `KM_LENIENT=1 KM_LENIENT_FULL_REPAIR=1` | `a19`/`merge2` return source `DataPropertyAssertion` | Returns synthetic `ClassAssertion(DataSomeValuesFrom(...))` |

## Section B: Regressions vs Prior Round `km-dev-a22-m11` (`6dd40a3af`) in Round-5 DTD Parser

| File | Category | Expected (`expat` / H / J / `m11`) | HEAD `km-dev-a22-m13` |
|---|---|---|---|
| `R7a_owx_doctype_trailing_garbage.owx` | Trailing garbage after `]` in `<!DOCTYPE>` | `expat`=False; H/J=`ERR`; `m11`=`RC3` | **`CONS`** |
| `R7b_owx_double_doctype.owx` | Duplicate `<!DOCTYPE>` declarations | `expat`=False; H/J=`ERR`; `m11`=`RC3` | **`CONS`** |
| `R7c_owx_doctype_comment_double_hyphen.owx` | Illegal `--` inside DOCTYPE XML comment | `expat`=False; H/J=`ERR`; `m11`=`RC3` | **`CONS`** |

## Section C: Critical Soundness, `km explain`, DoS, Lenient & Spec Defects on HEAD `m13`

| File | Severity & Category | Expected (Oracles) | HEAD `km-dev-a22-m13` |
|---|---|---|---|
| `S1_botdp_equiv_universal_role_unsound.ofn` | **CRITICAL SOUNDNESS** (incomplete S1 fix): `EquivalentDataProperties(:dp owl:bottomDataProperty)` + `topObjectProperty` | H/J/K=`INCONS` | Strict & lenient **UNSOUND `CONS`** |
| `S2a_explain_datatype_def_crash.ofn` | **CRITICAL `km explain` CRASH**: valid `DatatypeDefinition` ontology (`subclass :A :B`) | `km classify`=`CONS (s=1)`, entailment `SubClassOf(:A :B)` | Strict `km explain` crashes **`RC=1`** |
| `S2b_explain_lenient_bottom_glyph_fabricates_proof.ofn` | **CRITICAL `km explain` FABRICATION**: `<⊥>` under `KM_LENIENT=1` (`unsatisfiable ⊥`, `subclass ⊥ :B`) | `km classify --lenient`=`CONS, unsat=[], subs=[]` | Returns **`rc=0, status="entailed", axioms=[]`** |
| `S3_owx_entity_markup_axiom_silently_dropped.owx` | **CRITICAL SOUNDNESS** (incomplete R8 fix): internal DTD entity containing `<ClassAssertion>` | `expat`=OK; H/J/K=`INCONS` | Strict & lenient **UNSOUND `CONS`** |
| `S4_owx_attlist_default_datatype_unsound.owx` | **CRITICAL SOUNDNESS** (incomplete R8 fix): `<!ATTLIST Literal datatypeIRI CDATA "...#integer">` | `expat`=OK; H/J/K=`CONS` | Strict & lenient **UNSOUND `INCONS`** |
| `S5_rdfxml_billion_laughs_hang.rdf` | **CRITICAL DoS / HANG**: 923-byte RDF/XML billion laughs DTD bomb | Fast budget refusal (`RC3`, like OWX `A10h` in 0.01 s) | **HANGS >20 s (`TIMEOUT`)** |
| `S6_botop_mincard1_valid_dl_unsound_lenient.ofn` | **CRITICAL LENIENT SOUNDNESS + STRICT REFUSAL**: `ObjectMinCardinality(1 owl:bottomObjectProperty :B)` | H/J/K=`INCONS` (`owl:bottomObjectProperty` is simple per OWL 2 §11.1) | Strict **`RC2`**, lenient **UNSOUND `CONS`** |
| `S7_owx_plainliteral_no_lang_unsound_lenient.owx` | **CRITICAL LENIENT SOUNDNESS** (hits BioPortal `DOCCC.owl` 177 axioms): `<Literal datatypeIRI="&rdf;PlainLiteral">` | H/J/K=`INCONS` | Strict **`RC2`**, lenient **UNSOUND `CONS`** |
| `S8_lenient_refuses_valid_strict_cons.ofn` | **STRICT-VS-LENIENT FLIP**: valid 2-axiom OWL 2 DL ontology | H/J/K/`merge2`=`CONS` | Strict=`CONS`, **`--lenient`=`RC3`** |
| `S9_rdfxml_nested_relative_xml_base.rdf` | Valid RDF/XML nested relative `xml:base="../c/"` | H/J/K=`CONS` (`http://ex.org/a/c/A`) | Strict & lenient **`RC3`** |
| `S10_owx_dtd_gt_rbracket_valid_xml_refused.owx` | Valid XML 1.0 `<!ENTITY gt_lit ">">` / `<!ENTITY rb_lit "]">` | `expat`=OK; H/J/K=`CONS` | Strict & lenient **`RC3`** |
| `S11_botop_neg_assert_valid_dl_refused.ofn` | Valid OWL 2 DL `NegativeObjectPropertyAssertion(owl:bottomObjectProperty :a :b)` | H/J/K=`CONS` | Strict & lenient **`RC3`** |
| `S12_rdf_versioniri_before_ontology_type.ttl` | Valid Turtle with `owl:versionIRI` before `rdf:type owl:Ontology` | H/J/K=`CONS` | Strict **`RC2`** (lenient `CONS`) |
