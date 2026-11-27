# Refined string datatype completeness

The executable Lean datatype oracle now accepts `xsd:normalizedString`,
`xsd:token`, `xsd:NMTOKEN`, `xsd:Name`, and `xsd:NCName`, including arbitrary
Boolean combinations and finite literal enumerations. Their existing datatype
meanings are unchanged. The old two untagged-string cells are replaced by seven
exact membership cells, with proofs of coverage, constant atom membership, and
cardinality connected to the production `oracleSpec_owl` theorem.

This removes the five datatype-kind exclusions. It does not establish completeness
for string length, pattern, or language-range facets, nor remove other whole-OWL
completeness conditions.

## Exact partition

The predicates already present in `OWL/Datatypes/Lexical.lean`, `Map.lean`, and
`OWL/Parse.lean` satisfy this proved inclusion chain:

```
language ⊆ NCName ⊆ Name ⊆ NMTOKEN ⊆ token ⊆ normalizedString ⊆ string
```

The partition concerns untagged, XML-valid string values. `signature` lists the
six refined membership bits in the reverse order, broadest first. `mask level`
sets exactly the first `level` bits, for `level : Fin 7`.

| Level | Exact class | Infinite witness family |
| --- | --- | --- |
| 0 | String, not normalizedString | tab followed by `n` letters `a` |
| 1 | normalizedString, not token | space followed by `n` letters `a` |
| 2 | token, not NMTOKEN | `!` followed by `n` letters `a` |
| 3 | NMTOKEN, not Name | `1` followed by `n` letters `a` |
| 4 | Name, not NCName | `:` followed by `n` letters `a` |
| 5 | NCName, not language | `_` followed by `n` letters `a` |
| 6 | language | `a-a-…-a` with `n + 1` letters |

The empty string belongs to level 2. Unicode names need not be language tags:
the regression `α` belongs to level 5. Language tags here mean the actual
`Parse.isLanguageTag` predicate used by the existing datatype map, not RDF-tagged
string values, which retain a separate cell.

## Checked API and dependencies

All names below have namespace `ContextCalculus.OWL.Datatypes.StringRefinement`.

* `language_ncname`, `ncname_name`, `name_nmtoken`, `nmtoken_token`, and
  `token_normalized` prove the inclusion chain against the existing predicates.
* `signature_profile` proves that every character list has one of the seven
  masks. `mask_injective` proves that those masks are distinct.
* `witness_profile`, `witness_xml`, and `witness_injective` prove that each
  listed class contains infinitely many distinct XML-valid strings.
* `signature_kindSem` connects each bit to the actual `kindSem` meaning of
  the corresponding datatype kind.
* `selectedSize accept` enumerates the seven masks and returns zero if none
  satisfies the supplied Boolean expression, infinity otherwise.
* `selected_encard` proves that result exact after removing any finite set of
  literal values. Its only premise is finiteness of the removed set.
* `selected_list_encard` discharges that premise for every supplied `List Val`.
  It has no caller-supplied coverage or witness assumption.
* `fiber_encard` gives the exact cardinality of all 64 complete membership
  masks: the seven prefix masks are infinite after any finite literal removal;
  the other 57 masks are empty.

The selectable set is explicitly restricted to values `.str s none` with
`xmlString s = true`. The Boolean expression may inspect any or all six bits.
Finite literal points are removed before counting the infinite remainder; the
existing singleton-cell machinery counts those points separately. No premise
assumes that a membership pattern is realizable.

## Production integration

`Cells.Cell.strR level` replaces the old `strR`/`langR` alternatives. `restCells`
lists all seven levels, `restCell` uses the proved profile, and `kindRest` uses
the corresponding membership mask. `supportedKind` now admits every existing
datatype kind. Numeric, floating-point, time, tagged-string, binary, URI, XML,
and miscellaneous cell constructors are unchanged.

`CellsSpec.encard_rest` uses the seven injective witness families, so the existing
`cellSpec` capstone proves exact sizes for the new production cells.
`CellsEval.kindRest_correct` uses `signature_profile`, and the unchanged
`evalCell_correct` and `Oracle.oracleSpec_owl` statements check for the expanded
domain. `SHOIQFast` hashes the added string-profile index, preserving hash-table
distinctions. Existing string witness helpers were moved from `CellsSpec` to
`StringRefinement`, retaining their names, to avoid a circular import.

The production oracle still requires `owlCheck spec = true`. In addition to
data-range support, this checks the existing free-datatype condition. This work
does not change that condition or the separate finite free-datatype treatment.
Length, pattern, and language-range restrictions remain declined. No claim is
made here about unproved lexical standards conformance beyond the existing map.

## Verification and reproduction

Direct one-core Lean builds passed for the foundational partition, cardinality,
production cells, atom evaluation, oracle, and tests. The existing `OracleTests`
cardinality results remain unchanged, except that its former token-decline test
now checks acceptance and infinite cardinality. The suite covers integer bounds,
decimal gaps, booleans, literal identity, floats, free datatypes, and date-time
literal equality. `OracleStringTests` adds seven realizable masks, impossible
masks, subtype contradiction, finite literal points, and unsupported facets.
Kernel-evaluated tests also exercise all seven witness families at three lengths,
whitespace boundaries, empty strings, colon names, Unicode names, and language tags.

All audited proof dependencies are among `propext`, `Classical.choice`, and
`Quot.sound`; there is no `sorryAx` or custom axiom.

The bounded native harness is `lean/testdata/refined-strings/check.py`. It uses
one CPU, a 64 MiB Lean stack, a 6 GiB address-space ceiling, and a per-case timeout.
Its 15 cases comprise ten new positive/contradictory inputs, four old datatype
controls, and one unsupported length facet. The unchanged baseline binary passed
all 15 expected results with `--before`: the ten new inputs were declined, the
four old controls were consistent, and the length facet was declined. An earlier
3 GiB attempt failed during runtime thread startup, before obtaining semantic
answers; it is not counted as a semantic failure.

The full root and native rebuild passed all 12,550 build jobs. The rebuilt
checker then passed all 15 controls: each new positive case was consistent, each
new contradiction was inconsistent, all four old results were unchanged, and the
length facet remained declined. Both binary hashes and every native result are
recorded separately in the evidence directory. Full release gates and native
publication remain owned by the parent integration task.

Evidence and source hashes: `results/goal-audit/string-refinement/`.

```
python3 results/goal-audit/string-refinement/verify.py
python3 lean/testdata/refined-strings/check.py /path/to/new/km-owl-reference
```

Use `check.py /path/to/old/km-owl-reference --before` for the prior checker. Its
binary hash is recorded and verified unchanged throughout the run. The direct
proof replay can be requested with `verify.py --compile`; dependency-cache and
toolchain options are documented by `--help`. It writes only to a separate
private build directory and refuses to overwrite dependency symlinks.
