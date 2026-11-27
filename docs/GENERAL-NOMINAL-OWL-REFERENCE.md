# General nominal OWL reference boundary

The new reference removes the C2a nominal restriction from the existing
OWL datatype and role-chain route. Every returned consistency or query
Boolean is exact under the OWL datatype map. Existing routes and their
smaller C2a bounds remain unchanged.

`SRIQN/GeneralDataParts.lean` combines the existing proved datatype-cell
partition reduction and transitivity elimination with `consistentGeneralN`.
It uses the proved bounded-realisation completeness theorem, rather than
assuming an unspecified solver has the required property.

`OWLFrontend/SROIQGeneralReference.lean` reuses the source nominal and
role-chain translations. `owlGeneralNominalConsistent O hint` first applies
the existing disjoint-union transformation and typed anonymous-individual
renaming. Its `_sound` theorem says each returned Boolean equals consistency
of the original source under `owl2MapP pat`, for every supported reading of
patterns and every hint. Its `_isSome_iff` theorem identifies the exact
`GeneralNominalAdmitted` boundary. `generalNominalAdmittedB` checks admission
without executing the search, and is proved equivalent to that boundary.

`OWLFrontend/GeneralNominalRows.lean` binds the query to the original source.
`owlGeneralNominalQuery` handles named-class subsumption, class assertions
with any admitted class expression, same/different individuals, and
positive/negative role assertions. Individuals are the actual typed OWL
`Individual` syntax, so an anonymous identifier and an identically spelled
named IRI remain distinct. Counterexample axioms are appended before
renaming; fresh query names share the source interpretation. The soundness
and admission theorems concern this actual extended source, not a separately
supplied normalization or query description.

The old role admission guards remain: regularity screening, checked closure
of role-language exploration, simple counting roles, successful role lookup,
and supported datatype atoms. In particular, this does not prove that the
regularity guard admits every regular hierarchy, or remove the documented
regular-language obstruction. Keys and other unsupported syntax still
refuse. The functions are total finite reference decisions at their proved
admission boundary, but their search bound can be impractical.

## The separate Self limitation

The existing Self encoding uses C2a for a semantic loop property, not just
for a small search bound. `consistentDS_iff_encSelf` calls `loopNom_cells`:
all loops in its chosen model must occur at elements named by nominals.
The new general construction permits promoted core elements without
nominal names, so this lemma cannot be reused after removing C2a.

The general loop property is false. Let the only nominal be `o`, require
`o` to have a `t` successor in `X`, make `X` disjoint from `{o}`, require
all `X` elements to have an `r` edge to `o`, restrict `o` to at most one
`r` predecessor in `X`, and require every `X` element to have an `s`
successor in `X`. There is exactly one `X` element, it is not `o`, and it
must have an `s` loop. The ontology is consistent, but no model satisfies
the old loop-at-nominals property. General Self support therefore needs a
new encoding or a proved core-diagonal condition. The old Self routes are
preserved, and this new route does not silently remove their assumptions.

## Evidence and remaining work

All new source capstones directly compile with only `propext`,
`Classical.choice`, and `Quot.sound`. The 16 admission tests are in
`lean/testdata/general-nominal/Admission.lean`; they include the prior
non-C2a refusal and the loop example. No old source file was changed.

The later Self lift proves the required core-diagonal condition and is
documented in `GENERAL-NOMINAL-SELF-REFERENCE.md`. The optional native
`--procedure sroiq-general` dispatch now selects this ordinary route when
admitted and the Self route otherwise; default routing remains unchanged.
Its 35 bounded smoke tests and source/binary-bound evidence are recorded in
`results/goal-audit/general-dispatch/`. These proofs do not certify the
production engine's transition system or establish full SROIQ completeness.
