# Frontend role automata: when they refuse, and why that is safe

Branch `goal/frontend-automata` (from `goal/cb-algorithm` b8caa5e7), 28 Nov 2026.
Scope: the two role-automaton builders in `engine/src/frontend/preprocess.rs`,
`regular_role_automaton_clauses` (backward `__ria__` markers, same orientation)
and `chain_consumer_automaton_clauses` (forward `__riaf__` and backward
`__riab__` markers over letters `(role, forward?)`: ranges, `∀`, consumers
over inverse copies such as `__inv__t`).

## 1. The coverage regression (u6, gen2 seeds 6, 12, 20)

Input (`tools/cb_differential/univ_probes/u6.ofn`): `Trans(t)`, `r∘s ⊑ t`,
`C1 ⊑ ∀t⁻.C4`, `A ⊑ ∃r.∃s.C1`. Entailed: `A ⊑ C4` (`r s ⊑ t`, so the `C1`
node reaches `A` along `t⁻`). Since the C8/C10 merge (f736a38d) KM printed
`DROPPED 1` and no subsumption; `cb_plain1` and `ht_full` refused.

**Cause (confirmed).** The frontend turns `∀t⁻.C4` into a forward consumer
over the inverse copy `it = __inv__t`, with `t ⊑ it⁻` and `it ⊑ t⁻`, and
`detect_role_chains` shares the transitivity of `t` with `it`. The consumer
builder unfolds the letter `(it,T)`, reaches `(t,F)` through the inverse
inclusion, and meets `(it,T)` again through the other one: a cut-off through
sub-letters only. The old `lossy_cut` case analysis accepted such a cut-off
only if at most one class member had chains and none was transitive (or
transitivity sat only on the topmost member). Here the class `{(it,T), (t,F)}`
has a chained member `(t,F)` and two transitive members, so `sub_cut` was set
and the consumer was dropped. The suspected "mirrored chain" was half right:
the chain sits on `(t,F)` and the mirrored item is the transitivity of `it`.
Every inverse use (`∀t⁻`, `∃t⁻`, `InverseObjectProperties`) of a transitive
chain target hits this, so the shape is common.

**Fix.** `chain_consumer_automaton_clauses` now builds its automaton like
`regular_role_automaton_clauses` (the C10 fix) but over **letters**: one
representative per class of letters that include each other (least letter),
unfolding the sub-letters and chains of every member mapped to
representatives (a converse member `(t,F)` contributes its chains reversed,
`(s,F)(r,F)`); a chain whose letters fall in one class, or a transitive
member, makes the class transitive. The move of a class reads every member
letter. Sub-letter cycles are collapsed, so a cut-off can only be reached
through a chain operand (C8). `lossy_cut` and `sub_cut` are gone.

## 2. Refuse conditions now

| builder | refuses (counts a dropped `RoleChainConsumer`) when | proved |
|---|---|---|
| `regular_role_automaton_clauses` | the unfolding over role representatives meets its stack (only through a chain operand) | `FrontRIARep.km_rep_lang` (unchanged) |
| `chain_consumer_automaton_clauses` | the unfolding over **letter** representatives meets its stack (only through a chain operand), or the consumer is not representable (unchanged) | `FrontRIAConsumer.km_consumer_lang` (new) |

**Linear recursion (2026-12-09, v2.1.0).** Both builders no longer refuse
when the role that is met again stands at the end of everything unfolded
above its open unfolding, or at the start of it. A chain of three or more
roles is split in two (`S∘T∘R ⊑ R` becomes `S∘G ⊑ R` with `G` for `T∘R`),
so a chain that OWL 2 allows, with `R` last, recurs through `G`. At the
end, the words from the occurrence are the words of `R` itself, and an
ε-move to the entry of the open unfolding reads them (right-linear); at the
start, an ε-move from its exit to the state after the occurrence does
(left-linear). `close_linear_recursion` adds the move. It is exact when the
unfoldings between the two have no other move out of their exits (into
their entries, for the left-linear case): a transitive role or a loop
there would be skipped. `linear_recursion_holds` checks this on the
finished automaton, and the builder refuses as before when it fails or when
the occurrence is at neither end. The Lean statements below cover the
automaton without such a move; the linear closure is not proved. Tests:
`tests/linear_chain_recursion.rs` (answers of HermiT, and of ELK where
HermiT 1.4.5 misses an entailment under an inverse property).

The exact condition under which the consumer automaton loses no word: the
unfolding of the representative of the consumer letter over the letter RBox
meets no stack (`nc`; the Rust flag `recursive` unset implies it,
`km_consumer_nc`). Then the automaton accepts every letter word of the
letter, every move reads every letter word of its letter (the two conditions
the marker framework `AdmR` asks), and accepts only letter words of the
letter. This is the condition the code implements; no case analysis is left.

## 3. Lean (`lean/ContextCalculus/CBAlg/FrontRIAConsumer.lean`)

Builds with `lake build ContextCalculus.CBAlg.FrontRIAConsumer`; no `sorry`,
no new axiom (`#print axioms`: `propext`, `Classical.choice`, `Quot.sound`),
no `native_decide`.

* `IRBox`, `letRb`: the stream's inclusions (same-orientation `u ⊑ v`,
  inverse `u ⊑ v⁻`, chains, `Trans(t)` as `t∘t ⊑ t`) as an ordinary RBox over
  letters `Rol × Bool`.
* `letGen_sound`: in every interpretation satisfying the inclusions, a path
  spelling a letter word of `l` is an `l`-edge in `l`'s orientation.
* `letGen_mirror`, `letGen_mirror_iff`: the letter words of `(t,F)` are
  exactly the reversed, flipped words of `(t,T)`.
* `km_consumer_lang`: for any `RepOK` representatives (what `rep_of` /
  `class_of` compute), if the flag is unset the three language conditions
  hold. It is `km_rep_lang` applied to `letRb`, so the representative
  argument of the C10 fix carries over unchanged.
* `km_consumer_sound`: every accepted word along a model path is an
  `l`-edge, whatever the fuel or cut-offs.
* Non-vacuity: `u6_ok`, `u6_rcut` (flag unset, `decide +kernel`),
  `nv_km_consumer_lang`: the automaton for `(it,T)` accepts `s⁻ r⁻ s⁻ r⁻`.

Modelling gaps: Lean has one move per class (letter `rep`, reading members
through `SubR`); Rust emits one move per member letter, which only adds
words of members (all in the class language), so soundness is unaffected
and completeness does not depend on the stream keeping the inverse
inclusion clauses. Representatives and the non-simple marks are hypotheses
(`RepOK`), as in `FrontRIARep`. The later steps of the consumer encoding
(letter-to-atom resolution with converse proxies, determinization,
`without_implied_letters`, the "covered by the same-orientation encoding"
and "covered by letters" shortcuts) are unchanged and not modelled.

## 4. Domain consumers (a3, l5, b6)

`l5` (domain over `u ≡ v`, `u∘p ⊑ u`, `v∘q ⊑ v`) and `b6` (domain over
right-recursive equivalent roles) were refused by `lossy_cut` only. Over
letter representatives they have no cut-off and are encoded; they fall under
`km_consumer_lang` and need no first-letter argument.

`a3` (C8 with `Domain(x, D)`) stays refused. A first-letter (prefix)
argument does show that the C8 cut loses no word *for a domain consumer*
(every word of `L(x) = (x | ab | yb | cdb)(db)*` has a prefix the cut
automaton accepts), but it does not meet the framework's move condition:
the markers of the ancestors of the cut leaf (`a`, `y`, `c`) do not read
every word of their letter, and `AdmR` requires that of every marker move.
Letting `a3` through therefore needs a different framework argument
(interpreting markers over the closed model and proving only the consumer
clause), which was not done. Not let through.

## 5. Results

### Probes (`tools/cb_differential/probes.sh`)

Each probe on the default route, and `cb_plain1` against `ht_full`
(normalized `--lines` output, 60 s limit). 41 inputs: `chain_probes` (15),
`univ_probes` (6 plus `gen2_seed{6,12,20}.ofn`, the three refused seeds),
`trans_probes` (6), `el_probes` (the 9 C10 inputs copied from
`goal/el-algorithm` `docs/el-probes-c10/`, plus `a3` and `b6` rebuilt from
the descriptions in EL-ALGORITHM-PROOF.md, whose inputs were not kept).

| | before (b8caa5e7, 38 inputs) | after (41 inputs) |
|---|---|---|
| agree with `ht_full`, nothing dropped | 28 | 39 |
| refused, correctly (`c8`, `a3`: recursive through a chain operand) | 2 | 2 |
| refused although answerable | 8 (`u4`, `u6`, `l4`–`l7`, `m4`, `b6`) + the 3 seeds* | 0 |
| different answer | 0 | 0 |

\* The seeds were not in the "before" run of the probe script; section
4.17 of CB-ALGORITHM-PROOF.md records them as refused by the same binary.
Before, every refusal was `DROPPED 1` on the default route with the right
subsumptions still listed (except `u6`, which listed none). After, `u4`
(equivalent transitive roles, `∀` over a chain target) gives `A ⊑ E` with
`DROPPED 0`, as `ht_full` (HermiT 1.4 misses it).

The probes were also run against HermiT 1.4.6 (`oracle/Oracle.java`,
`tools/cb_differential/vs_hermit.py`): every difference is an answer KM
gives and HermiT misses on equivalent roles with chains (`eqv1`, `eqv3`,
`eqv4`, `u4`, `b6`, `l1`–`l4`, `l6`, `l7`; all entailed, see
EL-ALGORITHM-PROOF.md C10 and CB-ALGORITHM-PROOF.md 4.17); HermiT rejects
`c8` and `a3` as irregular.

**`ht_full` is not an independent reference for this code.** It reads the
same frontend clause stream (it refused `u6` before and answers it now), so
`cb_plain1` against `ht_full` checks the CB engine on the encoding, not the
encoding. The HermiT runs below are the independent check.

### Random ontologies

| generator, seeds | reference | before: refused | after: refused | differences |
|---|---|---|---|---|
| `gen2.py` 0–300, `cb_plain1` | `ht_full` | 3 (6, 12, 20; 0–149 only) | 0 | 0 (12 skipped: `cb_plain1` time-outs at 20 s) |
| `gen2.py` 0–300, default route | HermiT | – | 0 | 0 |
| `gen_ria.py` 0–199, default route | HermiT | 21 `DROPPED` | 0 | 0 |

`gen_ria.py` (new) draws chains in a regular order, transitivity,
equivalent roles with self-chains, sub-roles, `InverseObjectProperties`,
and existentials, universals over roles and inverses, domains and ranges.
Before the change 21 of its 200 ontologies were answered with `DROPPED`
(the answers were right; HermiT agreed); after, none, with no difference
from HermiT. The 12 `cb_plain1` time-outs on `gen2.py` (seeds 33, 44, 74, 110, 145,
148, 163, 177, 187, 195, 196, 271), rerun one by one at 25 s on an idle
machine: 10 time out with both binaries, 163 finishes in 19.4 s with both
(it timed out at 20 s under load), and 110 was refused by the old binary
after 19 s (a dropped consumer) and now runs past 25 s with the consumer
encoded.

### Tests

* `cargo test --release --lib frontend::`: 487 passed (485 before plus the
  new `chain_consumer_inverse_copy_of_transitive_chain_target` and
  `chain_consumer_recursion_through_operands_fails_closed_over_inverses`;
  `chain_consumer_markers_fail_closed_on_equivalent_role_cut_offs` is
  replaced by `chain_consumer_markers_keep_equivalent_role_chains`, which
  evaluates the forward markers on `u p q` and `v q p`).
* Integration tests `role_chain_consumers`, `role_automaton_completeness`,
  `inverse_role_chains`, `chain_domain_route`, `bridge_merge_chain_edges`:
  17 passed.
* Lean: `lake build ContextCalculus.CBAlg.FrontRIAConsumer` (and the root
  `ContextCalculus.lean` imports it).

### Not done / not checked

* `a3` (domain consumer over the C8 recursion) stays refused (section 4).
* The rest of the consumer encoding after the automaton (letter resolution,
  determinization, the two "already covered" shortcuts) is not modelled in
  Lean, as before.
* EL-ALGORITHM-PROOF.md (2.8b, open items) and CB-ALGORITHM-PROOF.md 4.17
  still describe `lossy_cut`; they belong to the other branches and were not
  edited here.
