# The ELC (EL++) classification algorithm: Lean proof status

Goal: a Lean proof that KM's ELK-style EL++ procedure is sound, complete and
terminating for the language it admits, from the source ontology to the
published classification, at the level of the algorithm (a Lean model of
`engine/src/elcomplete.rs`). A refinement proof of the Rust code against the
Lean model is a later, separate task; section 6 states the intended
correspondence.

Status (2026-11-28, fourth follow-up: completeness of Rust's role automata without cut-offs, C10 found and fixed, sparse-Horn ABox typing proved; see 2.8b, 2.9, section 3. Third follow-up: role automata, frontend-pass inventory, C8, C9): the algorithm-level chain is closed for two source
languages, OWL EL (Lean OWL syntax and direct semantics) and the frontend
clause language that Rust `to_nf` reads, and from OWL EL through a model of
KM's own clausification (`kmClassify_exact`). All theorems below are free of
`sorry`, new axioms and `native_decide`; `#print axioms` lists only `propext`,
`Classical.choice`, `Quot.sound`.

## 1. The admitted language

### 1.1 Clause level (Rust `to_nf`, `elcomplete.rs`; screen `is_pure_el_shape`)

The ELC worker reads the frontend's JSON clauses (`JClause`: body ⇒ head,
atoms `C(t)`, `R(s,t)`, `s = t`; terms variables, Skolem terms `f(x)`,
individuals, auxiliaries). With certificates off (the pure EL route) it
answers only if every clause has one of the shapes below; any other clause is
"residual" and the worker declines. `x, y, z` are pairwise distinct
variables; `A, B, Ai, C` concept names; `R, S, T` role names.

| clause | normal form |
|---|---|
| `[] ⇒ C(x)` | `⊤ ⊑ C` (NF1 with sub `TOP`) |
| `A(x) ⇒ C(x)` | NF1 `A ⊑ C` |
| `A(x), B(x) ⇒ C(x)` | NF2 `A ⊓ B ⊑ C` |
| `A1(x),…,An(x) ⇒ C(x)`, n ≥ 3 | NF2 chain over sorted names through auxiliaries `__conj__…` |
| `A(x) ⇒ []` | NF5 `A ⊑ ⊥` |
| `A1(x),…,An(x) ⇒ []`, n ≥ 2 | NF2 chain ending in `⊥` |
| `A(x) ⇒ R(x,f(x))` with `A(x) ⇒ B(f(x))` | NF3 `A ⊑ ∃R.B` (the two halves keyed by `(A, f)`) |
| `A(x) ⇒ R(x,f(x))` alone | NF3 `A ⊑ ∃R.⊤` |
| `R(x,y), B(y) ⇒ C(x)` (either body order) | NF4 `∃R.B ⊑ C` |
| `R(x,y) ⇒ C(x)` | NF4 `∃R.⊤ ⊑ C` (ObjectPropertyDomain) |
| `R(x,y) ⇒ S(x,y)` | NF6 `R ⊑ S` |
| `R(x,y), S(y,z) ⇒ T(x,z)` (either body order) | NF7 `R ∘ S ⊑ T` |
| `[] ⇒ R(x,x)` | reflexive role `R` |

Rejected to the residual (pure route declines): any equality atom, a
disjunctive head, variable mismatches (`A(x), B(y) ⇒ C(x)`, head on the role
target, self-loop bodies `R(x,x), A(x) ⇒ B(x)`), inverse bridges
`R(x,y) ⇒ S(y,x)`, ranges `R(x,y) ⇒ B(y)`, individuals and auxiliary terms, a
filler half `A(x) ⇒ B(f(x))` without its role half (`to_nf` returns `None`).

The Lean recognizer of this language is `ELCommonSourceRecognizer.recognizeEL`
(over the common clause source `List FCL`, into which `ELCheckerTermEmbedding`
embeds the raw frontend clauses with equal truth conditions). It accepts the
same table, with three deliberate differences that make it fail closed where
Rust does not check:

1. A Skolem function must occur in exactly one role half and at most one
   filler half, with the same body concept. Rust keys halves by
   `(body concept, function)` and overwrites a second role or filler half
   silently. See counterexample C2.
2. `⊤`/`⊥` are chosen from the source (first total clause, first NF5
   concept) or fresh, never by name. Rust interns the strings `⊤`/`⊥` as
   `TOP`/`BOTTOM`. See counterexample C1.
3. Auxiliary concepts of n-ary conjunctions are fresh per occurrence in Lean;
   Rust shares an auxiliary among identical sorted prefixes. Both are
   conservative extensions (the shared auxiliary is the conjunction of its
   prefix in every model), so the taxonomy over source names is the same.

### 1.2 OWL level

`OWL.Ontology.isEL` (`lean/ContextCalculus/OWL/Fragment.lean`): class
expressions built from class IRIs, `owl:Thing`, `owl:Nothing`,
`ObjectIntersectionOf` (any arity) and `ObjectSomeValuesFrom` over a named
property; axioms `SubClassOf`, `EquivalentClasses`, `DisjointClasses`,
`ObjectPropertyDomain` (named property), `SubObjectPropertyOf` with a
non-empty chain of named properties (chains longer than two are split through
fresh roles), `EquivalentObjectProperties`, `TransitiveObjectProperty`,
`ReflexiveObjectProperty` (added 2026-11-28, matching the Rust EL route) and
declarations. Anything else (ranges, inverses, symmetry, nominals, number
restrictions, data, ABox) makes `translateEL` return `none`.

This is meant as the OWL image of the clause table. From reading the
frontend and running it on small inputs, the Rust frontend maps these axioms
to the shapes above (definers `Q_i`, Skolem functions `f_Q_i`), and ranges,
inverses and symmetry produce residual clauses, on which the pure route
declines. That correspondence is not proved (section 5, item 1).

### 1.3 The flat direct route (`orchestrate/flat_nf1.rs`)

The direct classifier for giant flat taxonomies reads a strict line grammar:
prefixes, one ontology header, class and object-property declarations, named
`SubClassOf(A B)`, existential leaves `SubClassOf(A ObjectSomeValuesFrom(r
B))`, and a positive simple RBox; `A ⊑ owl:Thing` and `owl:Nothing ⊑ A` are
dropped as valid. Lean: `ELFlatNF1.flatNF1Leaf_sub_iff_flatReach` and
`flatNF1RBox_sub_iff_flatReach` prove that on this fragment the completion
relation equals reachability in the named-edge graph (edge-only components
removed by `ELTaxonomyEdgeElision.sub_iff_classProjection`). The same file's
sparse-Horn and mixed-definition readers are separate procedures (section 5).

## 2. Proof chain and theorem names

```
OWL EL ontology ──translateEL──▶ NF1–NF7 ──ELWorklist.classify──▶ rows + flag
frontend clauses ──recognizeEL──▶ NF1–NF7 ──ELWorklist.classify──▶ rows + flag
```

### 2.1 Normalization (existing)

| theorem | file | plain statement |
|---|---|---|
| `translateEL_correct` | `OWLFrontend/ELTranslateCorrect.lean` | For requested classes `A`, `B`: the OWL EL ontology entails `A ⊑ B` (direct semantics) iff the normal forms entail it. |
| `translateEL_isSome` | same | Every OWL EL ontology is translated. |
| `recognizeEL_entails_iff` | `ELCommonSourceRecognizer.lean` | When the recognizer accepts a clause set, the clauses entail `A ⊑ B` iff the recognized normal forms do (n-ary conjunctions and Skolem pairs included). |
| `recognizeEL_unsat_iff` | same | The clause set has no model iff the normal forms are inconsistent. |
| `compileConjunction_*`, `rawExistentialPair_sat_iff` | `ELNormalization.lean`, `ELRawNormalization.lean` | Conservativity of the conjunction chain; the Skolem pair is equisatisfiable with `A ⊑ ∃R.B`. |

### 2.2 Completion calculus (existing)

| theorem | file | plain statement |
|---|---|---|
| `sub_sound`, `edge_sound` | `ELCompletion.lean` | Every derived label fact and edge holds in every model. |
| `canon_models`, `subsumption_complete` | same | The alive contexts form a model; an entailed `A ⊑ B` is derived, or `A ⊑ ⊥` is. |
| `top_bottom_sound`, `top_bottom_complete` | same | `⊤ ⊑ ⊥` is derived iff the ontology has no model. |
| `entails_iff_materialized_on`, `unsat_iff_materialized_on` | `ELCompletionRelativeRefinement.lean` | A store that is sound and closed on a universe containing the fillers gives the exact taxonomy and inconsistency flag. |

### 2.3 The worklist algorithm (new, `ELWorklist.lean`)

`ELWorklist.saturate top bottom O U` runs a worklist with Rust's rule
discipline (section 6) for `2 * bound U R + 1` iterations, where
`bound U R = |U|² + |U|·|R|·|U|` counts the possible facts.

| theorem | plain statement |
|---|---|
| `saturate_queue_nil` | **Termination**: the queue is empty when the budget ends (the measure `2·(bound − facts) + queue` drops at every iteration). |
| `saturate_sound` | **Soundness**: every stored label fact and edge is derivable. |
| `saturate_closedOn` | **Completeness**: the final store is closed under every rule on the context universe. |
| `saturate_sub_iff`, `saturate_edge_iff` | The stored label and edges of every context are exactly the derivable ones. |
| `saturate_entails_iff` | For every context `a`: `O ⊨ a ⊑ b` iff `⊥` or `b` is in the stored label of `a`. |
| `saturate_unsat_iff` | `O` is inconsistent iff `⊥` is in the label of `⊤`. |

Assumptions: the universe `U` contains `⊤`, `⊥` and every concept of `O`
(`UniverseOK`); `classify` uses `contextUniverse`, which does. No
assumption on the ontology.

Key invariant (`Inv`, `ClosedMod`): every rule instance whose premises have all
been processed (stored and no longer queued) has its conclusion stored, and
every processed label fact `X ∈ L(c)` has registered its NF4 propagations
`(c, R, E)` for `∃R.X ⊑ E`. The generic step lemma `step_inv` reduces the
preservation to `Fires`: processing an item fires every instance in which it is
a premise and whose other premises are stored (for the NF4 propagation join:
processed).

### 2.4 Readout (new, `ELWorklist.lean`)

Rust publishes for every context other than `⊤`, `⊥` the row
`sub_super[c] \ {c, ⊤}` (with `⊥` printed as `owl:Nothing`) and the flag
`⊥ ∈ sub_super[⊤]`. `readSub` is the consumer's reading: inconsistent flag,
or `owl:Nothing` in the row, or `d = c`, `d = ⊤`, or `d` in the row.

| theorem | plain statement |
|---|---|
| `readSub_iff` | For every context `c` of the universe and every `d`: the published reading of `c ⊑ d` holds iff `O ⊨ c ⊑ d`. |
| `rows_exact`, `rows_cover` | Every published row is exact; every requested class other than `⊤`/`⊥` has a row. |
| `bottom_mem_row_iff` | `owl:Nothing` is in the row of `c` iff `c` is unsatisfiable (`c ≠ ⊥`, `⊤ ≠ ⊥`). |
| `readSub_equiv_iff` | Two classes are published as equivalent iff they are equivalent. |
| `inconsistent_iff` | The flag is set iff the ontology is inconsistent. |
| `classProjection_readSub_iff` | Edge elision: if no edge can contribute a class fact (`TaxonomyEdgeSafe`), saturating only NF1/NF2 gives the same exact reading. |

### 2.5 End to end (new, `ELAlgorithmEndToEnd.lean`)

| theorem | plain statement |
|---|---|
| `owlELClassify_exact` | For every OWL EL ontology and requested class list, every published bit `named[i] ⊑ named[j]` equals OWL 2 direct-semantics entailment. |
| `owlELClassify_isSome` | The procedure answers on every OWL EL ontology. |
| `owlELClassify_unsat`, `owlELClassify_inconsistent` | With requested IRIs the ontology does not mention, the bits read off class unsatisfiability and ontology inconsistency. |
| `clauseELClassify_exact` | Whenever the recognizer accepts a frontend clause set, every published bit between requested names equals clause entailment, and the flag equals clause-set inconsistency. |

### 2.6 The acyclic NF1 fast path (new, `ELAcyclicNF1.lean`)

`acyclic_nf1_taxonomy` answers NF1-only inputs (no roles, no NF1 out of
`TOP`, none into `BOTTOM`) without the worklist: drop self-loops and edges into
`TOP`, order the concepts topologically (Kahn; decline on a cycle), and union
successor closures in reverse order. The Lean model `acyclicNF1` uses a
Kahn-style generator (emit every remaining concept with no incoming edge from
a remaining concept) that is proved correct, so no run-time check remains.

| theorem | plain statement |
|---|---|
| `topoOrder_topo` | If the generator leaves no concept over, its order contains every concept and every edge goes forward in it. |
| `mem_closure_iff` | Over a topological order, the reverse-order union is exactly strict reachability. |
| `flatReach_keptEdges_iff` | Dropping self-loops and edges into `⊤` keeps reachability to every class other than `⊤`. |
| `acyclicNF1_exact` | Whenever the fast path answers, for every concept `c ≠ ⊥` the reading `d = c ∨ d = ⊤ ∨ d ∈ row c` is exactly `O ⊨ c ⊑ d`. |
| `acyclicNF1_consistent` | The fast path's `inconsistent: false` is exact. |

Not proved: that the generator answers on every acyclic input (declining is
safe; the worklist then answers). Refinement obligation: Rust's in-degree
Kahn emits a concept only after all its predecessors, the same invariant
(`GenInv`).

### 2.7 The flat direct route (new, `ELFlatDirect.lean`)

`flat_nf1.rs::classify_reader` on Lean OWL syntax: `flatItem` admits named
`SubClassOf(A B)`, `A ⊑ owl:Thing`, `owl:Nothing ⊑ A`, `A ⊑ ¬B`,
`A ⊓ B ⊑ ⊥`, `DisjointClasses` over named classes, existential leaves
`A ⊑ ∃r.B`, role inclusions, chains, equivalent/inverse/transitive/
symmetric/reflexive properties (any property but `owl:bottomObjectProperty`)
and declarations. `flatDirect` declines when a disjoint pair has a common
descendant and otherwise publishes, per class, the classes found by Rust's
search (`dfs`: mark the source, pop, skip seen, push successors).

| theorem | plain statement |
|---|---|
| `mem_reached_iff` | The search terminates (measure: stack length plus edges out of unvisited nodes) and returns exactly the classes strictly reachable from the source, minus the source. |
| `canon_model` | With inert disjointness, "x is in C iff x reaches C" with every role the full relation is a model. |
| `flatDirect_exact` | Whenever the route answers, `a = b ∨ b ∈ row a` is exactly OWL 2 direct-semantics subsumption, for all classes. |
| `flatDirect_consistent` | Whenever the route answers, the ontology is consistent and no class is unsatisfiable. |

### 2.8 KM's own clausification (new, `ELKMClausify.lean`)

`kmClausify` implements the Rust frontend's EL clause scheme on Lean OWL
syntax: one definer per distinct complex subexpression (shared, as in
Rust) with a full definition (`Q ≡ C1 ⊓ … ⊓ Cn`, `Q ≡ ∃r.C` with its own
Skolem function, `Q ≡ ⊤`, `Q ≡ ⊥`); `SubClassOf` as `X_C ⊑ X_D`;
`EquivalentClasses` both ways; `DisjointClasses` as `X_{Ci ⊓ Cj} ⊑ X_⊥`;
domains as `X_{∃r.⊤} ⊑ X_C`; role inclusions, chains split from the right
through fresh roles, transitivity `r ∘ r ⊑ r`, reflexivity `[] ⇒ r(x,x)`,
equivalent properties both ways. The output is a list of first-order clauses
in exactly the JSON shapes the Rust frontend emits.

| theorem | plain statement |
|---|---|
| `desugar_sat` | The axiom rewriting (disjointness, domains, equivalences, transitivity, reflexivity) preserves satisfaction. |
| `modelOf_valid` | Every OWL model gives a model of the clauses (Skolem functions chosen from the existential witnesses). |
| `interpOf_sat`, `ext_interpOf` | Every model of the clauses gives an OWL model in which each definer denotes its expression. |
| `kmClausify_entails_iff` | For requested classes, the clauses entail `a ⊑ b` iff the OWL ontology does (direct semantics). |
| `kmClassify_exact` | **End to end from OWL through KM's translation**: whenever the pipeline (clausify, recognize, worklist, readout) answers, every published bit is OWL subsumption. |

Totality (`ELKMClausifyTotal.lean`, 2026-11-28):

| theorem | plain statement |
|---|---|
| `cls_*`, `cls_conj` | Every clause shape `kmClausify` emits is in the recognizer's table (n-ary conjunctions of any length included). |
| `sortHalves_sorted` | The recognizer's bottom-up merge sort of Skolem halves returns a list sorted by function (previously only a permutation was proved). |
| `buildNF3Clauses_isSome` | The halves pair up whenever every function has one role half and one filler half with the function as body concept. |
| `recognizeEL_kmClausify` | The recognizer accepts every output of `kmClausify`. |
| `kmClausify_isSome` | The clausification is defined on every OWL EL ontology. |
| `kmClassify_total_exact` | **For every OWL EL ontology the pipeline answers, and every published bit between requested classes is OWL 2 direct-semantics subsumption.** |

### 2.8a Role-chain elimination by markers and role pruning (new, `ELRoleMarkers.lean`)

On the EL route `augment_with_chains_retaining_role_axioms` removes every raw
composition `r ∘ s ⊑ t` (chains and transitivity) from the clause stream and
adds marker clauses over fresh concepts; role inclusions and reflexivity stay
(checked on `km ofn` output: `__trans__r__C`, `__chain__s__C`, `__ria__…`).
The model works on NF1–NF7.

| theorem | plain statement |
|---|---|
| `below_sound` | In a model, a path along a word below `t` (by inclusions, compositions, reflexivity) is a `t`-edge. |
| `closeI_models` | A model of the rewritten ontology, with each role re-read as "a word below it connects the elements", is a model of the original, provided the concept axioms and edges are kept and every consumer fires along every word (`ConsumerOK`). |
| `entailsSub_iff_of_encoding`, `unsat_iff_of_encoding` | **Framework**: a rewriting that keeps concept axioms and edges, whose markers are definable from the original (`Extends`) and cover every consumer (`Covers`), preserves every subsumption between non-marker concepts and the consistency verdict. |
| `consumerOK_simple` | A consumer on a role with no composition below it needs only the kept raw consumer. |
| `consumerOK_trans`, `trans_extend` | `transitivity_clauses` (`∃R.C ⊑ P`, `∃R.P ⊑ P`, `P ⊑ D`) is complete when every composition below `R` is a transitivity axiom of its own super-role, and sound (`P := ∃R.C`) when `R` is transitive. |
| `consumerOK_chain`, `chain_extend` | `chain_clauses` (`∃S.C ⊑ Q`, `∃R.Q ⊑ D` per chain `R ∘ S ⊑ T`) is complete when the chain components are simple, and sound (`Q := ∃S.C`). |
| `transEncode_entailsSub_iff` | Concrete instance: dropping every composition and adding the three transitivity markers for one transitive consumer (all other consumers on simple roles) preserves the classification. |
| `prune_vacuous_entailsSub_iff`, `prune_vacuous_unsat_iff` | Deleting every axiom that reads a role no axiom produces (`elcomplete.rs::prune_vacuous_role_clauses`) preserves subsumptions and consistency (empty those roles). |

The regular role automata are treated in 2.8b. Earlier probes on the release
binary (`km classify --route elc`, 33 small ontologies: transitivity under
sub- and super-roles, equivalent roles, left/right-recursive chains, chains
of length 3 and 4, nested chains, reflexive components, transitive chain
components and targets, domain consumers, consumers into `owl:Nothing`)
all gave the entailed answer; no counterexample found.

Absorption (`trigger_absorb`) is off unless `KM_TRIGGER_ABSORB` is set, so it
is not on the default EL route; the other frontend passes are inventoried in
2.12.

### 2.8b Role automata (new, `ELRoleAutomaton.lean`, `ELRoleAutomatonBuild.lean`)

`regular_role_automaton_clauses` (and the backward half of
`chain_consumer_automaton_clauses`) encode a consumer `∃t.c ⊑ d` by an
automaton over role letters: markers `M_q`, `c ⊑ M_final`, `∃r.M_q' ⊑ M_q`
per move, `M_q' ⊑ M_q` per ε-move, `M_start ⊑ d`.

| theorem | plain statement |
|---|---|
| `gadget_consumerOK` | If the automaton accepts every word below `t` (a letter may also read a kept sub-role, or nothing through a reflexive sub-role), the consumer fires along every such word in every model of the rewritten clauses. |
| `family_models` | If every run of each automaton from start to final is a `t`-edge in every model of `O` (`RunSound`), "a run from `q` reaches `c`" interprets all markers of all automata at once, so they are definable. |
| `automatonEncode_entailsSub_iff`, `_unsat_iff` | **Encoding theorem**: dropping the compositions and adding the marker clauses of a family of automata preserves every subsumption between non-marker concepts and the consistency verdict, when every consumer is on a simple role or covered by a language-complete automaton, and every automaton is `RunSound`. |
| `unfold_runSound'` | The same for tables that are only sound in every model of `O` (`TablesSound`: listed sub-roles, chains, transitivity hold as relation inclusions), e.g. tables over representatives of equivalent roles. |
| `unfold_complete` | **Rust's unfolding is complete without cut-offs** (`ELRoleAutomatonComplete.lean`): if the tables list every role axiom of `O` over representatives `ρ` (`TablesComplete`: `t ⊑* ρ t`; a non-simple sub-role `r ⊑ s` with `ρ r ≠ ρ s` is listed under `ρ s`; a chain `r ∘ s ⊑ t` is listed as `(ρ r, ρ s)` under `ρ t`, or is transitivity of `ρ t` when all three share a representative; a role whose representative is not marked non-simple is simple) and the unfolding never meets a role of its stack again (`NoCut`), the automaton of `ρ t` accepts every word below `t`, modulo kept inclusions and reflexivity. Induction on the derivation of `Below`, for every unfolding contained in the final automaton. With `ρ = id` this is item 1 of the handoff (Rust's tables before C10). |
| `unfold_encode_entailsSub_iff` | Both halves in the encoding theorem: for one non-simple consumer role without cut-off (others simple and kept), dropping compositions and adding the markers of Rust's automaton preserves every subsumption between non-marker concepts. |
| `unfold_runSound` | **Rust's unfolding is sound**: `unfold` models `build` (fresh entry/exit states per unfolding, non-simple sub-roles nested, chain operands in sequence or as loops for `r = role` / `s = role`, the transitivity ε-move, the stack cut-off); whenever its role tables are read off `O`, every accepting run is a `t`-edge in every model of `O`. No regularity assumption. Proof by a closed state labelling (`T b := Opt ∘ T to`, `T a := Lopt ∘ t ∘ T b`). |

So the definability half of the framework holds for Rust's construction in
general, and the completeness half whenever no unfolding is cut off. Cut-offs:

* through a chain operand back to a role on the stack (C8) the language is
  recursive and the cut-off loses words; Rust fails closed there;
* through sub-roles only (equivalent roles stated as two inclusions) the
  automaton also lost words, and with left-recursive chains the answers were
  wrong (C10, section 3): the 2026-11-28 "definer rescue" holds only for
  right-recursive chains, where the lost recursion sits at the end of the
  word and the definer `Q ⊑ ∃u.C` re-creates a `u`-edge after each step; with
  `u ∘ p ⊑ u`, `v ∘ q ⊑ v` the lost words `u p q …` have no accepted suffix,
  so nothing re-creates the edge. Fixed: Rust now builds the automaton over
  one representative per class of equivalent roles (the tables of
  `TablesComplete` with `ρ` the representative), so a role meets its stack
  again only through a chain operand, and it fails closed on every cut-off.
  Rust's "not recursive" is then exactly `NoCut`, so every automaton Rust
  emits is covered by `unfold_complete` and `unfold_runSound'`.

`chain_consumer_automaton_clauses` (forward `F_q` and inverse-letter
markers; ranges, `∀`, consumers over inverse proxies; never on
`--route elc`, which declines them). Since the merge of
`goal/frontend-automata` (6148d591, see `docs/FRONTEND-AUTOMATA.md`) it
builds its automaton like `regular_role_automaton_clauses` but over
**letters** `(role, forward?)`: one representative per class of letters that
include each other, the members' sub-letters and chains mapped to
representatives (a converse member contributes its chains reversed), a
chain inside one class or a transitive member makes the class transitive,
and the move of a class reads every member letter. Sub-letter cycles are
collapsed, so a cut-off can only be reached through a chain operand (C8),
and the builder refuses (counted as dropped `RoleChainConsumer`) exactly
then, or when the consumer is not representable. The former `lossy_cut` /
`sub_cut` case analysis (C10 second builder) and its informal argument are
gone. Lean: `CBAlg/FrontRIAConsumer.lean`, `km_consumer_lang`: when the
unfolding of the consumer letter's representative meets no stack (Rust's
`recursive` unset implies it, `km_consumer_nc`), the automaton accepts
exactly the letter words of the letter and every move reads every letter
word of its letter (the `AdmR` conditions). Not modelled: letter resolution,
determinization and the two "already covered" shortcuts after the
automaton. Unit test
`chain_consumer_markers_fail_closed_on_equivalent_role_cut_offs` (now: no
cut-off over letter representatives).

### 2.12 Default frontend passes on the EL route (inventory)

From `frontend/mod.rs` (`ofn` to clauses), with no `KM_*` variable set and
route `elc`:

| pass | default on the EL route | status |
|---|---|---|
| `top_role::elide_vacuous_inclusions` (+ RBox rows) | on when the builtin top role occurs only as a super-role | proved: `ELFrontendPasses.elideWriteOnly_entailsSub_iff`, `_unsat_iff` (delete inclusions into a role nobody reads; read it as the full relation) |
| `normalise_with_native_cardinality` | on | the EL clause scheme is `ELKMClausify` (2.8); absorption off gives full definitions (`want_dirs` = both); `emit_structural_subclass` runs only with `trigger_absorb` (off) |
| `polarity_definers` | on | no-op on EL: it acts only on complement definers `Q ≡ ¬A`, which EL input never creates; proved exact anyway (`PolarityDefiners.lean`) |
| `hoist_common_disjuncts` | off (`KM_ABSORB_HOIST`) | not on the route; adds only entailed `⊤ ⊑ X` |
| `augment_with_chains_retaining_role_axioms` | on | 2.8a, 2.8b; `forall_transitivity_clauses` reads universal consumers only (none in EL); `transitive_chain_compose_clauses` (`KM_TRANS_CHAIN_COMPOSE`) and `role_automaton_reachability_clauses` (`KM_ROLE_AUTOMATON`) are off; split long chains over fresh `__chain__` roles stay as raw compositions, which the framework allows (`base ⊆ O`) |
| `nominal_clauses`, ground ABox | only with individuals | outside the OWL EL fragment of 1.2 |
| `domain_consumer_chain_clauses` | on (`KM_NO_CHAIN_DOMAIN` disables) | instances of `chain_clauses` / `transitivity_clauses` with filler `⊤` (`consumerOK_chain`, `consumerOK_trans` with `c = ⊤`) |
| `chain_consumer_automaton_clauses` (DomainRange) | on | backward markers as in 2.8b; ranges make the route decline |
| `domain_range_clauses` | on | domains are NF4 `∃r.⊤ ⊑ D` (in `ELKMClausify`); ranges are residual (decline) |
| `prune_dead_inverse_bridges`, `prune_inert_role_bridges` | only with inverse/symmetric roles | outside the route (inverses decline) |
| `bottom_prepass` | skipped for routes `elc`/`elc_cert` (`route_needs_bottom_prepass`) | not on the route |
| `empty_range_constraints`, datatype relations | only with data properties | outside the OWL EL fragment |
| `elcomplete::prune_vacuous_role_clauses` | on | proved (2.8a) |

### 2.9 The sparse-Horn reader (new, `ELSparseHorn.lean`)

`classify_sparse_horn_reader` after this branch's fixes, on its parsed rule
set (`SH`: named edges, existential edges `s ⊑ ∃r.f`, conjunctive rules with
or without head, existential-left rules `∃r.F ⊑ H`, mixed definitions
`H ≡ N1 ⊓ … ⊓ ∃r1.F1 ⊓ …`, transitive roles). `sparseHorn` runs Rust's
rounds: per rule, the classes satisfying its body in the current graph (for
existentials: an existential edge below the class with filler below `F`,
chained through further existential edges for a transitive role) get the
edge to its head; a headless rule some class satisfies declines; stop when a
round adds nothing; publish the search closure.

| theorem | plain statement |
|---|---|
| `hasTarget_sound`, `additions_sound` | Every edge a round adds is entailed by the rule set. |
| `canon_sat` | At a fixpoint without clash, "x is in C iff x reaches C", with existential edges as roles (transitively closed where declared), is a model. |
| `sparseHorn_exact` | Whenever the reader answers, `a = b ∨ b ∈ row a` is exactly entailment by the rule set. |
| `sparseHorn_consistent` | Whenever the reader answers, the rule set has a model with every class non-empty. |

Union definitions (new, `ELSparseHornUnion.lean`). Since C6 a union
`D ≡ A1 ⊔ … ⊔ An` is read only without conjunctive, mixed and
existential-left rules; the remaining fragment is named edges, existential
edges, unions and transitive roles. The model `sparseUnion` starts from the
named edges plus `Ai ⊑ D` (`Ai ≠ D`, as Rust) and adds, per round, `D ⊑ X` for
every `X` that every alternative reaches.

| theorem | plain statement |
|---|---|
| `adds_sound`, `loopU_spec` | Every edge a round adds is entailed; at the fixpoint no union adds an edge. |
| `counter_sat` | At the fixpoint, "the probe is in every class that does not reach `b`; a witness is in every class; every role points to the witness" is a model. |
| `sparseUnion_exact` | Whenever the reader answers, `a = b ∨ b ∈ row a` is exactly entailment. |
| `sparseUnion_consistent` | The fragment always has a model with an element in every class, so `consistent: true` is exact, also with positive class assertions. |

Nominal definitions: C9 showed the "inert nominal" argument false with
existentials; the reader now declines a nominal definition together with any
existential edge, existential-left rule, mixed rule with an existential
operand or transitive role. Without existentials the definition is inert:
`ELSparseHornNominal.nominal_inert` proves that on the existential-free
fragment (`NoEx`), entailment over the models where `D` denotes one element
equals plain entailment, when `D`'s closure fires no headless rule (counter-
models: one element of type `closure(a)`, plus one of type `closure(D)` when
`D ∉ closure(a)`; singleton models cover every `n` without
`DifferentIndividuals`). Not modelled: the link from the reader's
acceptance condition to `NoEx`, which the C9 decline gives directly.

ABox typing (C5 fix, new, `ELSparseHornABox.lean`). `sparseHornABox` adds to
`sparseHorn` the reader's ABox check: class assertions `i : A` and
existential assertions `i : ∃r.F` are admitted only in the shapes Rust admits
(no mixed rule with an existential operand; existential assertions also
without existential-left rules); each individual's asserted classes are
closed (`tyLoop`, Rust's stack loop) under the saturated graph, conjunctive
rules with a head and existential-free mixed rules; a headless rule firing on
a closure declines.

| theorem | plain statement |
|---|---|
| `tyLoop_spec` | The closure contains the asserted classes and is closed under every rule step. |
| `aboxModel_sat` | The canonical model plus one element per individual, typed by its closure, with the role edges of its classes and its existential assertions, satisfies the rule set (existential-left rules: a successor comes from an existential edge of a class in the type, which at the fixpoint already has the rule's head). |
| `sparseHornABox_consistent` | Whenever the reader answers, the rule set with the ABox has a model, so `consistent: true` is right. |
| `sparseHornABox_exact` | Whenever the reader answers, `a = b ∨ b ∈ row a` is exactly entailment by the rule set with the ABox. |

The fuel of `tyLoop` is a Lean artifact (Rust's loop has none; running out
declines, which is safe).
Refinement (2026-11-28): the Rust rounds themselves (`engine/src/sparsecore.rs`,
called by the reader whenever no union definition is present) are proved
against `additions`, `clash` and `canon_sat` of this model, on their Aeneas
translation, with termination; see `docs/EL-RUST-REFINEMENT.md` section 10
(`FlatCore.saturate_total_spec`, `sparse_rows_exact`).
Not covered: the OWL line parser,
and that the round budget (`|V|² + 1`) never runs out (declining on budget is
safe).

### 2.10 The empty-taxonomy screens (new, `ELEmptyTaxonomy.lean`)

`pure_leaf_source_screen` and `positive_abox_empty_taxonomy_screen` publish
an empty taxonomy and `consistent: true` when every TBox axiom is `A ⊑ E`
with `E` a positive expression without a named top-level conjunct, every ABox
axiom a positive class assertion, and the rest declarations or positive role
axioms (`screenAxiom`, a superset of both screens' grammars).

| theorem | plain statement |
|---|---|
| `emptyScreen_exact` | On an accepted ontology `a ⊑ b` is entailed iff `a = b`, so the empty publication is exact. |
| `emptyScreen_consistent` | An accepted ontology is consistent. |

The model: an extra element in every class, each class `a` also containing
the element `a`, every role full, every individual the extra element.

### 2.11 Non-vacuity (new, `ELNonVacuity.lean`)

Every conditional main theorem has its hypotheses met on a real input:
`derivable_closed_sound` (for every ontology the derivable facts form a
`ClosedState` and `SoundState`); the worklist's `UniverseOK`,
`ClosedStateOn` and `SoundState` on a concrete ontology with NF1–NF4, NF6,
NF7 and reflexivity; `kmClassify` answering and the recognizer accepting on a
concrete OWL EL ontology (with transitivity and a conjunction); `flatDirect`
answering; the empty-taxonomy screen accepting; the acyclic fast path's six
hypotheses and its answer; `SH.WF` and `sparseHorn` answering with a
conjunctive and an existential-left rule; the union fragment answering and
adding a common-super edge; all hypotheses of `transEncode_entailsSub_iff`;
a vacuous role for the pruning theorem; all hypotheses of
`automatonEncode_entailsSub_iff` for a transitive role with its two-state
automaton; `TablesOf` and a non-empty `unfold` automaton for
`unfold_runSound`; for `unfold_complete` and `unfold_runSound'` the C10
input over the representative of `{u, v}` (`TablesComplete`, `TablesSound`,
`NoCut`, and the word `u p q` accepted); `sparseHornABox` answering on a rule
set with an assertion, and declining on the C5 input; a write-only role for
top-role elision; `NoEx` and a clash-free nominal class for `nominal_inert`. Checked by `decide`/`simp`, no
`native_decide`.

## 3. Counterexamples found (Rust, not the Lean model)

**C1. Source classes named `⊤` or `⊥` (soundness bug).** The interner of
`elcomplete.rs` reserves the strings `⊤` (U+22A4) and `⊥` (U+22A5) for
`TOP`/`BOTTOM`, but `frontend/iri.rs::reserved_internal_prefix` does not
escape them. A legal IRI with that local part collides:

```
Prefix(:=<http://e.org/>)
Ontology(<http://e.org/o>
SubClassOf(:A <http://e.org/⊥>)
SubClassOf(:B <http://e.org/⊤>)
SubClassOf(<http://e.org/⊤> :C)
)
```

`km classify` (default route and `--route elc`, binary of 27 Oct 2026)
answers `:A` unsatisfiable and `:A ⊑ :C`; neither is entailed (only
`:B ⊑ :C`, `:B ⊑ ⊤-class`, `⊤-class ⊑ :C`, `:A ⊑ ⊥-class` are). The current
ELC worker (`km elc`, built from this branch) still reads a clause over the
concept `⊥` as `owl:Nothing` (`"A":["C","owl:Nothing"]`). Fix: add `⊤` and `⊥`
to `reserved_internal_prefix` (done on this branch, section 7); with it the
frontend emits `km_src_⊥` / `km_src_⊤` and `km classify` gives the correct
answer above (with declarations added, which the current parser requires).

**C2. Duplicate Skolem halves (incompleteness at clause level).** `to_nf`
keys existential halves by `(body concept, function)` and keeps only the last
role half and the last filler half. The clause set
`A(x) ⇒ R(x,f(x))`, `A(x) ⇒ B(f(x))`, `A(x) ⇒ C(f(x))`,
`R(x,y), B(y) ⇒ D(x)` entails `A ⊑ D`, but `to_nf` reads only `A ⊑ ∃R.C`
and misses it; a function shared by two body concepts loses
`A ⊓ B ⊑ ∃R.(C ⊓ D)` the same way. The current frontend gives every
existential its own definer and Skolem function, so this is not reachable from
OWL input today; it is a frontend-contract assumption that Rust does not
check. The Lean recognizer declines such input.

**C3. Classes equivalent to `owl:Thing` are not published (missing output).**
Rust prints no row for `TOP`, so `SubClassOf(owl:Thing :G)` with `:G`, `:A`
declared yields only `:A ⊑ :G`; `:G ≡ owl:Thing` is not reported. The same
holds on every route tried (`elc`, `cb_plain1`, `ht_general`, `lean`), so this
is a gap of the shared output contract, not of the ELC worker alone.

Intended output contract: for a consistent ontology the classification states
every entailed subsumption between named classes and the two built-ins, that
is (a) `A ⊑ B` for named `A ≠ B` (field `subsumptions`), (b) `A ⊑ owl:Nothing`
(field `unsatisfiable`), and (c) `owl:Thing ⊑ A`, i.e. `A ≡ owl:Thing`
(missing today; proposed as a field `equivalent_to_thing`, serialized only
when non-empty so the current shape is unchanged otherwise). For an
inconsistent ontology `consistent: false` stands for every subsumption.
`ELWorklist.readSub_iff` already proves the `⊤` row exact (`c = ⊤` is a
context of the universe), so the ELC side of (c) is covered by the proof.

Not fixed on this branch: it needs a new field in `Classification`, the ELC
result (`ElResult`, the compact binary worker wire), the CB, HT and flat
route results, and every consumer (Protégé plugin, oracle comparison); that is
not small. Recommended as a separate change.

**C4. Rust does not seed the `⊥` context.** `init_state` skips `BOTTOM`, so an
edge to filler `⊥` (`A ⊑ ∃R.⊥`) would not make `A` unsatisfiable. The Rust
frontend never emits such an NF3 (an existential with filler `owl:Nothing`
gets a definer with empty head), so it is unreachable except through C1. The
Lean model seeds every context.

**C5. Sparse-Horn reader misses ABox inconsistency (soundness bug, fixed on
this branch).** `classify_sparse_horn_reader` typed an individual by closing
its asserted classes under the class graph only, not under conjunction rules.
`i : A`, `i : B`, `A ⊓ B ⊑ C`, `C ⊓ A ⊑ ⊥` (inconsistent) was answered
`consistent: true` on a 27 MB generated source (route `sparse_horn_taxonomy`;
the full pipeline answers `consistent: false`). Fix: close individual types
under the conjunctive rules too, and decline when assertions meet a mixed rule
with an existential operand.

**C6. Sparse-Horn reader misses subsumptions through unions (completeness
bug, fixed on this branch by declining).** A union definition is used only
through the common-super rule. `Def ≡ A1 ⊔ A2`, `A1 ⊓ E ⊑ Z`, `A2 ⊓ E ⊑ Z`,
`C ⊑ Def`, `C ⊑ E` entails `C ⊑ Z`; on a 141 MB generated source the reader
(route `sparse_horn_taxonomy`) omits it, the full pipeline reports it. Fix:
the reader now declines when a union definition occurs together with a
conjunctive, mixed or existential-left rule. This may send some large
mixed-definition sources to the full pipeline (slower, exact).

**C7. Sparse-Horn reader ignores role inclusions under mixed definitions
(completeness bug, fixed on this branch by declining).** Role inclusions,
inverses and equivalent roles were refused only together with
existential-left rules, but a mixed definition with an existential operand
reads roles the same way: `r ⊑ s`, `X ⊑ ∃r.F`, `X ⊑ A`, `D ≡ A ⊓ ∃s.F` entail
`X ⊑ D`, which the reader missed (unit test). Fix: decline that combination,
and existential assertions together with such a mixed definition.

**C8. Role automata lose words recursive through a chain operand
(completeness bug, fixed on this branch by failing closed).** KM's OWL 2
regularity check (`conformance/roles.rs`) orders chain operands below the
chain target and forbids only a sub-role path from the target back to an
operand. It accepts

```
SubObjectPropertyOf(ObjectPropertyChain(:a :b) :x)
SubObjectPropertyOf(ObjectPropertyChain(:c :d) :y)
SubObjectPropertyOf(:x :c)
SubObjectPropertyOf(:y :a)
EquivalentClasses(:D ObjectSomeValuesFrom(:x :C))
EquivalentClasses(:A ObjectSomeValuesFrom(:a ObjectSomeValuesFrom(:b
  ObjectSomeValuesFrom(:d ObjectSomeValuesFrom(:b :C)))))
```

(order `a, b < x`, `c, d < y`). `L(x) = (x | a b | y b | c d b)(d b)*` is
regular, and `a b d b ⊑ x` (`a b ⊑ x ⊑ c`, `c d ⊑ y ⊑ a`, `a b ⊑ x`), so
`A ⊑ D` is entailed. `km classify` (default route and `--route elc`, release
binary of 28 Nov 2026) answered no subsumption with `dropped: 0`. Cause:
`build` unfolds `x → a → y → c → x` and cuts the second `x` off at its letter,
so `(d b)^k`, `k ≥ 2`, is lost; with a range consumer instead (`Range(x, D)`,
`D ⊓ C ⊑ ⊥`) the default route missed the unsatisfiability of `A` the same
way (`chain_consumer_automaton_clauses` has the same cut-off). Fix: both
builders record whether a cut-off was reached through a chain operand; such a
consumer is counted in `unencoded_chain_consumers` (reported as dropped
`RoleChainConsumer`, so no complete answer is published). Cut-offs through
sub-roles only (equivalent roles) keep their encoding. Unit test
`chain_recursion_through_operands_fails_closed`.

**C10. Role automata lose words through equivalent roles (completeness
bug, fixed on this branch).** With equivalent roles stated as two inclusions
and a left-recursive chain on each,

```
SubObjectPropertyOf(:u :v) SubObjectPropertyOf(:v :u)
SubObjectPropertyOf(ObjectPropertyChain(:u :p) :u)
SubObjectPropertyOf(ObjectPropertyChain(:v :q) :v)
SubClassOf(ObjectSomeValuesFrom(:u :C) :D)
SubClassOf(:A ObjectSomeValuesFrom(:u ObjectSomeValuesFrom(:p ObjectSomeValuesFrom(:q :C))))
```

entails `A ⊑ D` (`u p ⊑ u ⊑ v`, `v q ⊑ v ⊑ u`). `km classify` (release
binary from eef27ab1, default route, `--route elc`, `ht_general`,
`cb_plain1`, `lean`) answered no subsumption with `dropped: 0`; with
`EquivalentClasses` for both axioms, and with the consumer on `v` (word
`v q p`), the same. Without the equivalence (both chains on `u`) `A ⊑ D` was
found. Cause: `build` unfolds `u`, then `v` (sub-role), meets `u` again and
keeps only its letter, so the automaton reads `(u|v) q* p*`; the cut-off was
deliberately not failed closed (C8 fix) because the right-recursive probes
of 2.8b were rescued by definers, which does not happen here (no suffix of
`u p q` is accepted). Fix: `regular_role_automaton_clauses` builds the
automaton over one representative per class of equivalent roles (least
name): its sub-roles and chains are those of all members, mapped to
representatives, and a chain whose roles all fall into the class is
transitivity; any remaining cut-off (only through chain operands) fails
closed. Unit test `equivalent_roles_keep_every_member_chain` evaluates the
marker clauses on the path `u p q` (fails before the fix: `consumer on u
must fire along u p q`). Range, domain and `∀` variants (probes `l4`–`l7`,
`m4`) are listed with the end-to-end check below.

**C9. Sparse-Horn reader treats nominals as inert with existentials
(completeness bug, fixed on this branch by declining).** The reader accepts
`D ≡ {i1,…}` when every enumerand's only explicit type is `D`, arguing the
nominal cannot change the taxonomy. With existentials it can: `D ≡ {i}`,
`i : D`, `A ⊑ D`, `A ⊑ ∃r.D`, `∃r.A ⊑ C` entail `A ⊑ C` (every `A` is `i`,
and so is its `r`-successor, so `i ∈ ∃r.A`); the rounds never derive it.
Fix: decline a nominal definition together with any existential edge,
existential-left rule, mixed rule with an existential operand or transitive
role. Unit test `sparse_horn_nominal_with_existentials_is_not_inert`; before
the fix the reader answered this input with no subsumption (test failed with
`A ⊑ C missing: rows {}`).

**C11. Sparse-Horn reader ignores members of a nominal class that are not
enumerands (completeness bug, fixed on `goal/release-merge` by declining,
1 Dec 2026).** The acceptance check above looks only at the enumerands'
types. `D ≡ {i}`, `i : D`, `j : D`, `j : E` entail `D ⊑ E` (`j` is `i`), and
with `DifferentIndividuals(i, j)` the source is inconsistent; the reader
answered neither. Fix: decline when an individual asserted into a nominal
class is not one of its enumerands. Unit test
`sparse_horn_nominal_with_an_unlisted_member_declines`. Not modelled in Lean
(the link from the acceptance condition to `nominal_inert` was already open).

End-to-end check (release `km` rebuilt from eef27ab1, 28 Nov 2026; outputs in
`docs/el-probes-2026-11-28.txt`): the C8 input now reports `dropped: 4`
(default) and `--route elc` refuses (4 `RoleChainConsumer` dropped); the
range variant `dropped: 3`; the sub-role-cycle probes of 2.8b still give
`A ⊑ D` with nothing dropped; all 37 earlier chain probes answer on both routes
with `dropped: 0`. C9 on a 56 MB generated source (12 000 padded flat classes
plus the C9 axioms) now publishes `A ⊑ C` and `A ⊑ D`; which route answered
was not logged.

End-to-end check of C10 (release `km` rebuilt from 38e13735, 28 Nov 2026;
outputs in `docs/el-probes-c10-2026-11-28.txt`, inputs in
`docs/el-probes-c10/`): `l1`–`l3` (backward consumer on `u` or `v`, with
`SubClassOf` or `EquivalentClasses`) now give `A ⊑ D` on the default route
and `--route elc` with `dropped: 0` (before: no subsumption); the range,
domain and `∀` variants `l4`–`l7`, `m4` (served by
`chain_consumer_automaton_clauses` or the domain encoding) gave the entailed
answer before and after (`A` unsatisfiable, or `A ⊑ D`); every earlier probe
(the 37 chain probes, `a2`–`a5`, `b1`–`b7`) gives the same output as before
the fix, so the C8 drops (`a2`, `a3`, `a5`) are unchanged.

(Superseded by the `goal/frontend-automata` merge: `lossy_cut` is gone and
`l4`–`l7`, `m4`, `b6` are encoded again with `dropped: 0`; see the merge
re-run below.) After the second builder fails closed (`lossy_cut`; outputs in
`docs/el-probes-c10b-2026-11-28.txt`): the same answers everywhere, but the
range, `∀` and domain consumers over the C10 roles (`l4`–`l7`, `m4`, and
`b6`, a domain consumer over right-recursive equivalent roles) now report
`dropped: 1`, and `--route elc` refuses `l5` and `b6`. Their answers were
right, but no proof covers them; a domain consumer needs only first letters,
which a narrower condition could use (not done). Every other probe is
unchanged.

Merge re-run (release `km` from d74bca5c, the merge of
`goal/frontend-automata`; outputs in `docs/el-probes-merge-2026-11-28.txt`,
script `tools/el_probes.sh`): the 9 C10 inputs, `a3`, `b6` and the 15
`chain_probes`, default route and `--route elc`. `l4`–`l7`, `m4` and `b6`
now give their entailed answers with `dropped: 0` (`b6` and `l5` also on
`--route elc`; `l4`, `l6`, `l7`, `m4` stay outside `--route elc`, a range
or `∀` consumer); `l1`–`l3`, `l1ctl` unchanged. `a3` (dropped 3) and `c8`
(dropped 6), recursive through a chain operand, are still refused. No probe
gives a different answer from the earlier runs. The earlier probes `a1`–`z9`
of `docs/el-probes-2026-11-28.txt` were not kept as inputs and were not
re-run.

Test note: `cargo test --lib orchestrate::` shows 7 failures in `abox_rows`
and `realize` (JSON parse of a worker's output); they fail identically
without this branch's changes (checked on
`values_through_anonymous_excursions_without_realize`).

## 4. Assumptions

- The ELC semantics (`ELCompletion.Interp`) interprets the two distinguished
  concepts as total and empty. On the clause route this is justified by
  `recognizeEL` choosing them from the source or fresh; on the OWL route by
  `translateEL` reserving the indices.
- Termination is stated with an explicit budget (`2 · bound + 1`), not
  well-founded recursion; `saturate_queue_nil` proves the budget is never the
  reason the loop stops.
- Sets are lists in the model (membership tests by `decide`), so the model is
  executable but not fast; speed is a refinement concern.

## 5. What remains

Algorithm level:

1. The Rust frontend's OWL-to-clause step is modelled for its core scheme
   (2.8) with `kmClassify_exact` and `kmClassify_total_exact` (the pipeline
   answers on all of OWL EL; closed 2026-11-28). The chain/transitivity
   rewriting is modelled with a framework theorem and the two one-level
   Rust encodings, vacuous-role pruning is proved (2.8a); role automata:
   encoding theorem, soundness of Rust's unfolding, and its completeness
   without cut-offs proved (2.8b); Rust fails closed on every cut-off since
   the C10 fix, so the backward automata of the EL route are covered.
2. (closed 2026-11-28: the fast path's order generator is proved correct.)
3. The flat route's direct classifier (2.7) and the Horn core of its
   sparse-Horn reader (2.9) and its union fragment are modelled and proved
   exact, and so are its nominals without existentials and its ABox typing
   (2.9); the line parser is not. The
   positive-ABox and pure-leaf screens are proved exact (2.10), on Lean OWL
   syntax rather than on their line grammar.
5. Still open after the 2026-11-28 follow-up (recognizer totality is now
   closed, `ELKMClausifyTotal`; the rewriting passes are covered by 2.8a
   except the regular role automata; the sparse-Horn union fragment is
   proved exact, 2.9): nothing on the sparse-Horn reader beyond the line
   parser (nominals and ABox typing closed in the third and fourth
   follow-ups). C6 keeps its coarse decline;
   C3 stays documented and unfixed (coordinator decision).
4. Inverse-bridge preprocessing and vacuous-role pruning
   (`prepare_inverse_bridges`) run only with certificates on; they are outside
   the pure route.

Fourth follow-up (2026-11-28): Rust's role-automaton unfolding is proved
complete when no unfolding is cut off (`unfold_complete`, also over
representatives of equivalent roles), the sub-role-only cut-off turned out
wrong (C10) and is fixed, so every automaton Rust now emits is proved sound
and complete; the sparse-Horn ABox typing check is proved
(`sparseHornABox_consistent`, `_exact`). Open:

- the forward and inverse-letter markers of `chain_consumer_automaton_clauses`:
  the automaton is proved (`FrontRIAConsumer.km_consumer_lang`, merged from
  `goal/frontend-automata`; refuses only on cut-offs through a chain
  operand); the letter resolution, determinization and "already covered"
  shortcuts after it are not modelled; it serves ranges, `∀` and inverse
  proxies on the default route only;
- narrowing the C8 drop (handoff item 3, not done): after the C10 fix the
  drop condition is exactly the proved condition (`NoCut`); a narrower one
  needs a language argument per consumer kind (e.g. domain consumers need
  only first letters, as in probe `a3`), not attempted;
- the line parser, the round budget, C3 (unchanged decisions).

Third follow-up (2026-11-28): the role-automaton framework and Rust's
unfolding's soundness are proved (2.8b), top-role elision is proved and the
other default passes inventoried (2.12), C8 and C9 found and fixed. Open:

- language completeness of `unfold` without cut-offs, and the definer rescue
  for sub-role-only cut-offs (2.8b) (fourth follow-up: completeness proved,
  rescue false, C10);
- the sparse-Horn reader's ABox typing (C5 fix) in Lean (fourth follow-up:
  proved); the nominal case without existentials is proved
  (`nominal_inert`).

Earlier handoff plan (2026-11-28, now executed as above):

- Role automata: model an automaton as states, final states (`C ⊑ M_f`),
  transitions (`∃r.M_q' ⊑ M_q`), ε-moves (`M_q' ⊑ M_q`) and an initial state
  (`M_s ⊑ D`); prove `ConsumerOK` from "every word `w` with `Below O w t` is
  accepted" (induction on the path, as in `consumerOK_trans`) and
  `Extends` from "every accepted word is below `t`" (`M_q := ∃ accepted
  path to C`). Then show Rust's unfolding (`regular_role_automaton_clauses`,
  `chain_consumer_automaton_clauses`, `domain_consumer_chain_clauses`)
  builds an automaton with both language properties; that part needs the
  Rust construction read in detail (`preprocess.rs` lines 834–1600).
- Sparse-Horn: nominal definitions `D ≡ {i1,…}` (`equivalent_named_one_of`)
  and individual typing with conjunctive rules (the C5 fix, `flat_nf1.rs`
  around line 1755) are unmodelled.
- Other default EL-route passes (hoisting and the rest of `normalise.rs`,
  `bottom_prepass.rs`, `top_role.rs`) are not yet inventoried.

Refinement level (later task): sections 6 and the list of differences below.

## 6. Intended correspondence with `run_inner` (refinement plan)

Carried out for the serial loop: see `docs/EL-RUST-REFINEMENT.md`
(`ELCore.core_saturate_exact`, a proof about the Aeneas translation of
`engine/src/elcore.rs`, which `run_inner` now calls on the pure route).

| Rust (`elcomplete.rs`) | Lean model (`ELWorklist.lean`) |
|---|---|
| `Item::Sub(c,d)`, `Item::Edge(c,r,d)` | `Item.sub c d`, `Item.edge c r d` |
| `sub_super[c]`, `edges[c]` | `WS.facts` (one duplicate-free list) |
| `in_by_role[(d,r)]`, `in_roles[d]` | `parents`, `inEdges` (filters of `facts`) |
| `edges[d]` scan for NF7 | `outEdges` |
| `prop[(c,R)]` (ELK propagations) | `WS.prop` |
| `worklist` (FIFO or per-context) | `WS.queue` (order irrelevant to the proof) |
| `add_sub`, `add_edge`: insert, push if new | `WS.add` |
| `Idx::rules_of(d)`: `nf1_sups`, `nf2_cand`, `bottom`, `nf3_edges`, `nf4_axioms` | `nf1Sups`, `nf2Cands`, `Clause.nf5 d ∈ O`, `nf3Edges`, `nf4Axioms` |
| `nf7_by_pair`, `role_supers`/`role_sub` | `nf7Sups`, `nf6Sups` |
| `init_state` (`C ⊑ C`, `C ⊑ ⊤`) + `seed_reflexive_edges` | `init` / `initItems` |
| Sub arm: NF1, NF2, NF5, NF3, ⊥ back-propagation, NF4 registration + sub-side join | `subConcls` + registration in `process` |
| Edge arm: NF4 `prop` join, ⊥ check, NF7 (both positions), role lift | `edgeConcls` |
| `sub_super` readout in `classify_inner_mode_dense` | `row`, `rows`, `inconsistent` |

Differences the refinement proof must bridge (none changes the fixpoint):

1. Rust closes the role hierarchy once (`role_sub`, `reflexive_closed`) and
   lifts an edge to every super-role at once, and NF7 concludes all
   super-roles of the chain's role. The model lifts one NF6 step per processed
   edge. Obligation: `role_sub` is the reflexive-transitive closure of NF6.
2. Rust applies conclusions immediately while scanning; the model computes the
   conclusions of one item against the store at pop time. `step_inv` needs
   only that a step adds derivable facts, queues exactly the new ones, keeps
   the rest of the queue, and adds at least the `Fires` conclusions. A Rust
   step satisfies this, so the refinement can target `step_inv` directly.
3. Rust skips the `⊥` context (C4); equal results when no NF3 filler is `⊥`.
4. Rust's `fire_edge_nf4_batch` (frontier batching), the context-parallel
   engine and fresh inverse witnesses (certificate modes) are further
   schedules of the same rule instances or lie outside the pure route.
5. Hash sets versus lists: an abstraction function from Rust's tables to
   `WS`.

## 7. Rust change on this branch

`frontend/iri.rs::reserved_internal_prefix` also escapes `⊤` and `⊥`, so a
source class with that name becomes `km_src_⊤` / `km_src_⊥` and can no longer
collide with the ELC interner's reserved symbols (C1). The unit test
`source_names_that_look_generated_are_typed_as_named` covers both names; all
482 `frontend::` library tests pass.

Third follow-up: `frontend/preprocess.rs` (`regular_role_automaton_clauses`
returns its unencoded count; both automaton builders fail closed on a cut-off
reached through a chain operand, C8) and `orchestrate/flat_nf1.rs`
(`classify_sparse_horn_reader` declines nominals with existentials, C9), each
with a unit test.

Fourth follow-up: `frontend/preprocess.rs` (`regular_role_automaton_clauses`
builds its automata over representatives of equivalent roles and fails
closed on every cut-off; `chain_consumer_automaton_clauses` failed closed on
lossy sub-role cut-offs, `lossy_cut`; C10; replaced by letter representatives
in the `goal/frontend-automata` merge), unit tests
`equivalent_roles_keep_every_member_chain` and
`chain_consumer_markers_fail_closed_on_equivalent_role_cut_offs`; all 485
`frontend::` library tests pass.

## 8. Files

- `lean/ContextCalculus/ELWorklist.lean` — worklist, termination, exactness, readout.
- `lean/ContextCalculus/ELAlgorithmEndToEnd.lean` — OWL EL and clause-level end-to-end theorems, edge elision.
- `lean/ContextCalculus/ELAcyclicNF1.lean` — the NF1-only fast path.
- `lean/ContextCalculus/ELFlatDirect.lean` — the flat direct route.
- `lean/ContextCalculus/ELKMClausify.lean` — KM's EL clausification and the end-to-end theorem through it.
- `lean/ContextCalculus/ELKMClausifyTotal.lean` — the recognizer accepts every clausification output; the pipeline answers on all of OWL EL.
- `lean/ContextCalculus/ELRoleMarkers.lean` — role-chain elimination by markers (framework, transitivity and chain instances), vacuous-role pruning.
- `lean/ContextCalculus/ELRoleAutomaton.lean` — automata as concept markers: completeness, definability, encoding theorem.
- `lean/ContextCalculus/ELRoleAutomatonBuild.lean` — Lean model of Rust's `build` and its soundness.
- `lean/ContextCalculus/ELRoleAutomatonComplete.lean` — completeness of `build` without cut-offs, over representatives.
- `lean/ContextCalculus/ELFrontendPasses.lean` — top-role inclusion elision.
- `lean/ContextCalculus/ELSparseHorn.lean` — the sparse-Horn reader's Horn core.
- `lean/ContextCalculus/ELSparseHornNominal.lean` — nominal definitions are inert without existentials.
- `lean/ContextCalculus/ELSparseHornUnion.lean` — the sparse-Horn reader's union fragment.
- `lean/ContextCalculus/ELSparseHornABox.lean` — the reader's ABox typing check (C5 fix).
- `lean/ContextCalculus/ELNonVacuity.lean` — satisfiable instances of every conditional theorem's hypotheses.
- `lean/ContextCalculus/ELEmptyTaxonomy.lean` — the empty-taxonomy screens.
- `lean/ContextCalculus/OWL/Fragment.lean`, `OWLFrontend/ELTranslate*.lean` — `ReflexiveObjectProperty` added to the EL fragment.
- Existing: `ELCompletion*.lean`, `ELNormalization.lean`, `ELRawNormalization.lean`,
  `ELCommonSourceRecognizer.lean`, `ELCheckerTermEmbedding.lean`,
  `ELTaxonomyEdgeElision.lean`, `ELFlatNF1.lean`, `ELReferenceSaturation.lean`
  (the earlier check-and-fallback reference procedure).
