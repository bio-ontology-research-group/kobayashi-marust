# Konclude-port hypertableau: algorithm-level proof

Status (2026-11-28, branch `goal/konclude-ht-algorithm`; latest (eleventh pass): **a fresh data super-role is conservative** (`DCountSup`: `supD_conservative`, `ddataC_disj_exact_fresh` without `SupD` on user input; witness `ddataC_disj_fresh_nonvacuous`), and **16 Rust probes of finite boolean / enumerated cells with disjoint data properties agree with HermiT** on the bridge and default routes (section 7); before that (tenth pass): **disjoint data properties with value counts** — one joint witness list per object and type across the data roles, values standing for its positions (`DCountDisj`: `dI_disj`, `dElimC_iff_disj`, `ddataC_disj_exact`; witness `ddataC_disj_nonvacuous`, two disjoint boolean roles both forced to `"true"`, the search closes); hypothesis per type: `dMax` values (for each data role the largest quantifier cost, summed over the roles; `dMax ≤ qBound`) or a count limit, with a data super-role carrying the count axioms; the Rust's fixed bound (sum of all quantifier costs + 2) is at least `dMax`; **nominal exactness of the port search** — a final clash-free state of `KPStepN` with valid blockers is a finished graph with Konclude's optimized blocking and nominals (`KPortNE.kportN_nofinal`), which has a model (`NOModel.nomodel_of_final`: unravelling with copies of a-path blockers, folding of c-path-blocked nodes, nominal nodes single elements with their lateral edges), so consistency, subsumption and classification of the port search with nominals are exact against OWL (`owl_kportN_exact`, `owl_kportN_subsumption`, `owl_kportN_classify`; witnesses `KPortNEV`, blocking `nkBV`); new obligation: a node is never blocked by its own parent through the c-path alone (the fold would be a loop, which `¬∃R.Self` forbids); **the weaker scheduler loses termination** (`KPortW.kportNW_not_acc`: ancestors may keep pending `≤` merges while a deeper node generates — machine-checked infinite run); before that (ninth pass): **the port's actual scheduler guard** — a node generates when its proper ancestors are quiet (no pending `∀`, transitive `∀`, choose, `≤` or generating rule there), nothing required of the node itself, its siblings or deeper nodes, `≤` merges free to run after `∃`/`≥` within a node — suffices for termination and exactness for SHIQ (`KPrio`: `KPStep.gen` now has this guard, `ktest_of_pw` uses only the blocker; `kprio_subsumption_owl`, `pa_subsumption_owl` hold for it; witness `kprio_pending_gen`: a generating step while a rule is pending); **nominals in the port search**: Konclude's test on the nominal state (`KPortN`: `KTestN`, blockers of length at least 2), the same guard, every step of the port search is a step of the restricted search (`kportN_rstep`), so it terminates from every ABox and closes only on inconsistent inputs (`kportN_acc_init`, `kportN_inconsistent`, `kportN_decide`; witness `kportN_gen_nonvacuous`); for this the non-generating rules of `NStep`/`RStep` now apply at every alive node (`NS.Act`, no indirect-blocking condition), a larger relation for which all earlier theorems still build; open: the model at final states of the nominal port search (subset blocking with nominals), disjoint data with counts; before that (eighth pass): **blocking by Konclude's optimized test alone** does not terminate without priorities (`KLoop`: `kNext_not_acc`, the `b1` example machine-checked) and, **under the port's priorities** (generating rules last, ancestors before descendants), terminates and is exact for every SHIQ TBox against OWL with no hypothesis on final states (`KPrio`: `pnot_blk`, `pnext_wellFounded`, `kprio_subsumption_owl`; witnesses `KPrioNV`); the port's blocking flags checked condition by condition (section 6, eighth pass); with **anywhere blockers** exact as well whenever the blockers are valid (`KAny`: `pa_subsumption_owl`, genuine anywhere witness `pa_nonvacuous_any`); open: nominals for the priority search, disjoint data with counts; before that (seventh pass): **role disjointness, asymmetry and irreflexivity** — disjoint object roles are a clash of the restricted search, termination carries over and consistency, subsumption and classification are exact against OWL with `DisjointObjectProperties` (`RDisj`: `owl_rdisj_exact`, `owl_rdisj_subsumption`; with regular chains `RDisjChain`: `owl_rchain_disj_exact`), asymmetry is the pair `(R, R⁻)` and irreflexivity the GCI `⊤ ⊑ ¬∃R.Self` (`owl_asym_iff`, `owl_irr_iff`), disjoint data properties with datatypes (`DTypeDisj`: `ddata_disj_exact`); **value counts need only forced witnesses** (`DCountPol`: `ddataC_exactP` with `qForce`, which counts a `≤n` only at negative polarity, so the port's 2-value cells cannot change an answer through the qMax mismatch); **the port's blocking** as a restriction of the restricted search (`RPort`: `owl_bport_exact_of_model`) with the obligations it leaves; **two counterexamples** with disjoint data properties (section 7: `d17` wrong on the bridge and the default route, `d16` wrong on the default route); before that: **datatypes with value counts per type and the OWL link** — finite ranges (`xsd:boolean`, enumerated integer intervals) and literals (`__dt__val__`, `DataHasValue`, data assertions) are count axioms `(c, k)` (at most `k` values satisfy `c`), translated to `⊤ ⊑ ≤k p.c` per data role (`DCount`: `dElimC`, `dElimC_sound`, `CCtx.model`, `ddataC_exact`, `ddataC_subsumption`; only `qMax` values, the largest witness count of one quantifier, are needed for uncapped types), and the two-sorted semantics is linked to `OWL.Interp`'s `dprop`/`drExt` over a fixed datatype map (`DCountOWL`: `hasD_iff_owl`, `dentails_iff_owl`, `ddataC_owl_exact`, `ddataC_owl_subsumption`, `owl_dataHasValue`, `owl_dataAssertion`); witnesses with `xsd:boolean` (`dcount_nonvacuous`, `dcount_sub_nonvacuous`); known subsumers with the port's definition-containment rule (`NReuseK`: `Known`, `rkanswerK_exact`); port checks of the role automata, the told pass and the model cache (section 7); before that: **the bridge's atomic datatype fragment** — data properties and atomic data ranges under a two-sorted semantics (`DType`: `IsDModel`), translated to the object language (`dElim`: data nodes marked `Dat`, guarded GCIs, the datatype theory `axD`), exact in both directions (`dElim_sound`, `DCtx.model`) when every type allowed by `axD` has at least `qBound` values, so the restricted search decides consistency and subsumption of the datatype fragment (`ddata_exact`, `ddata_subsumption`; witness `ddata_nonvacuous`); before that: **SROIQ + Self with regular role chains** — the automaton states of Konclude's role automata are fresh atoms of a translated TBox (`RChain`: `chElim`, exact in both directions, `chElim_sound`, `chElim_complete`), so the restricted search on the translated input terminates and decides consistency, subsumption and classification against OWL *with the chains* (`owl_rchain_exact`, `owl_rchain_classify`; witness with the recursive chain `R ∘ S ⊑ R`, `rchain_nonvacuous`); model reuse across subjects and told subsumers are sound and the KP-set answer using both is exact and total (`NReuse`: `refuted_sound`, `told_sound`, `rkanswer_exact`, `rkanswer_exists`; with chains `RChainKP`: `rchain_kanswer_exact`); before that: termination of the strategy-restricted search is proved (`NLevel`: the level invariant `LInv` on every clash-free reachable state, the bound `nomBound` on created nominal positions, `rnextC_acc_init`), so SHOIQ + Self consistency, subsumption with respect to TBox and ABox, classification and the KP-set answer are exact against OWL under the restricted strategy with number restrictions and without any termination hypothesis (`NRExact`: `owl_rport_exact_full`, `owl_r_subsumption_exact`, `owl_r_classify`; `NRKPSet`: `ranswer_exact`, `ranswer_exists`); the NI witness is reachable through the restricted relation (`ni_nonvacuous_r`); before that: the strategy-restricted new-nominal step (`NStrat`, `RStep`: soundness, invariant, measure, finished states complete, exact OWL consistency given termination, termination given a nominal bound; witness `ni_nonvacuous`); before that: the port's lazy new-nominal step is a rule of a new search relation (`NLazy`: soundness, invariant, model construction, dichotomy, any strategy, termination within a nominal budget, exact OWL consistency given termination and unconditionally without number restrictions; witness `lazyNN_nonvacuous`), and a random search over NN-triggering inputs (5500 run) found two wrong answers of `km classify` on the default route (missing subsumptions; one caused by the lazy NN step) and inputs on which the port runs into its time budget while HermiT answers at once (section 7); before that: termination of the clash-free SHOIQ + Self search given a bound on created nominals, unconditional without number restrictions, so exact OWL consistency, subsumption with respect to TBox and ABox, and classification are proved outright for SHOI + nominals + `Self` + ABox (`NTerm`, `NSubOWL`); earlier: the SHOIQ + Self search with ABox (`NSearch`, `NDecide`, `NInvStep`: soundness, and a model from every complete clash-free reachable state), a fix to `NFinal` (the old statement was unsatisfiable), SHOIQ + Self model construction (`NModel`, `NOWL`), the NN rule (`XStep.nn`), role-chain tableaux (`QChain`), lazy `CCEQ` unfolding and the marker read-off (`QLazy`)): soundness,
completeness, termination and exact subsumption tests are proved for
**SHIQ TBoxes** (with merging/pruning and pairwise blocking); soundness of
every positive answer for the full object language with ABoxes; and the
SHI results below for the SHI TBox core of the bridge's input language (named and inverse roles,
role hierarchy, transitive roles, all Boolean constructors, `∃`, `∀`), for
the tableau search under several blocking statuses (including Konclude's
optimized subset blocking with fair priorities) and for the saturation
pre-pass. The bridge admits more (number restrictions, nominals, `Self`,
role chains, datatypes, ABoxes); those parts are not yet modelled (section 6). This file
records what the Lean development under `lean/ContextCalculus/KoncludeHT/`
proves about the hypertableau algorithm of KM's Konclude port
(`engine/src/konclude_ht/`), under which assumptions, what remains open, and
how the Lean model is meant to correspond to the Rust code.

The proofs are at the *algorithm* level: they are about a Lean model of the
calculus the port implements. That the Rust code refines the model is a
separate, later task; section 5 lists the refinement obligations.

## 1. What the bridge admits and what it outputs

Entry points: `konclude_ht::bridge::bridged_classify`,
`bridged_classify_opts`, `bridged_classify_queries` (called from
`engine/src/tableau.rs` and `engine/src/orchestrate/race.rs`). The bridge is
*complete-answer-or-defer*: it returns `Some(BridgedClassification)` or
`None` (defer; the caller then runs CB).

**Input language.** The terminology builder (`build_source_concept`,
`encode_source_subclass`, the clause translation in
`bridge_tinput_with_trigger_absorption`) accepts source class expressions
built from named classes, `⊤`, `⊥`, nominals `{a}`, `¬`, `⊓`, `⊔`, `∃R.C`,
`∀R.C`, `≥n R.C`, `≤n R.C` and `∃R.Self`, with `R` a named role or an inverse
of one, plus the RBox (hierarchy, inverses, transitivity and complex role
inclusions through Konclude's role automata, functionality, disjointness,
asymmetry), typed ABox facts on the native source path, and a gated datatype
fragment. That is SROIQ(D) minus what the gates below exclude.

**Declines** (`note_bridge_defer` sites in `bridge.rs`):

| gate | declined input |
|---|---|
| `bridge_input_guard` | an inverse role together with a named negative-existential mirror `N ≡ ∀R.¬F` (ORE 4669 counterexample family) |
| `has_fixed_datatype_object_position` | a fixed datatype in an object position |
| `datatype_bridge_route_exact` | data features outside the exact datatype fragment |
| `has_builtin_top_role` | the universal role (unless the independent-component ABox path elides it) |
| `has_any_nominal_input && !native_nominal_metadata_covered` | nominals/ABox not covered by the native source path |
| `bridged.unsupported > 0` | any clause or axiom shape the encoder cannot express |
| run time | a subject (or `owl:Thing`) without a verdict after all retry rounds (budgets) |

**Output** (`BridgedClassification`): `consistent` (false only when the
consistency task clashes), the list of unsatisfiable named classes, and the
subsumption pairs between named classes (the taxonomy). No realization is
published by the bridge.

## 2. The Lean model (files)

| file | content |
|---|---|
| `KoncludeHT/Syntax.lean` | roles (name + inverse flag), concepts (`top`, `bottom`, `atom`, `not`, `and`, `or`, `some`, `all`), descriptors `SC` = concept + negation flag (Konclude's `CConceptDescriptor`), source TBox, absorbed `Terminology` (local rules, domain rules, role hierarchy), semantics, `Faithful` (the absorption contract), `SubRole` |
| `KoncludeHT/Graph.lean` | completion graphs (path-named nodes, labels, edge role sets), blocking statuses (`Blocking`: ancestor equality/subset `Blocking.anc`, liberal `Blocking.none`, or any other), the rule relation `Step bk` (NOT, AND, OR, SOME, ALL, ALL+ for transitive roles, terminology rule, domain rule), `Closes`, `Opens`, `Complete`, invariants `InvBase` (any run) and `Inv` (with the depth bound) |
| `KoncludeHT/Soundness.lean` | local soundness of every rule, soundness of refutation |
| `KoncludeHT/Model.lean` | folded canonical model of a complete clash-free graph for *any* blocking status satisfying `FoldSpec` (transitive roles interpreted by transitive closures of folded edges), truth lemma; `foldSpec_anc` shows ancestor blocking satisfies `FoldSpec` |
| `KoncludeHT/Saturation.lean` | the saturation pre-pass: shared nodes with seeds, deterministic saturation steps, existential links with forced successor seeds (successor extensions), clash propagation; soundness of `CLASHED` and exactness of the label of a node in a sufficient region |
| `KoncludeHT/Fair.lean` | termination and exact decision for optimized subset blocking (Konclude's blocking test, ancestor blockers) under the port's rule priorities (generating rules last) |
| `KoncludeHT/XSyntax.lean` | the full object language the bridge admits: nominals, `≥`/`≤`, `∃R.Self`, `∀` along role words (automaton states), role chains, ABoxes; semantics with individuals |
| `KoncludeHT/XSoundness.lean` | general completion graphs with inequalities; every port rule incl. `≥` (n fresh pairwise-unequal successors), choose, `≤` merge (alternatives cover every non-unequal pair), nominal merge, Self, role-automaton propagation, pruning; soundness of refutation |
| `KoncludeHT/XOWLLink.lean` | translation of the full object language, TBox (with chains) and ABox to `OWL.Ontology`; soundness of every positive answer against OWL entailment |
| `KoncludeHT/QModel.lean` | SHIQ completeness core: finished pairwise-blocked graphs (`QFinal`: saturation of every rule incl. `≥`, choose and the `≤` bound) and their unravelling model; truth lemma with cardinality counting |
| `KoncludeHT/QClassify.lean` | SHIQ satisfiability and non-subsumption read-off, also against OWL semantics |
| `KoncludeHT/QSearch.lean` | the SHIQ search: alive/created positions, generating rule (`∃`, `≥`) at fresh positions, choose, `≤`-merge into a sibling or the parent with pruning of the merged subtree, pairwise ancestor blocking; soundness |
| `KoncludeHT/QTerm.lean` | termination of the SHIQ search (monotone facts in a finite universe; depth bound by pairwise blocking) |
| `KoncludeHT/QReq.lean` | the requirement invariant: a fired generating rule stays satisfied through merges |
| `KoncludeHT/QDecide.lean` | dichotomy, extraction of a `QFinal` graph from a complete state, exact SHIQ satisfiability and subsumption |
| `KoncludeHT/QOWL.lean` | the exact SHIQ subsumption test against OWL semantics |
| `KoncludeHT/QKPSet.lean` | KP-set classification over the SHIQ search: exactness against OWL and totality |
| `KoncludeHT/QAbsorb.lean` | SHIQ absorption `xabsorb` (the `absorb` shapes for the full object language) with soundness and completeness; the deterministic known-subsumer shortcut for the SHIQ search; KP-set answer with known subsumers (`QAnswerT`) for any sound and complete encoding, instantiated for `xabsorb` and `xtop` against OWL |
| `KoncludeHT/QKTest.lean` | Konclude's optimized blocking test `KTest` (B1, B2, c-path B3c+B5, a-path B3a+B4) as a predicate on graphs; generating descriptors `genPart` |
| `KoncludeHT/QTab.lean` | SHIQ tableaux (Horrocks–Sattler–Tobies style local conditions over an arbitrary domain and edge relation) and their canonical model: truth lemma `QTab.truth`, `qtab_model` |
| `KoncludeHT/QOpt.lean` | Konclude's optimized SHIQ blocking B1–B5 (`OFinal`: c-path B3c+B5 or a-path B3a+B4 per blocked node, anywhere blockers) and the mixed unravelling/folding tableau `otab`; `opt_model` |
| `KoncludeHT/NModel.lean` | SHOIQ + Self completeness core: finished nominal forests (`NFinal`: nominal nodes at depth 1, blockable trees below, lateral edges with a nominal end, pairwise blocking, NN condition) and their model with ABox (`nmodel_of_final`) |
| `KoncludeHT/NSearch.lean` | the SHOIQ + Self search: nominal forest states (nominal nodes at depth 1, tree edges, symmetric lateral edges, node of each individual), edges filed by `addE` (parent–child as tree edge, else lateral), rules incl. the nominal rule, the NN rule and forest-keeping `≤` merges (`CanMerge`), merges into the parent turning the edge into `Self` loops; soundness with ABox (`n_inconsistent_of_closes`) |
| `KoncludeHT/NDecide.lean` | extraction: a complete clash-free state is an `NFinal` forest (`nfinal_of_complete`) and has a model of TBox and ABox (`nmodel_of_complete`) |
| `KoncludeHT/NInvStep.lean` | the state invariant `NInv` holds initially and after every rule (`NInv.init`, `NStep.ninv`) under closure conditions `NClosed`; `n_consistent_of_complete` |
| `KoncludeHT/NSOWL.lean` | the SHOIQ + Self search against OWL: `owl_n_inconsistent`, `owl_n_consistent`, `owl_n_nonsubsumption` (side conditions bundled as `NSide`) |
| `KoncludeHT/NClosure.lean` | a closure for the SHOIQ + Self search: `nclOf cl R` adds `≤m R.C` (NN) and `∃R.Self`/`∃R⁻.Self` concepts to an `XClosed` closure; `nclOf_closed`, `nside_nclOf` |
| `KoncludeHT/NFrag.lean` | the syntactic SHOIQ + Self fragment `XTBox.ShoiqFrag O inds` and the closure `nclFrag`; `nside_frag` discharges every closure condition; `owl_frag_consistent`, `owl_frag_nonsubsumption` |
| `KoncludeHT/NLoop.lean` | an infinite run of the strategy-free SHOIQ search through clash states (`nnext_not_acc`) |
| `KoncludeHT/NReq.lean` | the requirement invariant of the SHOIQ search: satisfied generating and NN requirements survive every step into a clash-free state (`NStep.req_keep`, `NStep.nreq_keep`); fired rules establish them (`gen_req`, `nn_nreq`) |
| `KoncludeHT/NExact.lean` | the clash-free relation `NNextC`; dichotomy wherever it terminates (`n_decide`); exact OWL consistency over the fragment given termination (`owl_frag_exact`) |
| `KoncludeHT/NSubsume.lean` | concept satisfiability and subsumption through a fresh individual `j` (`aTest j C`): `n_unsat_exact`, `n_subsumption_exact`, given termination |
| `KoncludeHT/NTerm.lean` | termination of the clash-free SHOIQ + Self search: measure (created nominal positions, weighted node sum `nμ`), depth bound `n_depth`; `nnextB_acc` (runs within a nominal budget), `nnextC_acc_of_bound`, `nnextC_acc_noAtMost`; the fragment without number restrictions (`XC.NoCount`, `nclFrag_noAtMost`) with `owl_frag_exact_noCount`, `n_subsumption_exact_noCount` |
| `KoncludeHT/NLazy.lean` | the port's lazy new-nominal step (`NS.convert`: a fresh nominal `r`-neighbour of `x` with `C`, then the candidate merged into it) and the port's rule relation `PStep` (`NStep` without the HS NN rule, plus `lazyNN`); `PStep.sound`, `p_inconsistent_of_closes`, `PStep.ninv`, `pcomplete_ncomplete`, `p_decide`, strategies (`PStrategy`, `strat_acc`, `strat_decide`), `PStep.measure`, `pnextB_acc`, `pnextC_acc_of_bound`, `pnextC_acc_noAtMost`, `owl_port_exact`, `owl_port_exact_noCount` |
| `KoncludeHT/NLazyNV.lean` | `lazyNN_nonvacuous`: a reachable state (five steps from the initial state of `(≤1 s⁻.C)(o)`, `(∃r.C)(p)`, `C ⊑ ∃s.N`, `N ⊑ {o}`) meeting the invariant where the lazy step fires into a clash-free state with one more nominal |
| `KoncludeHT/NStrat.lean` | the strategy-restricted relation `RStep` (NI-style new-nominal step `ni` with canonical positions `niPos` and levels `nlvl`; `≤` merges without lateral candidates at nominals; nominal merges to no higher level): `RStep.sound`, `r_inconsistent_of_closes`, `RStep.ninv`, `merge_mu`, `RStep.measure`, `rnextC_acc_of_bound`, `rcomplete_ncomplete`, `r_decide`, `owl_rport_exact` |
| `KoncludeHT/NStratNV.lean` | `ni_nonvacuous`: the NI step applies at the reachable state of `NLazyNV`, its conversion branch adds one nominal ; `ni_nonvacuous_r`: the same with the state reached through the restricted relation (`BaseOrNom.rnextC`) |
| `KoncludeHT/NLevel.lean` | the level invariant `LInv` of the restricted search (shape and level of created nominals, depth–level bound on lateral edges, individuals at level 0, per (nominal, `≤`) count and pairwise-unequal witness list); `LInv.merge`, `LInv.ext`, `LInv.convertW`, `RStep.linv`, `RReach.linv`; counting `LInv.lvl_card`, `LInv.nomC_le`, `rreach_nomC`; termination `rnextC_acc_init` |
| `KoncludeHT/NRExact.lean` | unconditional exactness under the restricted strategy: `r_acc_side`, `owl_rport_exact_full`, `r_subsumption_exactA`, `owl_r_subsumption_exact`, `owl_r_classify` |
| `KoncludeHT/NRKPSet.lean` | the KP-set answer over the restricted nominal search (`RAnswer`: subject test `A(j)`, label filter at the node of `j`, verification by `(A ⊓ ¬B)(j)`): `ranswer_exact`, `ranswer_exists`; `xunsat_iff_owl` |
| `KoncludeHT/NRExactNV.lean` | non-vacuity with a number restriction (TBox `A₀ ⊑ ≤1 R.A₁`, ABox `A₀(a₀)`): `rport_exact_nonvacuous`, `r_subsumption_nonvacuous` (all hypotheses of `owl_rport_exact_full`, `owl_r_subsumption_exact`, `ranswer_exists`, `ranswer_exact` hold) |
| `KoncludeHT/RChain.lean` | regular role chains: role automata `Aut` (runs `XInterp.Run`, conditions `RegAut`), the translation `chElim`/`chElimA` (each complex `∀R.C` becomes a trigger atom `Y(k)`, each automaton state an atom `X(k, q)`, axioms `Y ⊑ X(q₀)`, `X(q) ⊑ ∀r.X(q')`, `X(f) ⊑ C`, `¬Y ⊑ ∃R.¬C`; chains dropped), `chElim_sound`, `chElim_complete` (least closed role relation `RCl`), fragment transfer (`ChFrag`, `chFrag_shoiq`), `owl_rchain_exact`, `rchain_subsumption`, `owl_rchain_classify` |
| `KoncludeHT/RChainNV.lean` | non-vacuity with the recursive chain `R ∘ S ⊑ R` (TBox `A₀ ⊑ ∀R.A₁`, ABox `A₀(a)`, `R(a,b)`, `S(b,c)`, `¬A₁(c)`): every hypothesis holds, the search terminates and closes (`rchain_nonvacuous`) |
| `KoncludeHT/NReuse.lean` | model reuse and told subsumers over the restricted search: `state_model` (one model for all nodes of an open subject test), `Refuted`, `refuted_sound`, `owl_refuted`, `Told`, `told_sound`, the answer `RKAnswer` with `rkanswer_exact`, `rkanswer_exists`, `rkanswer_reuse_exact` |
| `KoncludeHT/NReuseNV.lean` | `rkanswer_nonvacuous` (input of `NRExactNV`) |
| `KoncludeHT/RChainKP.lean` | the answer with told subsumers and model reuse on the translated input, exact against the input with chains: `chElim_unsat`, `rchain_kanswer_exact`, `rchain_kanswer_exists`, `rchain_kanswer_nonvacuous` |
| `KoncludeHT/DType.lean` | the atomic datatype fragment: signature `DSig`, data and object concepts (`DataC`, `ObjC`), two-sorted models `IsDModel` on `Ob ⊕ V`, translation `dElim`/`dElimA`, `dElim_sound`; completeness construction `DCtx` (witnesses `wit`, kept data successors `K`, injective value choice `fv`, `fv_inj`, the interpretation `dI`, `DCtx.truth`, `DCtx.model`); `dElim_iff`, `ddata_exact`, `ddata_subsumption` |
| `KoncludeHT/DTypeNV.lean` | `ddata_nonvacuous`: `A₀ ⊑ ≥2 p.D` with `D` the even numbers, `A₀(a)` |
| `KoncludeHT/DCount.lean` | datatypes with value counts: count axioms `cax` (`cAx`: `⊤ ⊑ ≤k p.c`), translation `dElimC`, `dElimC_sound`; completeness `CCtx` (per object, data role and type the first `mc` values of a fixed value list of the type: `vl`, `mc`, `toD`, `fromD`, `truth`, `model`); `qMax`; `DMapOK`; `dElimC_iff`, `ddataC_exact`, `ddataC_subsumption` |
| `KoncludeHT/DCountOWL.lean` | OWL link of the datatype fragment over a fixed datatype map `Dm`: `XC.toDR`, `XC.toOWLD`, `XTBox.toOWLD` (data quantifiers as `DataSomeValuesFrom`/`DataAllValuesFrom`/`DataMin`/`DataMax`, data role inclusions as `SubDataPropertyOf`), `dofOWL`, `dtoOWL`, `dofOWL_model`, `dtoOWL_model`, `hasD_iff_owl`, `dentails_iff_owl`, `ddataC_owl_exact`, `ddataC_owl_subsumption`; literals `owl_dataHasValue`, `owl_dataAssertion`, `lit_ext`, `lit_count` |
| `KoncludeHT/DCountNV.lean` | witnesses with `xsd:boolean` (atoms `B`, `{"true"}`, `{"false"}`, cover `B ⊑ T ⊔ F`, counts `(T,1)`, `(F,1)`): `dcount_nonvacuous` (`A₀ ⊑ ≥3 p.B`, `A₀(a)`: inconsistent over the map, search closes), `dcount_sub_nonvacuous` (`A₀ ⊑ ≥2 p.B`, `A₁ ≡ ∃p.{"true"}`: `A₀ ⊑ A₁`, search closes) |
| `KoncludeHT/NReuseK.lean` | known subsumers with the port's DEFINITION rule (`Known`: closure over top-level conjuncts `XC.conjs`), `known_sound`, `told_known`, `RKAnswerK`, `rkanswerK_exact`, `rkanswerK_exists`, `rkanswerK_reuse_exact`, `rkanswerK_nonvacuous`, `known_not_told` |
| `KoncludeHT/RDisj.lean` | role disjointness: `XInterp.modelsDisj`, the clash `NS.DClash` (two nodes that are `R`- and `S`-neighbours, over `Nbr`), the search `RNextD`/`RClosesD`, `rd_inconsistent_of_closes`, `rnextD_acc`, `rd_decide`; model side `dkey`, `ne_dkey`, `ntab_disj`, `nmodel_of_final_disj`, `nmodel_of_complete_disj`; OWL `XTBox.toOWLRD`, `rd_inconsistent_iff_owl`, `rd_sub_iff_owl`; `owl_rdisj_exact`, `owl_rdisj_subsumption`; `owl_asym_iff`, `owl_irr_iff` |
| `KoncludeHT/RDisjChain.lean` | disjointness with regular role chains: `chElim_inc_disj`, `chElim_sub_disj`, `owl_rchain_disj_exact`, `owl_rchain_disj_subsumption` |
| `KoncludeHT/RDisjNV.lean` | witnesses: `rdisj_nonvacuous` (number restriction + disjoint pair), `rasym_closes` (`R(a,b)`, `R(b,a)`, asymmetric `R`: the search closes by the disjointness clash), `rchain_disj_nonvacuous` (recursive chain + disjoint pair), `bport_nonvacuous` |
| `KoncludeHT/DTypeDisj.lean` | disjoint data (and object) properties with datatypes: `DisjSorted`, `DCtx.dI_disj`, `dElim_iff_disj`, `ddata_disj_exact`, witness `ddata_disj_nonvacuous` |
| `KoncludeHT/DCountPol.lean` | forced witness counts: `XC.fq`, `fqL`, `qForce`, `CCtx.truthP` (truth lemma at a polarity), `CCtx.modelP`, `dElimC_iffP`, `ddataC_exactP`, `ddataC_subsumptionP` |
| `KoncludeHT/DCountPolNV.lean` | `dcountP_nonvacuous`: a type with exactly two values, no count axiom, `A₀ ⊑ ≤2 p.D`; `qMax = 3` fails (`not_dmapP_qMax`), `qForce = 1` holds |
| `KoncludeHT/DCountSup.lean` | a fresh data super-role is conservative: `supS`, `supO`, `FreshD`, `XC.NoR`, `sat_withRole`, `isD_up`, `isD_down`, `supD_conservative`; the hypotheses of `ddataC_disj_exact` for the extended input (`dFrag_sup`, `simple_sup`, `simple_sup_u`, `sok_sup`, `dMax_sup`); `ddataC_disj_exact_fresh` (no `SupD` on user input) |
| `KoncludeHT/DCountSupNV.lean` | `ddataC_disj_fresh_nonvacuous`: two disjoint boolean roles both forced to `"true"`, no super-role in the input, `u = 7` added by the translation, the search closes |
| `KoncludeHT/RPort.lean` | the port's search as a restriction: `PortSound` (every step an `RStep`), `BNextC`, `BCloses`, `bport_acc`, `bcloses_rcloses`, `bport_inconsistent`, `bport_decide`, `owl_bport_exact_of_model`, `owl_bport_exact_of_complete` |
| `KoncludeHT/NSubOWL.lean` | subsumption with respect to TBox *and ABox* through a fresh individual (`aAdd A j (A ⊓ ¬B)`, `XABox.FreshInd`): `n_subsumption_exactA`, against OWL `owl_n_subsumption_exact`; unconditional without number restrictions `owl_n_subsumption_exact_noCount`, classification `owl_n_classify_noCount` |
| `KoncludeHT/NonVacuity.lean` | non-vacuity witnesses: concrete graphs/tableaux meeting `NFinal`, `QFinal`, `OFinal`, `QTab`, `CTab`; a real search state meeting every hypothesis of `n_consistent_of_complete` (`n_consistent_nonvacuous`); `cceq_nonvacuous` (lazy unfolding of a `CCEQ` host refutes a candidate); `frag_nonvacuous` (fragment theorem); `req_keep_nonvacuous` (requirement invariant on a real run); `frag_exact_nonvacuous` (`owl_frag_exact` on a terminating input); `nreq_moves_nonvacuous`; `unsat_exact_nonvacuous`; `noCount_nonvacuous` (TBox `A₀ ⊑ ∃R.(A₁ ⊓ {a₀})`, ABox `A₀(a₀)`: termination and exact consistency); `subOWL_nonvacuous` (same TBox and ABox, test individual `1`: termination and exact OWL subsumption) |
| `KoncludeHT/NOWL.lean` | SHOIQ + Self with ABox against OWL: `xtoOWL_modelA`, `owl_shoiq_consistent`, `owl_shoiq_nonsubsumption` |
| `KoncludeHT/QChain.lean` | role chains: tableaux with automaton states `∀w.C` (`CTab`) and their model with roles interpreted by the least relation closed under hierarchy, transitivity and chains (`ctab_model`) |
| `KoncludeHT/QLazy.lean` | lazy unfolding of `CCEQ` definitions (`A → D`, `¬A → ¬D`) is complete on any tableau (`lazy_model`); the partial-equivalence marker read-off is correct (`cceq_refutes`) |
| `KoncludeHT/XClosure.lean` | closure construction for the full object language (`xcl_closed`) and the unconditional SHIQ headline theorems |
| `KoncludeHT/Certified.lean` | classification exactness for an arbitrary blocking status, with every verdict backed by a closed search or a `FoldSpec` open witness (the refinement-ready statement) |
| `KoncludeHT/Termination.lean` | invariant preservation, depth bound by blocking, well-founded measure |
| `KoncludeHT/Decision.lean` | dichotomy, exact satisfiability decision, strategy independence |
| `KoncludeHT/Classification.lean` | known subsumers, absent-class refutation, subsumption/unsat/consistency tests, authoritative read-off, KP-set per-subject exactness and totality |
| `KoncludeHT/Absorption.lean` | concrete absorption `absorb` (lazy unfolding, binary absorption, domain absorption, role absorption, TOP fallback, negative unfolding) with `absorb_faithful` |
| `KoncludeHT/OWLLink.lean` | translation of source TBoxes to `OWL.Ontology` (injective names) and preservation/reflection of subsumption, unsatisfiability and consistency under the OWL 2 direct semantics of `OWL/Semantics.lean` |
| `KoncludeHT/Main.lean` | closure construction (subconcepts, both signs, plus the `∀R.C` concepts the ALL+ rule adds) and the headline theorems with every side condition discharged |

Design points that keep a later refinement proof feasible:

* rules dispatch on (operator, negation flag), as `tableauRuleChoice` does;
  Konclude never builds NNF and neither does the model;
* the rule relation is strategy-free: every theorem holds for every order of
  rule applications and every order of OR alternatives, so the port's
  priority queues, `takeNextProcessIndividual` order and backtracking order
  are instances, not assumptions;
* the SOME rule checks for an existing neighbour with the filler before it
  creates a successor, as `apply_some_rule` does
  (`ht_role_successor_with_concepts`);
* absorbed TBox axioms are *local rules* `triggers ⇒ consequent`; this one
  shape covers `CCSUB` unfoldings, `CCIMPL`/`CCIMPLTRIG` triggers, negative
  unfoldings and the TOP unfolding.

## 3. Proved theorems (all checked with `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`)

Language of the current proofs: **SHI** (named and inverse roles, told
role hierarchy, transitive roles, `¬ ⊓ ⊔ ∃ ∀ ⊤ ⊥`), TBox only.
Transitivity is handled by the `∀+` rule `Step.allTrans`: over a transitive
subrole `R ⊑* S`, a node with `∀S.C` passes `∀R.C` to its `R`-neighbours. For
transitive roles this is exactly what Konclude's role automata
(`CCAQALL`/`apply_automat_*`) propagate; complex role inclusions (chains)
are not yet modelled.

Calculus level (any faithful terminology, any closed closure list):

* `Step.sound` — every rule application maps every realization of the graph
  in a model of the terminology to a realization of one alternative.
* `Closes.no_realization`, `unsat_of_closes` — a closed search tree proves
  the root label unsatisfiable (soundness of every published unsat /
  subsumption / inconsistency).
* `model_of_complete_gen` — for *any* blocking status satisfying
  `FoldSpec` (blocked nodes have an unblocked blocker whose label contains
  theirs and whose backward-propagating universals are already satisfied at
  the predecessor — the condition of Konclude's optimized subset blocking), a
  complete clash-free graph has a model of the source TBox. Positive named
  classes hold at the root exactly when they are in the root label.
* `foldSpec_anc`, `model_of_complete` — ancestor equality blocking always
  satisfies `FoldSpec` on complete graphs; ancestor subset blocking does when
  no universal propagates backwards.
* `Complete.of_le` — blocking more preserves completeness (a graph the port
  finished under its blocking is complete under any status that blocks at
  least as much).
* `Step.invBase` — every rule application under every blocking status keeps
  the base invariant.
* `next_wellFounded` — termination: every run is finite (any strategy, any
  OR choices) for every blocking status that blocks at least what ancestor
  equality blocking blocks (`Blocking.AtLeastEqual`). Depth bound `2^|cl|`
  by `depth_bound`.
* `unsat_of_closes` holds for every blocking status, including
  `Blocking.none`: refutations never depend on blocking.
* `decide` — from any reachable graph the search closes or reaches a
  complete clash-free graph.
* `closes_iff_unsat`, `opens_iff_sat`, `not_closes_and_opens` — the exact,
  strategy-independent satisfiability decision.
* `noBackProp_of_inverseFree` — subset blocking is admissible on
  inverse-free inputs (`ModeOK`).

Full object language, positive answers (`XSoundness.lean`, `XOWLLink.lean`):

* `XStep.sound` — every rule of the full object language (SHI rules plus
  `≥`, choose, `≤`-merge, nominal merge, the NN rule, Self, role-chain
  automaton propagation, pruning) keeps some realization; no blocking
  precondition. The NN rule (`XStep.nn`): at `x` with `≤n R.C` and an
  `R`-neighbour with `C`, alternatives `1 ≤ m ≤ n`, each creating `m`
  pairwise unequal `R`-successors with `C` and adding `≤m R.C`; sound by
  taking `m` = the largest number of distinct `R`-neighbours with `C` in
  the model (`Nat.findGreatest`).
* `XCloses.no_realization`, `xunsat_of_closes` — a closed search over the
  initial graph of an ABox plus a test root proves the test unsatisfiable
  w.r.t. TBox and ABox.
* `owl_x_unsat`, `owl_x_subsumption`, `owl_x_inconsistent` — hence every
  published unsatisfiable class, subsumption and inconsistency is entailed
  under the OWL 2 direct semantics, for SROIQ TBoxes and ABoxes without
  datatypes (given a sound absorption; `xtop_sound` gives one).

SHIQ completeness core (`QModel.lean`, `QClassify.lean`):

* `qmodel_of_final` — a finished clash-free SHIQ graph with pairwise
  blocking (`QFinal`) has a model of the source TBox (the unravelling
  into paths), with the root label satisfied and named classes at the root
  exactly those in the root label. Cardinality restrictions must use simple
  roles (`Simple`, OWL's global restriction); the counting uses that the
  neighbours of a path correspond injectively to graph neighbours of its
  last node (`UE.graph`, `graph_to_model`).
* `shiq_sat_of_final`, `shiq_nonsubsumption`, `owl_shiq_nonsubsumption` —
  hence every SHIQ non-subsumption the bridge reads off a finished graph is
  correct, also under OWL semantics (`xtop_complete`: the TOP encoding
  axiomatises the TBox).

SHIQ decision (`QSearch`–`QOWL`):

* **Blocking of the SHIQ search** (`QS.BlockedBy T`): a node is directly
  blocked by a proper ancestor when the pair is pairwise blocked *or*
  passes Konclude's test `KTest` on the current state. All SHIQ results
  below hold for this search. `ofinal_of_complete` turns a complete
  clash-free state into an `OFinal` graph (pairwise pairs by `pw_apath`,
  the others by the test they were blocked with) and `qmodel_of_complete`
  gives its model via `opt_model`; termination still follows from the
  pairwise depth bound (`q_depth`), since the search blocks at least what
  pairwise blocking blocks.
* `q_unsat_of_closes` — a closed SHIQ search (with merging and pruning)
  proves the root label unsatisfiable.
* `qnext_wellFounded` — every SHIQ run is finite, for every strategy.
* `q_decide` — the search closes or reaches a complete, clash-free state.
* `qfinal_of_complete` — such a state is a finished graph (`QFinal`), using
  the requirement invariant (`ReqInv.merge`).
* `q_closes_iff_unsat`, `q_subsumption_exact` — the exact SHIQ decision.
* `shiq_subsumption_owl`, `shiq_terminates` — for every SHIQ TBox
  (`XTBox.ShiqFrag`: no chains, nominals, Self; cardinalities on simple
  roles) the SHIQ search on `A ⊓ ¬B` terminates and closes exactly when OWL
  entails `A ⊑ B`. No other hypotheses.
* `qanswer_exact`, `qanswer_exists` — the SHIQ KP-set per-subject answer
  (subject test; candidates filtered by the root label of a completed
  clash-free state; each remaining candidate verified by `A ⊓ ¬B`) is exact
  against OWL semantics for every SHIQ TBox, and exists for every subject.
* `owl_q_subsumption_exact` — the SHIQ subsumption test closes exactly when
  OWL entails the subsumption (TOP encoding of the TBox, no role chains,
  cardinalities on simple roles, closure conditions `XClosed`).

SHIQ absorption and known subsumers (`QAbsorb.lean`):

* `xabsorb_sound`, `xabsorb_complete` — the absorption (binary/lazy
  unfolding, domain, role absorption, TOP fallback, negative unfolding)
  restated for the full object language is sound for every TBox, and its
  positively triggered rules, domain rules and RBox axiomatise the TBox.
* `shiq_absorb_subsumption_owl`, `shiq_absorb_terminates` — over the
  absorbed terminology the SHIQ search terminates and closes on `A ⊓ ¬B`
  exactly when OWL entails `A ⊑ B`, for every SHIQ TBox.
* `q_known_subsumer_sound` — a named class in the root label after
  deterministic SHIQ steps (single-alternative steps, single-alternative
  merges included) is an entailed subsumer. `QStep.sound` now also keeps the
  root's image fixed (`f' [] = f []`).
* `qanswerT_exact`, `qanswerT_exists` — the KP-set per-subject answer with
  known subsumers ∪ verified possible subsumers is exact and total for any
  sound and complete chain-free encoding with a SHIQ closure;
  `qanswerA_exact`/`qanswerA_exists` (absorbed terminology) and
  `qanswerTop_exact` (TOP encoding) against OWL semantics.

SHOIQ + Self model construction (`QTab.lean`, `NModel.lean`):

* `QTab` now has an element per individual (`ind`) and nominal conditions
  (`{i}` only at `ind i`, `¬{i}` never there); `qtab_abox_model` — a tableau
  whose individual elements carry the asserted types, role assertions and
  `different` assertions is a model of TBox and ABox.
* `nmodel_of_final` — a finished clash-free SHOIQ graph (`NFinal`) has a
  model of TBox and ABox in which every unblocked node's label holds (named
  classes exact). The graph is a forest under the nominal nodes (depth 1:
  individuals and NN-created nominals); lateral edges (ABox roles, edges
  into nominals) have a nominal end and never double a tree edge; blocking
  is pairwise with blockable parents; the NN condition: at a nominal with
  `≤n R.C`, every blockable lateral `R`-neighbour carries `¬C`. The model
  unravels the blockable trees and keeps each nominal one element; the NN
  condition is what keeps the `≤` bound at nominals (`n_atMost`), since
  copies of a blocked subtree share their lateral edges.
* `∃R.Self` in the graph construction: `NNbr` includes the node itself over
  a `Self` loop (`Loop`: `∃R'.Self` in the label with `R' ⊑ R` or
  `R'⁻ ⊑ R`), so the `≤`/`≥` counts, `∀` and domain conditions see loops;
  `¬∃R.Self` requires a simple `R` and no `R`-edge from the node to itself.
  So `nmodel_of_final` covers SROIQ without role chains (SHOIQ + Self).
* `xtoOWL_modelA`, `owl_shoiq_consistent`, `owl_shoiq_nonsubsumption` —
  against OWL: a finished graph over the TOP encoding whose individual nodes
  carry the ABox certifies OWL consistency of TBox plus ABox, and every
  non-subsumption shown at an unblocked node is correct.

SHOIQ + Self search (`NSearch.lean`, `NDecide.lean`, `NInvStep.lean`):

* **Bug fixed in `NFinal`** (found 2026-11-28): `rep_node` lacked the guard
  `x ≠ []`; with a nominal node `[k]` it forced `2 ≤ length [k]`, so no
  graph satisfied `NFinal` and `nmodel_of_final`, `owl_shoiq_consistent`,
  `owl_shoiq_nonsubsumption` were vacuous.  The guard is added (the proofs
  only ever used it for non-root parents); `nfinal_of_complete` now shows
  that real graphs satisfy `NFinal`.
* The state (`NS`): alive/created positions, labels, tree edge roles
  (`erole`), symmetric lateral edges (`lat`), inequalities, the node of each
  individual (`ind`).  ABox individuals sit at `indPos i = [pair 0 i]`, NN
  nominals at depth 1, tree nodes below.  Generating rules and the NN rule
  pick a fresh *generation* `g` for their positions (`genPosG`, `nnPos`),
  so a non-applicable generating rule means its requirement holds.
* Rules: the SHIQ rules over tree, lateral and `Self`-loop neighbours; the
  nominal rule (`{i}` at `x` merges `x` into `ind i`); the NN rule at a
  nominal with `≤n R.C` and a blockable lateral `R`-neighbour with `C`
  (alternatives `m = 1..n`: `m` new pairwise unequal nominals with `C`,
  `≤m R.C`); the `≤` merge restricted to merges that keep the forest
  (`CanMerge`: blockable into nominal, nominal into nominal, a node into its
  parent — the tree edge becomes `∃R.Self` in the parent's label — or a
  child into a sibling or into its grandparent).  Generating requirements
  at a nominal count only children and nominals (`RNbr`), since blockable
  lateral neighbours can become blocked.
* `NStep.sound`, `n_inconsistent_of_closes` — a closed search over the
  initial state of an ABox (any list of individuals) proves TBox + ABox
  have no model.
* `no_lat_C` — in a complete clash-free state no nominal with `≤n R.C` has
  a blockable lateral `R`-neighbour with `C`: the NN rule has fired, so
  `≤m R.C` and `m` unequal nominal neighbours with `C` exist, and the
  neighbour merges into one of them or clashes.  `pair_merge`: every other
  pair of neighbours is mergeable in some direction.
* `nfinal_of_complete`, `nmodel_of_complete` — a complete clash-free state
  satisfying the invariant is an `NFinal` graph (lateral edges kept between
  unblocked nodes) and has a model of TBox and ABox in which every
  unblocked node's label holds.
* `NInv.init`, `NStep.ninv`, `n_consistent_of_complete` — the invariant
  (forest shape, lateral edges with a nominal end and never parallel to a
  tree edge, individuals at alive nominal nodes carrying their nominal and
  ABox facts, labels in the closure, `Self` concepts of edge roles in the
  closure) holds in every reachable state, given `NClosed` (the SHIQ
  closure conditions, the `≤m R.C` of the NN rule, `∃R.Self`/`∃R⁻.Self` for
  every generating or `≤` role).  So: a reachable complete clash-free state
  certifies that TBox + ABox have a model.
* `owl_n_inconsistent`, `owl_n_consistent`, `owl_n_nonsubsumption` — the
  same against the OWL 2 direct semantics of the translation (TOP encoding
  for the consistency direction).
* Non-vacuity (`NonVacuity.lean`): every finished-structure condition the
  model theorems assume has a concrete witness checked by the build
  (`nfinal_nonvacuous`, `qfinal_nonvacuous`, `ofinal_nonvacuous`, `qtabEx`,
  `ctabEx`), and `n_consistent_nonvacuous` runs `n_consistent_of_complete`
  on the initial state of `A₀(a₀)`.  The SHI/SHIQ `FoldSpec`/`QFinal`
  theorems are also non-vacuous through the proved dichotomies (`decide`,
  `q_decide`), which produce complete states for every satisfiable input.
* `nclOf_closed`, `nside_nclOf` — `nclOf cl R` (an `XClosed` closure such as
  `xcl`, plus the `≤m R.C` of the NN rule and the `Self` concepts of every
  generating, `≤` and ABox role) satisfies `NClosed`, and the side
  conditions of the completeness theorems reduce to conditions on `cl`
  (no automaton concepts, simple roles under `≤` and `¬∃R.Self`, nominals
  among the listed individuals, ABox facts in the closure).

SHOIQ + Self search: fragment, termination status, requirement invariant
(`NFrag.lean`, `NLoop.lean`, `NReq.lean`, third pass 2026-11-28):

* `nside_frag` — for every TBox in the SHOIQ + Self fragment
  (`XTBox.ShoiqFrag O inds`: no role chains; every GCI subconcept free of
  automaton states, with `≤`/`≥` and `Self` only on simple roles, and
  nominals only among `inds`) and every ABox over `inds` whose types are in
  the fragment, the closure `nclFrag O A inds E` (the `xcl` closure of the
  TOP encoding over the nominals, the asserted types and `E`, extended by
  `nclOf` with the ABox roles) meets all side conditions (`NSide`).
* `owl_frag_consistent`, `owl_frag_nonsubsumption` — hence a complete
  clash-free reachable state certifies OWL consistency of TBox plus ABox,
  and every non-subsumption at an unblocked node, with no hypothesis on the
  closure.  Witness: `frag_nonvacuous`.
* `nnext_not_acc` — **the strategy-free SHOIQ search does not terminate**:
  from `(≥2 R.C)(o)` with the rule `C → {o}` there is an infinite run.  The
  generating rule makes two unequal successors with `C`, both get `{o}`, the
  nominal rule merges both into `o`; the second merge merges two unequal
  nodes, so `(o, o)` becomes an inequality (a clash), the `≥2 R.C`
  requirement is lost, and the round repeats at fresh positions.  The run
  passes through clash states only; Konclude stops a branch at its first
  clash, so this is not a port defect.  A termination theorem must use the
  clash-free relation (a rule applies only to a state that does not clash)
  or a stronger fairness restriction.
* `NStep.req_keep`, `NStep.nreq_keep` — the requirement invariant: a
  satisfied generating requirement (`Req`) or NN requirement (`NReq`) of a
  node survives every rule application after which the node is alive and the
  state does not clash.  Label rules, the generating and the NN rule only
  extend the state (`NExt`); a merge of `y` into `z` replaces `y` by `z` in
  the witness list (edges moved, tree edges to the parent turned into
  `Self` loops, inequalities redirected; `merge_req`, `merge_nreq`).  The
  only way to lose a requirement is a nominal merge of two unequal nodes,
  which clashes (`merge_neq_clash`).  `gen_req`, `nn_nreq`: the fired rule
  establishes its requirement.  So in a clash-free run the generating rule
  fires at most once per (node, descriptor) while the node lives, and the
  NN rule at most once per (nominal, `≤` descriptor).  Witness:
  `req_keep_nonvacuous` (a real two-step run).
* `NStep.label_keep` — labels of surviving nodes only grow.
* `merge_nreq_target`, `NStep.nreq_moves` — when a nominal is merged into
  another, its NN requirement and its `≤m R.C` move to the target; so an NN
  requirement, once met, is met at the nominal or its merge target after
  every clash-free step.  Witness: `nreq_moves_nonvacuous`.
* `n_unsat_exact`, `n_subsumption_exact` (`NSubsume.lean`) — a concept `C`
  (in the fragment, not mentioning the nominal `j`) is tested on the ABox
  `C(j)` for an individual `j` no GCI mentions: given termination from the
  initial state, the search closes exactly when `C` is unsatisfiable
  w.r.t. the TBox; `A ⊑ B` is the case `C = A ⊓ ¬B`.  Semantics: the
  `XInterp` semantics of the TBox (the OWL version, also with respect to an
  ABox, is `owl_n_subsumption_exact` in `NSubOWL.lean`).  Witness: `unsat_exact_nonvacuous`.
* `n_decide`, `owl_frag_exact` (`NExact.lean`) — the clash-free relation
  `NNextC` (a rule applies only to a state that does not clash): from every
  state where it terminates (`Acc`) the search closes or reaches a complete
  clash-free state; so over the fragment, *given termination from the
  initial state*, the search closes exactly when TBox plus ABox are
  OWL-inconsistent.  Witness: `frag_exact_nonvacuous`.  Removing the `Acc`
  hypothesis is item (a) below.
* `n_depth`, `NStep.measure`, `nnextB_acc`, `nnextC_acc_of_bound`
  (`NTerm.lean`) — termination of the clash-free search given a nominal
  bound.  Measure: first the number of created nominal positions (only the
  NN rule raises it; bounded by `B`), then `nμ S = Σ_{x alive} wt x ·
  M^(D - |x|)` with `wt x = (|cl|+2)·(missing descriptors of x) + (unmet
  generating requirements of x) + 1`, `D = nDepth cl` (no alive node is
  deeper: two blockable prefixes with equal label pair and edge roles would
  block, `n_depth`), `M = slotBound cl · wMax cl + 1`.  A label rule adds a
  missing descriptor; a merge (`≤` rule, nominal rule) kills a node and no
  survivor gets heavier (requirements survive, `NStep.req_keep`); the
  generating rule meets one requirement of `x` at weight `M^(D-|x|)` and adds
  fewer than `slotBound cl` nodes of weight `≤ wMax` one level deeper.  So
  every clash-free run that creates at most `B` nominal positions is finite,
  under every strategy (`nnextB_acc`), and the search from `S₀` terminates if
  all states reachable from `S₀` have at most `B` created nominal positions
  (`nnextC_acc_of_bound`).
* `nnextC_acc_noAtMost`, `init_acc_noAtMost`, `owl_frag_exact_noCount`,
  `n_subsumption_exact_noCount` (`NTerm.lean`) — without `≤` descriptors in
  the closure the NN rule never fires, so the clash-free search terminates
  under every strategy.  The closure contains both signs of every
  subconcept, so this is the fragment with no number restriction at all
  (`XC.NoCount` on every subconcept of the TBox, the ABox types and the extra
  concepts; `nclFrag_noAtMost`): SHOI with nominals, `Self`, transitive
  roles, role hierarchy and ABox.  There exact OWL consistency and
  subsumption hold **unconditionally**.  Witness: `noCount_nonvacuous`.
* `n_subsumption_exactA`, `xsub_iff_owl`, `owl_n_subsumption_exact`
  (`NSubOWL.lean`) — subsumption with respect to TBox *and ABox*: the ABox
  extended by `(A ⊓ ¬B)(j)`, `j` an individual neither the TBox nor the ABox
  mentions (`XABox.FreshInd`).  Adding the assertion is conservative
  (`setInd_modelsA`: send `j` to a counterexample), so, given termination,
  the search closes exactly when `OWL.EntailsSub (O.toOWL A) A B` (the OWL
  translation of TBox plus the original ABox).  This replaces the earlier
  "monotonicity under added ABox axioms" gap: the test individual is in
  `inds` but the OWL ontology is the one without the test assertion.
* `owl_n_subsumption_exact_noCount`, `owl_n_classify_noCount` — the same
  without number restrictions, unconditionally: for every pair of class
  names the search terminates, closes or reaches a complete clash-free
  state, and closes exactly when TBox plus ABox entail `SubClassOf(A, B)`.
  Witness: `subOWL_nonvacuous`.

The port's lazy new-nominal step (`NLazy.lean`, `NLazyNV.lean`):

* `NS.convert`, `PStep` — the port's NN step (`completion/u08.rs`,
  `ht_apply_nn_rule`) as a rule: at a nominal `x` with `≤n R.C`, a blockable
  lateral `R`-neighbour `y` with `C` (not a child of `x`) is moved into a
  fresh nominal position (created as an `R`-neighbour of `x` with `C`, then
  `y` merged into it: subtree pruned, label and edges moved).  The port
  converts all candidates at once and then merges; that is a sequence of
  `PStep` steps.  The functional case (one fresh nominal successor, all
  candidates merged into it) is a conversion followed by `≤` merges.
  `PStep` keeps every `NStep` rule except the HS NN rule.
* `PStep.sound`, `PCloses.no_realization`, `p_inconsistent_of_closes` — a
  closed port search proves TBox plus ABox inconsistent (the conversion
  renames a node; its model element is unchanged).
* `PStep.ninv`, `PReach.ninv` — the invariant `NInv` holds on every state
  the port's relation reaches.
* `pcomplete_ncomplete` — where no port rule applies, no `NStep` rule
  applies (the HS NN rule's premises give a conversion), so the model
  construction of `NDecide` applies to the port's finished states.
* `p_decide`, `owl_port_exact` — given termination of the clash-free port
  relation from the initial state, the port's search closes exactly when
  TBox plus ABox are OWL-inconsistent.
* `PStrategy`, `strat_acc`, `strat_decide` — a strategy is any choice of a
  whole rule instance (all its branches) wherever a port rule applies; the
  port's per-node priority order (nominal 7, unqualified `≤1` 5.5, `≥` 5,
  `∃` 4, `≤` 3, the NN step inside `≤`) is one.  Termination of the port
  relation gives termination of every strategy, and every strategy keeps
  the dichotomy.
* `PStep.measure`, `pnextB_acc`, `pnextC_acc_of_bound` — every clash-free
  port step either converts (one more created nominal position) or lowers
  the `NTerm` measure, so every clash-free run within a nominal budget is
  finite, under every strategy.
* `pnextC_acc_noAtMost`, `owl_port_exact_noCount` — without number
  restrictions the conversion never fires: the port's search terminates
  under every strategy and is exact against OWL, unconditionally.
* `lazyNN_nonvacuous` — witness: the lazy step fires on a reachable state.

Role chains (`QChain.lean`):

* `ctab_model` — a tableau whose labels may carry automaton states `∀w.C`
  (`XC.allw`, the words still to be read) and are saturated under the
  automaton rules (`allToW` start, `allwNil` accept, `allwStep` read an
  edge, `allwSub` hierarchy `ε`-moves, `allwTrans` transitive loops,
  `allwChain` chain expansion, keeping the transitive role when there is
  one) has a model of the source TBox *with its role chains*: roles are
  interpreted by the least relation containing the edges and closed under
  the hierarchy, transitivity and the chains (`RC`). Side conditions: chains
  closed under inversion (`ChainsInv`, as for the automata of a regular
  RBox), cardinalities and `¬∃R.Self` on roles simple in the presence of
  chains (`SimpleC`), no chain below a domain role. The induction on `RC`
  (`psi_closed`) is the automaton-run argument.
* Limit of the word states: for non-recursive regular chains the reachable
  words are finitely many, so a finished finite tableau can exist; for
  recursive chains (`R ∘ S ⊑ R`, `S ∘ R ⊑ R`) the words grow without bound
  and Konclude's automaton loops (states, not words) are needed. A search
  that builds `CTab`s and its termination are not done.

`CCEQ` hosts and the partial-equivalence read-off (`QTab.lean`, `QLazy.lean`):

* `QTab.truthJ` — the tableau truth lemma holds for *any* interpretation
  with the canonical roles and individuals that agrees with the labels on
  the atoms of the concept (`Resp`); atoms outside the labels are free.
* `lazy_model` — let the hosts (`LazyDefs`: a host predicate, definitions,
  an acyclicity rank as the port's self-reaching check guarantees) be
  unfolded lazily: labels closed under `A → D` and `¬A → ¬D`, and no rule
  other than its own unfolding has a host in its trigger (`HostFree`). If
  the encoding axiomatises the source TBox once `D ⊑ A` is added for every
  host, every tableau (SHIQ: `otab`; SHOIQ + Self: `ntab`) has a model of
  the source TBox satisfying all labels: hosts are reinterpreted by their
  definitions, by recursion on the rank (`lzA`).
* `cceq_refutes` — with a marker `m` whose absorbed rules make every
  listed part `P` of the definition imply `m`, and every instance of the
  definition an instance of some listed part (conjuncts, nonempty list):
  if `m` is not in the root label, that model satisfies the root label and
  makes the host false at the root. So `bridge_model_refutes_candidate` on
  a `CCEQ` host (refute iff the marker is absent) is correct.

Konclude's optimized SHIQ blocking (`QTab.lean`, `QOpt.lean`):

* `qtab_model` — every SHIQ tableau (labels clash-free and saturated with
  respect to the tableau's own neighbours; `≤` counts neighbours without
  `¬C`) has a model of the TBox satisfying every label. The tableau already
  admits `∃R.Self` (`selfPos`: a loop edge; `selfNeg`: no loop edge, `R`
  simple), so SHIQ+Self only needs a graph construction with loop edges.
* `opt_model` — a finished clash-free SHIQ graph in which every directly
  blocked node `w` (predecessor `v`, blocker `w'`, any node, not only an
  ancestor) passes `isLabelConceptOptimizedBlocking` — B1 `L(w) ⊆ L(w')`,
  B2 (universals of `w'` over the edge to `v` hold at `v`, incl. the
  transitive/automaton step), and either the c-path (B3c: `¬C ∈ L(v)` for
  every `≤n S.C` of `w'` over the edge; B5: no `≥n R.C`, `n ≥ 2`, of `v` has
  `C` at `w`) or the a-path (B3a: `¬C ∈ L(v)` or fewer than `n` successors of
  `w'` with `C`; B4: every `∃`/`≥n` of `w'` is met by the edge to `v` or by
  `n` successors of `w'`) — has a model of the TBox; root label satisfied,
  root named classes exact. Model: a-blocked nodes are unravelled to copies
  of the blocker with `v` as predecessor; c-blocked nodes are folded onto a
  fixed path of the blocker (`dp`). Konclude's accept condition is exactly
  (c-path ∨ a-path) after B1, B2: the code returns early on `cBlocked`
  (B3c ∧ B5) and otherwise requires the B3 counts and B4.
* `QFinal.toOFinal` — on a finished graph every pairwise-blocked node passes
  the a-path, so Konclude's test accepts at least the pairs pairwise
  blocking accepts.
* `opt_nonsubsumption_owl` — hence a non-subsumption read off a finished
  graph under Konclude's blocking (absorbed terminology `xabsorb`) is
  correct under OWL semantics.

Optimized blocking under the port's priorities (`Fair.lean`):

* `fairNext_wellFounded` — for every blocking status that covers optimized
  ancestor blocking (`Blocking.CoversOpt`: label subset plus `BackOK`),
  every *fair* run (SOME applied only when no other rule is applicable —
  Konclude's lowest processing priority for generating rules) is finite.
  Depth bound by `depth_bound_opt`.
* `fair_decide`, `fair_closes_iff_unsat` — the fair search is total and,
  with `FoldSpec` on completed graphs, exact.
* `foldSpec_optAnc`, `optAnc_closes_iff_unsat` — the concrete optimized
  subset blocking with ancestor blockers (`Blocking.optAnc`) satisfies both
  conditions, so the fair search with it decides satisfiability exactly.

Classification level:

* `known_subsumer_sound` — a named class in the root label after
  deterministic steps only is an entailed subsumer (the port's deterministic
  subsumer shortcut).
* `absent_refutes` — a class absent from the root label of any complete
  clash-free graph is not a subsumer (`bridge_model_refutes_candidate`).
* `authoritative_readoff` — after a fully deterministic run the root label
  is exactly the set of entailed named subsumers.
* `subsumption_test_exact`, `unsat_test_exact`, `consistency_test_exact`.
* `subjectAnswer_exact`, `subjectAnswer_exists` — the KP-set per-subject
  answer (known subsumers ∪ possible subsumers verified by `A ⊓ ¬B`) is
  exact, and exists for every subject.
* `certifiedAnswer_exact` — the same for an arbitrary blocking status when
  every verdict carries its certificate (closed search, or complete
  clash-free graph with `FoldSpec`); `subjectAnswer_certified` shows the
  ancestor-blocking answers are such certified answers.

Saturation (the pre-pass that answers most subjects in production):

* `SatGraph.Step.inv`, `SatGraph.Reach.inv` — saturation steps (derived
  descriptor, new node, link to a node whose seed is forced) keep labels
  entailed by seeds and links sound.
* `SatGraph.clashed_unsat`, `SatGraph.clashed_row` — a clashed node (local
  clash or clash propagated over an existential link) proves its seed
  unsatisfiable (`CLASHED` ⇒ unsat-certain).
* `SatGraph.sufficient_exact`, `SatGraph.sufficient_row` — a node in a
  sufficient region (`SuffRegion`: rule saturation without branching,
  linked existentials, forward and backward universal propagation over
  links, domain concepts over links) is satisfiable and its positive named
  classes are exactly the entailed named subsumers (sufficient completed
  node ⇒ sat-certain with the exact subsumer row).

Preprocessing:

* `absorb_faithful` — the concrete absorption is faithful.
* `closure_closed` — the closure construction is closed.

Headline (no hypotheses beyond the fragment):

* `concept_test_exact O C` — the test of `C` on `absorb O` closes iff `C` is
  unsatisfiable w.r.t. `O`.
* `ontology_consistency_exact O`.
* `run_terminates O E`.
* `bridge_classification_exact O Q`, `bridge_classification_total O Q`.

Against the OWL 2 direct semantics (`OWL/Semantics.lean`):

* `owl_entailsSub_iff`, `owl_unsat_iff`, `owl_inconsistent_iff` — the
  translation `TBox.toOWL` preserves and reflects entailment.
* `owl_bridge_classification_exact` — the KP-set classification answers are
  exact w.r.t. `OWL.EntailsSub` / `OWL.Unsatisfiable` of the translated
  ontology.
* `owl_consistency_exact` — the TOP test closes iff `OWL.Inconsistent`.

Strategy-restricted new-nominal step (`NStrat.lean`, `NStratNV.lean`):

* `RStep` — the port relation the changed port should follow.  Rules of
  `NStep` that neither merge nor create nominals (`base`); the `≤` merge,
  but at a nominal never on a blockable lateral candidate (that goes to the
  NI step) and a nominal only into a nominal of no higher level; the
  nominal rule; and the NI step `ni` (Motik–Shearer–Horrocks' NI rule in
  lazy form): at a nominal `x` with `≤n r.c` and a blockable lateral
  `r`-neighbour `y` with `c`, branch over merging `y` into each nominal
  `r`-neighbour `z` of `x` with `c` of level at most `level x + 1` (not
  known to differ from `y`), or converting `y` into a fresh nominal at the
  canonical position `niPos x k i`, made unequal to all those `z`.  Levels
  are read off positions (`nlvl`: individuals 0, `niPos x k i` one above
  `x`).
* `RStep.sound`, `RCloses.no_realization`, `r_inconsistent_of_closes` —
  a closed restricted search proves inconsistency.
* `RStep.ninv` — reachable states meet `NInv`.
* `RStep.measure`, `rnextC_acc_of_bound` — every clash-free step either
  creates one nominal position or lowers the `NTerm` measure, so
  termination is again exactly a bound on created nominal positions.
* `rcomplete_ncomplete` — a state where no restricted rule applies is
  complete for `NStep` (wherever the HS NN rule or a `≤` merge on a lateral
  candidate applies, the NI step applies; any other merge has a
  level-respecting instance).  Hence `r_decide` and `owl_rport_exact`:
  exact SHOIQ + Self consistency against OWL given termination.
* `ni_nonvacuous` — on the `NLazyNV` input the NI step applies at a state
  reachable from the initial one, and its conversion branch creates one
  nominal position.
* `ni_nonvacuous_r` — the same, with the state reached through the
  restricted relation (`RNextC`): the five steps before it are clash-free
  `RStep.base` and `RStep.nom` steps (`lazyNN_nonvacuous'`, `BaseOrNom`).

Termination of the restricted search (`NLevel.lean`):

* `LInv` — the level invariant: (shape) every created nominal position is
  `indPos i` (`i ∈ inds`) or `niPos x k i` with `x` a created nominal
  position and `k < |cl|`; (lvl) its level is at most `nDepth cl`; (latD) a
  blockable `u` with a lateral edge to `v` has `|u| + level v ≤ nDepth cl`;
  (indL) the node of every individual has level 0; (cntB) for every nominal
  `x` and index `k` at most `N + 1` positions `niPos x k _` are created
  (`N = atMostMax cl`, the sum of the numbers of the `≤` entries); (lists)
  for an alive nominal `x`, if positions `niPos x k _` exist then the `k`-th
  closure entry `≤n r.c` is in the label of `x` and there is a
  pairwise-unequal list of that many nominal `r`-neighbours of `x` with `c`
  of level at most `level x + 1` (`NS.NIW`).
* `LInv.cnt_le` — in a clash-free state that count is at most `n` (more
  would be a `≤` clash), which is what bounds the NI conversions.
* `LInv.merge` — a merge keeps `LInv` under three side conditions on depth
  and level (`latD_merge`) and no known inequality; `list_merge`,
  `niw_merge` move the witness lists along the merge.
* `LInv.ext`, `LInv.addLabel`, `LInv.mkN_tree` — label rules and the
  generating rule; `NStep.base_shape`: a `base` step is one of these.
* `LInv.convertW` — the NI conversion: the new nominal has level
  `level x + 1 ≤ nDepth cl − 1` (the candidate is lateral to `x` at depth
  `≥ 2`), and the list for `(x, k)` grows by it.
* `RStep.linv` — every restricted step into a clash-free state keeps
  `LInv` (the `≤` merge uses `canMerge_H1` and `merge_H3`; the nominal rule
  with a known inequality ends in a clash); `RReach.linv` — on every
  clash-free reachable state `NInv`, `NDepthOK` and `LInv` hold.
* `LInv.lvl_card`, `LInv.nomC_le` — counting: the created nominals of level
  `ℓ + 1` are at most `|cl| · (N + 1)` times those of level `ℓ` (map to the
  parent code and index, `niParent`), so `nomC ≤ nomBound cl inds`
  `= (nDepth cl + 1) · |inds| · (|cl|·(N+1) + 1)^nDepth cl`.
* `rreach_nomC`, `rnextC_acc_init` — every reachable state (clash states
  one step past a clash-free one) has at most `nomBound + 1` created
  nominal positions; **the clash-free restricted search terminates from
  the initial state of every ABox** (no fragment condition beyond the
  closure conditions `NClosed`).

Unconditional exactness under the restricted strategy (`NRExact.lean`,
`NRKPSet.lean`), SHOIQ + Self with number restrictions, against OWL:

* `owl_rport_exact_full` — termination, dichotomy, and: the search closes iff
  the OWL translation of TBox plus ABox is inconsistent.
* `owl_r_subsumption_exact` — the search on `A` plus `(A ⊓ ¬B)(j)`
  terminates and closes iff TBox plus ABox entail `SubClassOf(A, B)`.
* `owl_r_classify` — the same for every pair of class names, with the
  dichotomy.
* `ranswer_exact`, `ranswer_exists` — the KP-set answer (subject test
  `A(j)`; absent named classes in the label of the node of `j` refuted by the
  model of the open state; the rest verified by `(A ⊓ ¬B)(j)`) is exact
  (unsatisfiability and every subsumption, against OWL) and exists for every
  subject.
* `rport_exact_nonvacuous`, `r_subsumption_nonvacuous` — every hypothesis
  of these holds on an input with a number restriction (`A₀ ⊑ ≤1 R.A₁`,
  `A₀(a₀)`).

Regular role chains (`RChain.lean`, `RChainKP.lean`), SROIQ + Self with
ABox, against OWL:

* Design: Konclude's preprocessing (`CRoleChainAutomataTransformation
  PreProcess`, port `preprocess/role_chain_automata.rs`) turns `∀R.C` over a
  complex role into a trigger, fresh state concepts (`CCAQAND`) and
  transition concepts `∀r.q'` (`CCAQALL`); the Lean model does the same with
  fresh atoms (`fa base k t`): `Y(k)` for the `k`-th universal `∀R.C` of the
  input (`occL`), `X(k, q)` for the states of `R`'s automaton, and the axioms
  `Y ⊑ X(q₀)`, `X(q) ⊑ ∀r.X(q')` per transition, `X(f) ⊑ C` per final state,
  `¬Y ⊑ ∃R.¬C` (the generating side, `CCAQSOME`); `∃R.C` over a complex role
  is `¬Y` of `∀R.¬C`.  The chains are dropped; hierarchy and transitivity
  stay.  So the automaton propagation is done by rules the search already
  has (in `xtop` each axiom is the TOP rule `¬X(q) ⊔ ∀r.X(q')`, then the OR
  and `∀` rules of `RStep`/`NStep`; the port absorbs it as a lazy
  unfolding `X(q) → ∀r.X(q')`, which `QAbsorb`-style absorption covers),
  and the states are atoms of the closure.
* `RegAut O aut` (Horrocks–Kutz–Sattler, as closure properties): chains
  closed under inversion; a role without automaton is reached by no chain;
  each automaton reads its role into a final state, is closed under the role
  hierarchy, splits a transition over a transitive role in two, has a run
  reading the word of every chain over a transition labelled with the
  chain's super-role, and is sound (every run is a path of the role in every
  model of the RBox).
* `chElim_sound` — a model of TBox (with chains) and ABox is a model of the
  translation with the read-off automaton atoms (same domain, roles,
  individuals, input atoms).  `chElim_complete` — a model of the
  translation is a model of the input after reinterpreting each role by the
  least relation closed under hierarchy, transitivity and chains (`RCl`;
  `chI_Y`: the trigger is the universal over that relation, by induction on
  `RCl` with the automaton states, `psi_closed`).
* `owl_rchain_exact` — on the translated input the restricted search
  terminates, ends closed or complete, and closes iff the OWL translation of
  the input *with its chains* is inconsistent.  `rchain_subsumption`,
  `owl_rchain_classify` — the same for `A ⊑ B` with respect to TBox and ABox,
  for every pair of input class names.  Side conditions (`ChFrag`): atoms
  below `base`, cardinalities and `Self` on simple roles no chain reaches, no
  word states, nominals among the individuals.
* `rchain_nonvacuous` — the recursive chain `R ∘ S ⊑ R` (automaton `R S*`,
  infinitely many word states, so `QChain`'s word model cannot finish):
  every hypothesis holds and the search provably closes.

Model reuse and told subsumers (`NReuse.lean`), SHOIQ + Self, restricted
search:

* `state_model` — a complete clash-free state of any subject test gives one
  model of TBox and ABox with an element for every alive unblocked node whose
  named classes are exactly the atoms of its label.
* `refuted_sound`, `owl_refuted` — a pair `(c, b)` with `c` and without `b`
  at some node of such a state, of any subject's test (`Refuted`), is not
  entailed.
* `told_sound` — told subsumers (`Told`: reflexive–transitive closure of
  `a ⊑ … ⊓ b ⊓ …`) are entailed.
* `rkanswer_exact`, `rkanswer_exists`, `rkanswer_reuse_exact` — the answer
  that accepts told subsumers without a test and drops refuted candidates
  before verification is exact and total; `rchain_kanswer_exact`: the same
  for SROIQ + Self with chains on the translated input.
* `rkanswer_nonvacuous`, `rchain_kanswer_nonvacuous` — the hypotheses hold
  on concrete inputs (one with a number restriction, one with the recursive
  chain).

Datatypes (`DType.lean`), the bridge's atomic fragment:

* The fragment: data roles `dr` (never inverted), data atoms `da` (the
  `__dt__` concepts of the exact atomic map), data quantifiers `∃ ∀ ≥ ≤` over
  data roles with Boolean combinations of data atoms as fillers, object
  quantifiers over object roles, no literals (`DataHasValue`, data
  assertions), no transitive data roles, role inclusions within one sort
  (`DFrag`).  `axD` is the datatype theory (inclusions, disjointness,
  emptiness among the atoms: the bridge's unit and bottom clauses), valid in
  the value space (`hvalid`).
* Semantics (`IsDModel`): interpretations on `Ob ⊕ V` with object roles
  between objects, data roles from objects to values, data atoms fixed by
  `ext` on values, class axioms and ABox on objects.
* `dElim_sound` — a two-sorted model is a model of the translation (`dJ`:
  values carry `Dat`).  `DCtx.model` — a model of the translation is a
  two-sorted model on its non-`Dat` elements: for every object only the
  data successors that witness its data quantifiers are kept (`K`, at most
  `qBound O A` of them, the sum of the numbers of the data quantifiers) and
  they get pairwise different values of their own type (`fv`, `fv_inj`); the
  hypothesis `hreal` says every type allowed by `axD` has that many values
  (for infinite datatypes such as `xsd:integer` and its intervals this
  holds; finite ranges such as `xsd:boolean` need `axD` to record their
  size, which this version does not model).
* `ddata_exact` — termination, dichotomy, and: the search on the
  translated input closes iff the input has no two-sorted model.
  `ddata_subsumption` — the same for `a ⊑ b` with respect to TBox and ABox
  (`DEntails`), through a fresh individual.  `ddata_nonvacuous` — every
  hypothesis holds for `A₀ ⊑ ≥2 p.D`, `D` the even numbers.
* Superseded by `DCount` (below) for finite ranges and literals.

Datatypes with value counts (`DCount.lean`, `DCountOWL.lean`):

* Count axioms `cax : List (XC × Nat)`: `(c, k)` says at most `k` values
  satisfy the data concept `c` (`DMapOK.count`, valid in the value space).
  `dElimC` adds `⊤ ⊑ ≤k p.c` for every data role `p` and every pair.  A
  literal `L` is `(L, 1)`; a finite range is its enumerated cover in `axD`
  (`B ⊑ T ⊔ F` for `xsd:boolean`) plus the counts of its literals, which is
  how the port's frontend represents them (exact enumerated covers,
  singleton clauses `L(x) ∧ L(y) → x = y`).
* Realizability (`DMapOK.real`): every type allowed by `axD` has a list of
  distinct values that is at least `qMax` long (`qMax` = the largest
  `dcost` of one data quantifier: `n` for `≥n`, `n + 1` for `≤n`, 1 for
  `∃`/`∀`; at least 1) or at least `k` long for a count axiom `(c, k)` it
  satisfies.  This is weaker than `DType`'s sum `qBound`.
* `dElimC_sound`: a two-sorted model is a model of the translation.
  `CCtx.model`: a model `J` of the translation gives a two-sorted model:
  object `o` gets, for data role `p` and type `P`, the first `mc o p P`
  values of the value list of `P`, `mc` the number of distinct
  `p`-successors of type `P` in `J`, capped by `min (|vl P|, qMax)`.  The
  count axioms keep the `J`-count of a capped type within its value list;
  prefixes make data role inclusions hold (`p ⊑ q` gives `mc p ≤ mc q`);
  `toD`/`fromD` transfer lists of distinct successors in both directions,
  so every data quantifier keeps its truth value.
* `ddataC_exact`, `ddataC_subsumption`: termination, dichotomy and
  exactness of the restricted search on the translated input against the
  two-sorted semantics, with `DMapOK` in place of `hreal`.
* OWL (`DCountOWL`): data roles are data properties `N.dpn n`, data atoms
  data ranges `N.drg a`, object roles object properties.  `hasD_iff_owl`,
  `dentails_iff_owl`: no two-sorted model iff the OWL translation has no
  model over the datatype map `Dm`; two-sorted entailment iff OWL
  subsumption over `Dm`, given `hext` (the range of each data atom has the
  extension `ext` whatever `Interp.dtype` is: true for datatypes of the
  map, facet restrictions of them, `DataOneOf` and Boolean combinations).
  `ddataC_owl_exact`, `ddataC_owl_subsumption`: the restricted search
  decides OWL consistency and subsumption over `Dm`.  The statements are
  over a fixed map (`DInconsistent`, `DEntailsSub`) because
  `OWL.Inconsistent`/`OWL.EntailsSub` quantify over every datatype map and
  so never know that `xsd:boolean` has two values.
* Literals: `owl_dataHasValue` (`DataHasValue(p l)` is
  `DataSomeValuesFrom(p DataOneOf(l))`), `owl_dataAssertion` (the data
  assertion `p(a, l)` is the class assertion of that), `lit_ext` (the range
  `DataOneOf(l)` has the extension `{l}` under every `dtype`), `lit_count`
  (the count axiom `(L, 1)` is valid).
* Witnesses (`DCountNV`): `xsd:boolean` with `A₀ ⊑ ≥3 p.B` (every
  hypothesis of `ddataC_owl_exact` holds, the input is inconsistent over the
  map, the search closes; `DType` cannot say this) and `A₀ ⊑ ≥2 p.B`,
  `A₁ ≡ ∃p.{"true"}` (every hypothesis of `ddataC_owl_subsumption` holds,
  `A₀ ⊑ A₁` over the map, the search closes).
* Not covered: disjoint data properties together with count axioms (seventh
  pass: covered with `DType`'s realizability in `DTypeDisj`), data properties in
  role chains or `HasKey`, `owl:topDataProperty`; the refinement claims in
  section 7 (gate shape, `DMapOK` checked by the port's cell certificates).

Known subsumers beyond told ones (`NReuseK.lean`):

* `Known O a c`: `c = a`, or `c` a top-level conjunct of the right-hand
  side of a GCI all of whose left-hand conjuncts are known for `a` (TOLD for
  a named left-hand side, the port's DEFINITION rule otherwise).
  `known_sound`, `told_known`; `known_not_told` (`N ⊑ A ⊓ ∃r.B`,
  `A ⊓ ∃r.B ⊑ M`: `M` known, not told).
* `rkanswerK_exact`, `rkanswerK_reuse_exact`, `rkanswerK_exists`: the
  KP-set answer accepting known subsumers without a test is exact and total;
  `rkanswerK_nonvacuous`.

Role disjointness, asymmetry, irreflexivity (`RDisj.lean`, `RDisjChain.lean`; seventh pass):

* What the bridge admits (`bridge.rs`, role-clause pass, around line 7830):
  `R(x,y) ∧ S(x,y) → ⊥` (DisjointObjectProperties and DisjointDataProperties,
  `disjoint_role_pair_clause`), `R(x,y) ∧ R(y,x) → ⊥` (AsymmetricObjectProperty,
  installed as `R` disjoint from `R⁻`), `R(x,x) → ⊥` (IrreflexiveObjectProperty,
  installed as the GCI `⊤ ⊑ ¬∃R.Self`, only for roles in
  `forced_nonempty_roles`), and reflexivity (`⊤ ⊑ ∃R.Self`).  Symmetry is an
  inverse inclusion, functionality a `≤1`.  All of them are now covered:
  reflexivity and irreflexivity are GCIs of the object language (with `Self`
  on a simple role), disjointness and asymmetry are a list `dj` of role pairs.
* `NS.DClash`: two nodes `x`, `y` with `S.Nbr x R y` and `S.Nbr x S y` for a
  pair `(R, S)`; `Nbr` is the neighbour relation of the `∀` rule (tree edges
  both ways, lateral edges, `Self` loops, role hierarchy), so the clash is the
  port's link-install and merge checks (`createIndividualNodeDisjointRolesLinks`,
  `areIndividualNodesDisjointRolesMergeable`).  `RNextD` is `RNextC` stopped
  at this clash too; `rnextD_acc`: termination carries over (subrelation).
* `rd_inconsistent_of_closes`: soundness (a realization maps `Nbr` into the
  role relations, `Realizes.nbr`).
* `ne_dkey`, `ntab_disj`: in the model of a finished graph (`ntab`) every edge
  from `p` to `q`, for every role, is a graph neighbour from `tl p` to one
  node `dkey p q`; for simple roles the model relation is the edge relation
  (`tc_simple`), so a disjointness violation in the model is one in the graph,
  which `toNG_nnbr` maps to the state.  `nmodel_of_complete_disj`: a complete
  state without either clash has a model of TBox, ABox and `dj`.
* `owl_rdisj_exact`: for the SHOIQ + Self fragment (`ShoiqFrag`) with ABox
  and disjoint pairs of simple roles, the search with disjointness terminates,
  ends closed or in a complete state without either clash, and closes exactly
  when `O.toOWLRD A dj` (the OWL translation plus
  `DisjointObjectProperties(R S)` per pair) is inconsistent.
  `owl_rdisj_subsumption`: the same for `SubClassOf(a, b)` through a fresh
  individual (with the dichotomy; classification is this for every pair).
* `owl_asym_iff`: `AsymmetricObjectProperty(R)` holds in an OWL
  interpretation iff `DisjointObjectProperties(R R⁻)` does; `owl_irr_iff`:
  `IrreflexiveObjectProperty(R)` iff `SubClassOf(owl:Thing ¬∃R.Self)`.
* `owl_rchain_disj_exact`, `owl_rchain_disj_subsumption`: with regular role
  chains (`ChFrag`), disjoint roles reached by no chain (`ChainFree`; OWL
  requires disjoint roles to be simple, so this holds for every OWL 2 DL
  input): the chain translation keeps the roles (`chJ`) and interprets
  chain-free roles by the model's relation (`chI_free`), so disjointness
  transfers both ways.
* Witnesses (`RDisjNV`): `rdisj_nonvacuous` (`A₀ ⊑ ≤1 R.A₁`, `A₀(a₀)`,
  `Disjoint(R, S)`: every hypothesis holds), `rasym_closes` (`R(a,b)`,
  `R(b,a)`, `(R, R⁻)`: the search closes at the initial state by the
  disjointness clash and the OWL translation is inconsistent),
  `rchain_disj_nonvacuous` (recursive chain input of `RChainNV` plus a
  disjoint pair: closes, inconsistent).

Disjoint data properties (`DTypeDisj.lean`):

* A disjoint pair of data roles is a disjoint pair of object roles into the
  `Dat` elements of the translation `dElim`.  `DCtx.dI_disj`: `DType`'s
  construction gives two different kept data successors of one object
  different values across all data roles (`fv_inj`), so the two-sorted model
  keeps every disjointness of the model of the translation.
* `ddata_disj_exact`: with `DType`'s realizability (`qBound` values per
  admissible type: the sum over all data quantifiers of `∃`/`∀`: 1, `≥n`: `n`,
  `≤n`: `n + 1`) the search with disjointness on the translated input
  terminates and decides two-sorted consistency with disjointness.  Witness
  `ddata_disj_nonvacuous` (`A₀ ⊑ ∃p.D ⊓ ∃q.D`, `p`, `q` disjoint).
* Not covered: disjoint data properties together with finite ranges and
  literals (count axioms, `DCount`).  `DCount`'s prefix construction gives
  two roles the same first value, so it does not keep disjointness; a
  version would need the injective construction plus a global count over a
  data top role (`⊤ ⊑ ≤k u.c` with every data role below `u`).

Forced witness counts (`DCountPol.lean`):

* `XC.fq S c pos`: the witness counts the data quantifiers of `c` force at
  polarity `pos`: `n` for a data `≥n` at positive polarity, `n + 1` for a data
  `≤n` at negative polarity, nothing else.  `qForce S O A`: their maximum over
  the input (left-hand sides of GCIs negative, right-hand sides and ABox types
  positive), at least 1.
* `CCtx.truthP`: `DCount`'s construction with `M` values per uncapped type is
  correct in the direction a polarity needs (asserted concepts true in the
  model of the translation are true in the two-sorted model, refuted ones
  stay false) whenever `M` covers the forced counts of the concept.
  `CCtx.modelP`, `dElimC_iffP`, `ddataC_exactP`, `ddataC_subsumptionP`:
  `DCount`'s theorems with `DMapOK … (qForce S O A)` in place of
  `DMapOK … (qMax O A)`.  `qForce` is at most `qMax` (by inspection of the
  two definitions, not stated in Lean) and is smaller when a `≤n` occurs only
  positively (`dcountP_nonvacuous`: two-value type,
  `A₀ ⊑ ≤2 p.D`: `qMax = 3` fails, `qForce = 1` holds).

The port's blocking (`RPort.lean`):

* `PortSound T cl P`: every step of a search `P` is an `RStep`, i.e. the port
  applies a rule only where the restricted search applies it (it blocks at
  least what pairwise ancestor blocking blocks, at the states where it
  applies rules).  Then `bport_acc` (termination), `bport_inconsistent`
  (soundness), `bport_decide` (closed or a `P`-final clash-free state).
* `owl_bport_exact_of_model`: exact OWL consistency given a model at every
  `P`-final clash-free reachable state; `owl_bport_exact_of_complete`: the
  same when those states are `RComplete` (the port blocks exactly what the
  restricted search blocks where it stops).  `bport_nonvacuous`: `P = RStep`
  on `A₀ ⊑ ≤1 R.A₁`.

Test-only blocking and the port's priorities (`KLoop.lean`, `KPrio.lean`, `KPrioNV.lean`; eighth pass):

* `KStep`: the SHIQ rules of `QStep` where a node is blocked only when
  Konclude's optimized test `KTest` (B1–B5) holds against a proper ancestor;
  no pairwise blocking, no priorities.  `kNext_not_acc`: on
  `C ⊑ ≥2 R.C`, `C ⊑ ∃Q.C`, `Q ⊑ R` (the absorbed `b1` example) from the
  root label `{C}` this search has an infinite run, for every closure list
  (fire the two terminology rules at each new node, then `∃Q.C`, never
  `≥2 R.C`; `not_kdblk`: `KTest` fails at every node of the run, the c-path at
  `KB5` and the a-path at `KB4`).
* `KPStep` (the port's priorities as guards): the non-generating rules
  (`PLStep`, blocking by `KTest` only) are unrestricted; a generating rule at
  `x` needs a clash-free state, no applicable non-generating rule anywhere,
  and no applicable generating rule at a proper ancestor of `x` (`GenApp`).
  The order `≥` before `∃` within one node is not needed.
* `ktest_of_pw`, `pnot_blk`: under these guards a node that pairwise ancestor
  blocking blocks passes `KTest` against the same ancestor by the a-path, so
  every generating step of `KPStep` is a step of `QStep`.
* `pnext_wellFounded`: termination (every strategy within the guards, every
  alternative); `p_unsat_of_closes`: soundness; `pcomplete_of_final`: a
  clash-free state where no `KPStep` applies is `QComplete`, so
  `qmodel_of_complete` gives a model; `p_closes_iff_unsat`,
  `p_subsumption_exact`: exact satisfiability and subsumption.
* `kprio_subsumption_owl`: for every SHIQ TBox (`ShiqFrag`) the priority
  search on `A ⊓ ¬B` over the TOP encoding terminates and closes exactly when
  `A ⊑ B` is OWL-entailed.  No hypothesis on final states.
* Non-vacuity (`KPrioNV`): `oB1_shiq`, `kprio_b1` (the paper example is in the
  SHIQ fragment); `kprio_tK_acc` (the priority search terminates on the same
  absorbed input on which `kNext_not_acc` has an infinite run);
  `kprio_tK_gen` (the guarded generating step is enabled at the saturated
  root, so the guards do not empty the relation).
* `KPStep` is generic in the direct blocking `B` (`kB T`: `KTest` against a
  proper ancestor).  `BAnc B T` (`B` blocks at least what `kB T` blocks)
  gives termination and soundness; `BSub B T` (only ancestors) gives
  `pcomplete_of_final`.
* Anywhere blockers (`KAny.lean`): `BValid B T` — the root is never blocked,
  and a directly blocked node with an unblocked parent has an alive,
  unblocked, non-root blocker passing `KTest` (the port's
  `is_individual_node_valid_blocker` plus `is_label_concept_optimized_blocking`).
  `bsat_of_final`, `bfinal_of_final`: a final clash-free state is a finished
  graph `QSat` and `OFinal` with the chosen blockers; `pa_model_of_final`,
  `pa_closes_iff_unsat`, `pa_subsumption_owl`: termination and exactness
  against OWL for every SHIQ TBox and every `B` with `BAnc` and `BValid`.
  Witnesses: `kB_valid`, `pa_nonvacuous` (ancestor blocking), and
  `bDepth1_valid`, `pa_nonvacuous_any` (a genuine anywhere blocking: the
  ancestor test or `KTest` against any alive depth-one node).

The port's scheduler guard and nominals in the port search (`KPrio.lean`, `KPrioNV.lean`, `KPortN.lean`, `KPortNV.lean`; ninth pass):

* `Quiet B T cl S v` (SHIQ) and `QuietN B T S v` (nominal states): the `∀`,
  transitive `∀`, choose and `≤` rules at `v` are saturated and no generating
  rule is applicable at `v`.  `KPStep.gen` now requires only a clash-free
  state and quiet proper ancestors of the generating node (the scheduler the
  refinement found: shallowest node with pending work first; `≤` merges at
  priority 3 may come after `∃` (4) and `≥` (5) within a node).  The eighth
  pass's guards imply it (`KPStep.gen_old`); `kprio_pending_gen`: on `tK` a
  generating step at the root while the rule `C → ∃Q.C` is still pending.
* `ktest_of_pw` (both files): a pairwise-blocked node passes Konclude's test
  against its blocker `w` by the a-path using only `w`: `w`'s `∀`, transitive
  `∀` and choose rules on its parent give B2 and the first half of B3a (the
  parent of `w` has the label of the blocked node's parent), `w`'s `≤` rule
  and clash-freeness the rest of B3a, `w`'s generating rules B4.  Since `w`
  is a proper ancestor of the generating node, the ancestor guard suffices.
  So `pnext_wellFounded`, `p_closes_iff_unsat`, `kprio_subsumption_owl` and,
  with anywhere blockers, `pa_subsumption_owl` hold under the weaker guard
  (same statements; the relation is larger).
* `NS.Act` (`NSearch.lean`): the non-generating rules of `NStep` and `RStep`
  (label rules, `≤` merge, nominal rule) no longer require that the node is
  not indirectly blocked; the generating rule still requires `¬ S.Blk`.  The
  relation is larger, termination, soundness, completeness and every OWL
  theorem built unchanged (only constructions of steps changed).  Needed
  because the port applies non-generating rules wherever *its* blocking does
  not block, which may be below a pairwise-blocked node.
* `NS.KTestN` (B1–B5 on `NS`): B2, B3c, B3a, B4 read the tree edge of the
  tested node `y` into its parent; B5 reads `NS.Nbr` of the parent (tree,
  lateral, loop); B3a and B4 count `NS.ONbr` neighbours of the blocker
  (every neighbour but its parent: children, lateral nominals, itself over a
  loop).  `NS.KBlockedBy` keeps `2 ≤ w.length`, so individuals and nominals
  never block or are blocked.  `nkB T`: ancestor blocking by this test;
  `NBAnc B T`: `B` blocks at least that (anywhere blockers allowed).
* `KPStepN B T cl`: `NGStep` (the label rules, the `≤` merge with merges into
  nominals and the level condition, the nominal rule, the restricted NI step,
  all tagged with their node) at a node `B` does not block indirectly; the
  generating rule at a node not blocked by `B` in a clash-free state whose
  proper non-root ancestors satisfy `QuietN`.
* `ktest_of_pwN`, `pnot_blkN`, `kportN_rstep`: every step of `KPStepN` from a
  state with `NInv` is an `RStep`.  Hence `kportN_acc_init` (termination from
  the initial state of every ABox, via `rnextC_acc_init`), `kportN_closes`,
  `kportN_inconsistent` (soundness), `kportN_decide` (closed, or a clash-free
  state where no port step applies).  `kportN_gen_nonvacuous`: the guarded
  generating step applies at the individual of `a : ∃R.A`.
* Not proved: a model at a final clash-free state of `KPStepN` (such a state
  need not be `RComplete`: a node blocked by Konclude's test but not by
  pairwise blocking is not expanded); this needs `QOpt`'s unravelling over
  `NModel`'s domain (section 6).  Hence no exactness theorem for the nominal
  port search yet.

The weaker scheduler of consistency and ABox tests (`KPortW.lean`; tenth pass):

* The refinement found that in consistency/ABox tests the port orders by rule
  priority first, so a deeper node's `∃` (priority 4) may run while an
  ancestor still holds a qualified or `n ≥ 2` `≤` merge (priority 3).
  `QuietNW` is `QuietN` without the merge condition; `KPStepNW` is
  `KPStepN` with `QuietNW` for the ancestors of a generating node
  (`KPStepN.toW`: every old step is a new step).
* **This scheduler loses termination** (`kportNW_not_acc`): with Konclude's
  ancestor test as the blocking (`nkB`), on the ABox `a : C` and the TBox
  `C ⊑ F`, `C ⊑ ∃R.C`, `C ⊑ ∃R⁻.G`, `C ⊑ ≤1 R⁻.F`, `G ⊑ F`, for every
  closure list, the search has an infinite run.  The run: at the newest chain
  node the four `C` rules, the `∃R⁻.G` child (the parent has no `G`),
  `G ⊑ F` there, then the `∃R.C` child.  The merge of the parent and the
  `G`-child under `≤1 R⁻.F` stays pending forever (allowed by the weaker
  guard), so each chain node has one `R⁻`-neighbour with `F` besides its
  parent, and Konclude's test fails for every candidate: a-path at B3a (one
  such neighbour, not fewer than one; no `¬F` at the tested node's parent),
  c-path at B3c (no `¬F` there).  No node is ever blocked.  Under
  `KPStepN`'s guard the merge has to run before the deeper `∃`, and the
  search terminates (`kportN_acc_init`).
* Consequence for the Rust: termination of consistency/ABox tests needs the
  pending `≤` merges of the ancestors done before a deeper node generates (or
  some other argument specific to the port, e.g. a fairness guarantee that
  priority-3 work is eventually done, which the guard alone does not give).
  Whether the Rust's actual order can produce this run (the merge postponed
  forever) is a question for the refinement: the Lean result shows only that
  the guard "ancestors quiet up to pending merges" is not enough.

Exactness of the port search with nominals (`NOModel.lean`, `KPortNE.lean`, `KPortNEV.lean`; tenth pass):

* `NOFinal T G cb` (`NOModel.lean`): `NFinal`'s nominal fields (lateral
  edges with a nominal end, nominal nodes unblocked, the NN condition, `Self`,
  nominal concepts) without pairwise blocking, plus `OFinal`'s blocking fields
  with B3a/B4 over `NGraph.ONbr` (neighbours of the blocker other than its
  parent: children, lateral nominals, the blocker over a loop), clash-freeness
  and the domain rule at directly blocked nodes, `db_par` (the parent of a
  blocked node is blockable) and `cb_par` (a c-path blocker is not the
  blocked node's parent).  The atMost field includes the choose rule.
* `notab : QTab T (NODom G cb)` and `nomodel_of_final`: paths `NOPath` start at
  nominal nodes `[(o, o)]`; an a-path-blocked child jumps to a copy of its
  blocker, a c-path-blocked child is folded onto a fixed path of its blocker
  (`ndp`); edges `NOE`: tree, inverse tree, fold, inverse fold, lateral (between
  every pair of paths whose last nodes are laterally linked; nominal nodes have
  a single path), `Self` loops.  Each QTab condition is checked by the six
  kinds of neighbours (`noe_cases`): `∀`/domain over copies and folds by B2 and
  the domain rule at the blocked node (`noe_graph`); `≥`/`∃` by the graph
  witnesses mapped through `nimg` (injective via the left inverse `oback`),
  the parent of a copy replaced by B4's witnesses, c-blocked children excluded
  by B5 (`no_atLeast`); `≤` by the preimage argument (`no_atMost`): folds into
  `p` excluded by B3c, blockable lateral neighbours of a nominal by the NN
  condition, the copy's parent by B3a (its other neighbours are `ONbr`
  neighbours of the blocker with `C`, fewer than `n`); `¬∃R.Self` needs
  `cb_par` (folding onto the parent creates a loop).
* `NBValid B T cl inds A` (`KPortNE.lean`): `B` blocks only nodes of length at
  least 3, and a directly blocked node with an unblocked parent has a good
  blocker: alive, unblocked, length at least 2, passing `KTestN`, and not the
  node's parent unless the a-path holds.  `NBAnc` now asks `B` to block what
  the *a-path* of Konclude's test blocks against an ancestor (the pairwise
  key lemma `ktest_of_pwN` gives the a-path), a weaker hypothesis; all
  ninth-pass results hold unchanged.
* `kportN_nofinal`: a final clash-free `KPStepN` state with `NInv` and valid
  blockers is `NOFinal` for the graph `S.toNGB B T inds i₀` (blocking
  `NBBlk B S`, blockers chosen by `repBN`, lateral edges between unblocked
  nodes) with `cb` = blocked by a blocker passing only the c-path.  Ingredients:
  `req_final` (the shallowest node with a pending generating rule could
  generate: its ancestors are quiet, `quiet_of_fin`), `merge_sat` (where no
  non-generating rule applies, `n + 1` candidates of `≤ n` are pairwise
  unequal; blockable lateral candidates at a nominal would fire the NI step,
  `ni_ng`; the others are merge classes, `ng_merge`).
* `owl_kportN_exact` (consistency), `owl_kportN_subsumption`,
  `owl_kportN_classify`: for every SHOIQ + Self fragment input, every `B` with
  `NBAnc` and `NBValid`, the port search terminates and closes exactly when
  TBox plus ABox are OWL-inconsistent, resp. entail `SubClassOf(A, B)`.
  Witnesses (`KPortNEV`): `nkBV` (Konclude's test against an ancestor without
  c-path-only blocking by the parent) meets `NBAnc` and `NBValid`
  (`nkBV_anc`, `nkBV_valid`) and the input `A₀ ⊑ ≤1 R.A₁`, `A₀(a₀)` meets the
  side conditions (`kportN_exact_nonvacuous`, `kportN_subsumption_nonvacuous`).
* Obligations for the Rust from this pass: (i) the candidate test includes
  every ancestor passing the a-path (`NBAnc`); (ii) blockers are alive,
  unblocked, blockable and pass the test; nominal nodes and their children are
  never blocked (`NBValid`); (iii) **a node is not blocked by its own parent
  through the c-path alone** — new; the port's ancestor candidates include the
  parent, and with `¬∃R.Self` at the parent the fold is unsound as a model
  construction (it need not make an answer wrong; not checked in the Rust).

Disjoint data properties with value counts (`DCountDisj.lean`, `DCountDisjNV.lean`; tenth pass):

* `CCtxD` (a copy of `DCount.CCtx` with three changes): per-role caps
  `Mf n` (`hML`: a quantifier's cost is at most the cap of its role), a data
  super-role `u` (`hsubu`: every data successor is a `u`-successor), and the
  realizability hypothesis `Σ_{n ∈ S.dr} Mf n ≤ |l|` or a count limit.
  `JW o P`, the joint witness list (deduplicated union of the per-role lists
  `WL o n P`); `dI` relates `o` by `n` to the value at position `i` of `vl P`
  when element `i` of `JW o P` is an `n`-successor.  `JW_len`: `JW o P` fits
  into `vl P` (sum of per-role caps, or the count axiom on `u`).  `toD`,
  `fromD` with `DCount`'s statements, so `truth` and `model` are `DCount`'s
  proofs; the hierarchy and disjointness hold element-wise (`dI_disj`).
* `roleMax O A n` (largest cost of a quantifier on `n`), `dMax S O A` (their
  sum over the data roles); `dMax_le_qBound` (for `S.dr` without
  duplicates), `DMapOK.mono`.
* `dElimC_iff_disj`, `ddataC_disj_exact`: for `DFrag` inputs with a data
  super-role (`SupD`: `⟨n, u⟩ ∈ O.rias` for every other data role) and
  `DMapOK … (dMax S O A)` (every admissible type has `dMax` values or a count
  limit `(c, k)` with at most `k` values), the restricted search with the
  disjointness clash on `dElimC` terminates and closes exactly when the input
  has no two-sorted model with the disjointness.  Witness
  `ddataC_disj_nonvacuous` (`A₀ ⊑ ∃p.T ⊓ ∃q.T`, `p`, `q` disjoint below `u`,
  boolean): all hypotheses hold and the search closes (the shape of `d17`;
  without the count axiom on `u` the translation would have a model).
* Check against the Rust bound (`cell_literals_and_requirement` on
  `goal/konclude-refine`, the `disjoint_data` branch): it sums over every
  quantifier occurrence of the source axioms and ABox assertions, any
  polarity, `∃`/`∀` 1, `≥n` `max n 1`, `≤n` `n + 1`, plus 2.  `dqL` (the
  Lean list) takes its quantifiers from the same axioms with the same costs
  (`dcost`; `¬` does not change them).  `dMax` picks one quantifier per data
  role, so distinct roles pick distinct occurrences and `dMax` is at most the
  sum of their costs, which is at most the Rust bound.  Hence a cell that
  meets the Rust requirement meets `DMapOK`'s first alternative.  Not
  covered: (i) a finite cell with fewer values than the Rust bound is
  admitted by `DMapOK` only through a count limit, which in Lean needs the
  count axioms on a super-role (`SupD`).  Reading of the Rust
  (`goal/konclude-refine`, `bridge.rs`): `cell_literals_and_requirement` is
  called only from the decimal-tower check (`decimal_cells_exact`: a cell
  whose free capacity is below the requirement defers, also the
  per-role-group path) and the IEEE float/double check (cells lacking values
  defer).  So for these families a cell below the bound is **declined**
  (pass).  The boolean and other finite enumerated families are not checked
  against the bound on that path; the bridge then relies on the engine's
  disjointness clash between value nodes.  Not established either way; a
  probe to run on the Rust: two disjoint boolean data properties both forced
  to `"true"` (the input of `ddataC_disj_nonvacuous`, expected inconsistent),
  and the same with `xsd:boolean` replaced by `integer[1,1]` written as a
  finite enumeration (run in the eleventh pass, section 7); (ii) `SupD` is
  no longer a hypothesis on the input (`DCountSup`, below); (iii) the correspondence
  of the bridge's source quantifiers with `dqL` is the usual bridge
  refinement obligation.

A fresh data super-role is conservative (`DCountSup.lean`, `DCountSupNV.lean`; eleventh pass):

* `supS S u` adds a fresh name `u` to the data roles, `supO S O u` adds the
  inclusions `n ⊑ u` for every data role `n` (`supR`); `FreshD S O u`: `u` is
  not a data role, not an object role and not transitive.
* `sat_withRole`: reinterpreting the role `u` does not change the meaning of
  a concept that does not mention `u` (`XC.NoR`); every concept of the
  fragment avoids a fresh `u` (`noR_of_objC`).
* `isD_up`: a two-sorted model of the input is a model of the extended
  input once `u` is read as the union of the data roles; `isD_down`: a
  model of the extended input is one of the input once `u` is emptied.
  `supD_conservative`: the input has a two-sorted model with the
  disjointness exactly when the extended input has.
* The extended input meets every hypothesis of `ddataC_disj_exact`
  (`dFrag_sup`, `disjSorted_sup`, `supD_sup`; simplicity: `subRole_sup`,
  `simple_sup` for every role other than `u`, `simple_sup_u` for `u` itself,
  since every inclusion into `u` goes through a data role; `sok_sup`; the
  value requirement does not change, `dMax_sup`).
* `ddataC_disj_exact_fresh`: for user input with the hypotheses of
  `ddataC_disj_exact` **without `SupD`** and a fresh `u`, the restricted
  search with the disjointness clash on the translation of the extended
  input terminates and closes exactly when the original input has no
  two-sorted model with the disjointness.  Witness
  `ddataC_disj_fresh_nonvacuous`: the input of `ddataC_disj_nonvacuous`
  written without a super-role (`p`, `q` disjoint, both forced to `"true"`),
  `u = 7` added by the translation, the search closes.
* Rust correspondence (not checked here): the theorem says what the bridge
  must do for finite cells below its bound — either carry a joint count over
  all data roles (what `u` does) or decline.  Section 7 (eleventh pass)
  records what the Rust does on such inputs.

## 4. Assumptions

* The semantics is the standard DL semantics on `Interp`; the source TBox
  is the normalized class-axiom list the bridge reads (`source_axioms`) as
  GCIs plus role inclusions and transitive roles. `OWLLink.lean` proves the
  semantics agrees with `ContextCalculus.OWL.Semantics` on the translation.
* Termination is proved for blocking statuses that block at least what
  ancestor equality blocking blocks (any strategy), and for statuses that
  cover optimized ancestor blocking under fair strategies (`Fair.lean`).
  The port's anywhere blocker search is covered by the model-existence and
  certified-answer theorems through `FoldSpec`.

## 5. Intended Rust correspondence and refinement obligations

| Lean | Rust (`engine/src/konclude_ht/`) |
|---|---|
| `SC` | `ConDescId` (`con_desc(..).get_concept()`, `.is_negated()`) |
| `Concept.and/or/some/all/not/atom/top/bottom` | `op::CCAND/CCOR/CCSOME/CCALL/CCNOT/CCATOM(named)/CCTOP/CCBOTTOM` (n-ary operand lists = nested binary) |
| `Graph.nodes`, node path | `IndividualProcessNode` ids; a node maps to the sequence of generating SOME-descriptor closure indices along its ancestors |
| `Graph.label` | `node_reapply_concept_label_set` |
| `Graph.edge` | `CIndividualLinkEdge` roles of the incoming edge |
| `Step.and/and₂` | `apply_and_rule` (u08) |
| `Step.or` | `apply_or_rule` (u09) + branching task creation |
| `Step.some` | `apply_some_rule` (u08) |
| `Step.all` | `apply_all_rule` (u09) incl. reapply queues |
| `Step.allTrans` | role-automaton transitions for transitive roles (`apply_automat_choose_rule`/`apply_automat_and_rule`, u05; `CCAQALL`) |
| `Step.rule` | `apply_implication_rule` (u09), lazy unfolding in `addConceptToIndividual` |
| `Step.domain` | domain/range concepts added at link install |
| `Closes` | DFS with chronological backtracking over branching tasks |
| `SubjectAnswer` | `bridged_classify_subject` + KP-set candidate loop |
| `absorb` | `encode_source_subclass`, `full_absorption_trigger`, `role_domain_trigger`, `install_resolved_top_gci` |

Refinement obligations (not proved; each is a precise statement):

1. *Rule refinement*: every label/edge change the port makes in one rule
   application is the effect of a finite sequence of `Step`s (n-ary AND = a
   sequence of `and`/`and₂`; reapply-queue processing = `all` steps).
2. *Completion*: when the port reports a satisfiable (clash-free, finished)
   graph, no `Step` is applicable in the corresponding Lean graph.
3. *Blocking*: the port's blocking status on a finished graph, read as a
   `Blocking`, satisfies `FoldSpec` (root unblocked, blocking inherited by
   descendants, blocker unblocked with label superset, and the `BackOK`
   condition that `is_label_concept_optimized_blocking` checks).
4. *Backtracking*: a port refutation corresponds to a `Closes` derivation
   (DDB backjumping and atomic semantic branching must be shown to prune
   only closed subtrees).
5. *Saturation and caches*: each port saturation step is a
   `SatGraph.Step` (derived descriptor, node creation, link with a forced
   seed); the port's sufficiency test on a node implies `SuffRegion` on the
   region of nodes it reads; the unsat cache and caching/blocking from
   saturation must correspond to a `Closes` derivation resp. to a complete
   clash-free graph with `FoldSpec`. This includes the port's node
   *reference modes*: a concept whose node is SUBSTITUTED by another
   concept's node is not a `SatGraph` node seeded with that concept, so
   `sufficient_row` does not cover its row (see section 7, "Substituted
   trigger concept", 2026-12-02).
   It also includes the *backend cache of the retained consistency
   base*: an individual whose ABox edges stay in the cached association
   (neighbour-expansion block) is, in the Lean graph, a nominal node that
   has those edges. Every rule whose applicability depends on them (`≤`
   merges, `∀` over them) must see them, so the port must release the block
   whenever its own state could make such a rule applicable: after new
   concepts, merges, and new links of the node itself (see section 7,
   "Cached ABox edge at a new successor", 2026-12-02).
6. *Absorption*: the port's terminology is `Faithful` to the source TBox.
7. *KP-set*: every published subsumer is a known subsumer or a candidate
   whose `A ⊓ ¬B` test closed; every non-published candidate was absent from a
   completed clash-free model or had an open test.

## 6. What remains (algorithm level)

* Tenth pass (2026-11-28):
  - Weaker scheduler (coordinator item; refinement e1495b60 on
    `goal/konclude-refine`): **fails** — `kportNW_not_acc` (section 3,
    `KPortW.lean`), a machine-checked infinite run when ancestors may keep
    pending `≤` merges while a deeper node generates.
  - Nominal exactness, plan steps 1–5: **done** (`NOModel`, `KPortNE`,
    `KPortNEV`; section 3).  Deviations: `NBAnc` weakened to the a-path; a new
    validity condition `cb_par`/`GoodN` (no c-path-only blocking by the parent,
    needed for `¬∃R.Self`); B4/B3a over `ONbr` as in `KTestN`.
  - Disjoint data properties with value counts: **done** (`DCountDisj`,
    section 3).  Deviation from the plan below: per-role caps with the sum
    `dMax` (at most `qBound`, and at most the Rust's fixed bound) instead of
    `|S.dr| · qMax`, after the coordinator's note on the Rust fix; the
    super-role is a hypothesis on the input (`SupD`) rather than a change of
    the translation.  Earlier plan, kept for reference:  Design worked out from `DCount.lean`
    (`CCtx.dI` gives role `n` from `o` the first `mc o n P` values of the one
    list `vl P`, so different roles share values, which disjointness forbids):
    1. Translation: a fresh data super-role `u` above every data role
       (`n ⊑ u`), and the count axioms on `u` as well (`⊤ ⊑ ≤k u.c`, in
       `cAx`), so a model of the translation has at most `k` data successors
       of a finite type over all roles together (the missing constraint behind
       `d17`).  Soundness: `u` is interpreted as the union of the data roles.
    2. Construction (`CCtxD`): for each object `o` and type `P` one joint list
       `W o P` = the deduplicated concatenation over `n ∈ S.dr` of `WL o n P`
       (each capped at `cap P`); value `i` of `vl P` stands for the `i`-th
       element of `W o P`; role `n` relates `o` to value `i` iff `J.role n o
       (W o P)[i]`.  Hierarchy holds because `J` satisfies it element-wise;
       disjointness because `J` does and the value map is injective per
       `(o, P)` and types separate values (`norm_eq`).
    3. Realizability: `|vl P| ≥ |S.dr| · M` for uncapped types (the sum over
       roles, not the maximum; with `M = qMax`), and for capped types the
       `u`-count axiom bounds `|W o P|` by `k ≤ |vl P|`.
    4. `toD`/`fromD` with the statements of `DCount` (the `n`-successors in
       `W o P` number at least `min (mc o n P) …` because `WL o n P ⊆ W o P`),
       then `truth`, `model`, `dElimC_iff` and exactness with disjointness as
       in `DTypeDisj` (`ddata_disj_exact`), witness with two disjoint data
       roles and `xsd:boolean`.

* Ninth pass (2026-11-28):
  - Port scheduler guard (coordinator item from the refinement agent,
    `docs/KONCLUDE-RUST-REFINEMENT.md` on `goal/konclude-refine` 0341729f):
    **done for SHIQ** (termination and exactness, `KPStep.gen` with quiet
    ancestors only) **and for the nominal port search** (termination and
    soundness; exactness open, see below).  Remaining obligation on the Rust:
    when a node generates, its proper ancestors have no applicable `∀`,
    transitive `∀`, choose, `≤` or generating rule, and the state has no clash.
  - Nominals in the priority search, steps (i)–(iii) of the plan: **done**
    (`KPortN`).  Deviation from the plan: `ktest_of_pw` needs B3a/B4 over all
    neighbours of the blocker except its parent (lateral nominals and the loop
    included), not only tree children, since `Req` at a blockable node counts
    lateral nominal neighbours; and the restricted search had to drop its
    indirect-blocking condition on non-generating rules (`NS.Act`).
  - Step (iv), the model at final states (optimized subset blocking with
    nominals): **not started** (context budget).  Plan unchanged: unravel as
    `QOpt` does, over `NModel`'s domain: nominal nodes and their lateral edges
    kept, a-path-blocked tree nodes replaced by their blocker (the copy of the
    blocker under the blocked node's parent has that parent and the blocker's
    `ONbr` neighbours, which is what B3a/B4 count), c-path-blocked nodes
    folded as in `QOpt`.  Then exact consistency, subsumption and
    classification against OWL follow from `owl_bport_exact_of_model` with
    `P = KPI`.
  - Follow-up request (after the first ninth-pass report): nominal exactness,
    then disjoint data with counts.  Not started in this session (context
    budget); file-level plan for the next pass, from the declarations of
    `QOpt.lean` (SHIQ, subset blocking) and `NModel.lean` (nominals, pairwise):
    1. `NOFinal T G cb` on `NGraph`: `NFinal`'s nominal fields (`ind_node`,
       `lat_tree`, `root_out`, the NN/`≤`-at-nominal saturation used by
       `n_atMost`) plus `OFinal`'s blocking fields with `KTestN` in place of
       `KTest` (`rep` an alive, unblocked, length-≥2 node; `cb` the c-path
       nodes).
    2. `NOPath`: `NPath`'s nominal roots `[(o, o)]` and lateral jumps to
       nominals, plus `OPath`'s steps (a tree child; an a-blocked child jumps to
       its blocker; a c-blocked child folds).  `NODom := {p // NOPath G cb p}`;
       edges `NOE` = `OE` (tree, folded) ∪ `NE`'s lateral and loop edges.
    3. Port `QOpt`'s satisfaction lemmas one by one (`o_all`, `o_allTrans`,
       `o_domain`, `o_parent`, `o_children`, `o_atLeast`, `o_atMost`), adding
       the lateral and loop cases from `NModel` (`graph_img`, `n_atLeast`,
       `n_atMost`, `lat_not_parent`); B3a/B4 now count `ONbr` (lateral
       nominals included), which is exactly the neighbour set of the
       blocker's copy under the blocked node's parent.  Then `notab : QTab`
       and `nomodel_of_final` as `opt_model`/`nmodel_of_final`.
    4. `kportN_final`: a final clash-free `KPStepN` state with `NInv` gives
       `NOFinal (S.toNG …)` with `B`'s blockers (as `KAny.bfinal_of_final`;
       needs a validity hypothesis like `BValid` for anywhere blockers, and
       the shallowest-generating-node argument of `pcomplete_of_final`).
    5. `owl_bport_exact_of_model` with `P = KPI` gives exact consistency,
       then subsumption/classification as in `NRExact`.
  - Disjoint data properties with value counts: **not started** (context
    budget).  Finding while reading `DCount`: the witness lists `WL x n P` are
    per data role and capped at `cap P = min |vl P| M`; a single list per
    object and type across roles (through `u`) needs the cap to cover the sum
    over roles, not the maximum, so the value requirement of uncapped types
    grows with the number of roles (as in `d17`); the `truth` proof for `≥n`
    must keep at least `n` witnesses of each role inside the joint list.

* Eighth pass (2026-11-28), the coordinator's follow-up items:
  - (1) Non-termination of the test-only search without priorities:
    **done** (`kNext_not_acc`, section 3).
  - (2) Termination and exactness under the port's strategy: **done for
    SHIQ, with ancestor and with anywhere candidates** (`kprio_subsumption_owl`;
    `pa_subsumption_owl` for every direct blocking `B` with `BAnc` and
    `BValid`; no model hypothesis).  The port's obligations are now exactly
    `BAnc` (its candidate bucket contains every ancestor passing `KTest`),
    `BValid` (its blockers are valid and pass `KTest`; the root is never
    blocked) and the guards of `KPStep.gen` (generating rules last, ancestors
    first); the flag map below checks the first two in the Rust.  Open:
    nominals — `KPStep` is on the SHIQ state `QS`; the same guards on
    `NS`/`RStep` need the key lemma (`ktest_of_pw`) for `NS` labels and the
    nominal rules (NN, `≤` at nominals, merges into nominals) in the
    non-generating group, and a model construction for optimized *subset*
    blocking with nominals (`NFinal` covers only pairwise-equal
    representatives).
  - Plan for nominals in the priority search (requested after the eighth
    pass; not started, context budget), with what the code shows:
    (i) `KTest` is defined on `QGraph` (tree edges only); the nominal state
    `NS` also has lateral edges (`lat`) and loops, and `NS.Nbr` reads them,
    so a test `KTestN` on `NS` is needed whose B2/B3/B5 range over `NS.Nbr`
    of the parent and B3a/B4 over tree children of the blocker (lateral
    neighbours of a blockable node only arise through nominal merges, which
    the guard puts in the non-generating group);
    (ii) `NS.BlockedBy` requires `2 ≤ w.length` (individual positions are
    not blockable): keep that in `KBlockedByN`;
    (iii) non-generating group = `RStep.base` without its generating
    constructors, `RStep.merge`, `RStep.nom`, `RStep.ni` (all with
    `¬ BInd`); generating = `NStep.gen` with the three guards; then
    `ktest_of_pw` carries over with `NS.Nbr` in place of `QS.Nbr` and gives
    `KPStepN ⊆ RStep`, so termination comes from `rnextC_acc_init`;
    (iv) completeness: a final state is not `RComplete` when the port blocks
    by subset, so a model needs an `OFinal`-style unravelling for `NS`
    (nominal nodes and lateral edges kept, a-blocked tree nodes jump to their
    blocker, c-blocked ones fold), i.e. `QOpt` redone over `NModel`'s
    domain; this is the largest piece.
  - Plan for disjoint data with value counts (unchanged, not started): one
    witness list per object and type over all data roles together (data top
    role `u`, every data role below it, `⊤ ⊑ ≤k u.c` per count axiom), a new
    `truth` case for `≤n p.c` through `u`, and `dI_disj` for the injective
    values.
  - (3) Blocking flags of the port (`u19.rs`
    `detect_individual_node_blocked_status`, `u20.rs`
    `get_anywhere_blocking_individual_node_linked_canidate_hashed`, `u18.rs`,
    `u35.rs`), each condition against the model (`PortSound` asks: every port
    rule application is an `RStep`, i.e. the port blocks at least what
    pairwise ancestor blocking blocks; `KPStep` asks: the port blocks at least
    what ancestor `KTest` blocks, and generating rules run under the guards):
    | condition in the Rust | result |
    |---|---|
    | blocked status recomputed only when a retest flag is set (`PRF_BLOCKINGRETESTDUE*`), else the cached status is returned | pass, given the triggers: a label change of a non-nominal node sets `DIRECTMODIFIED` on it and `ANCESTORMODIFIED` on its successors (`u35.rs` ~640), a blocker's change sets `BLOCKERMODIFIED` on the nodes it blocks (`u20.rs` ~990), loss of an indirect blocker sets `INDIRECTBLOCKERLOSS` (`u20.rs` ~950). Not found: a trigger when the blocker's *children* change (merge or prune below the blocker) although `KB3a`/`KB4` read them — open, possible stale block |
    | previously indirectly blocked and no `INDIRECTBLOCKERLOSS`: stays blocked | pass (indirect blocking holds while the ancestor's direct block holds; its loss sets the flag) |
    | walk tests the node and its ancestors while they carry a retest flag, are blockable, not concrete-data nodes, not `PRF_INVALIDBLOCKINGORCACHING` | pass: nominal and ABox nodes are not blockable (also in `NS`), data nodes have no successors |
    | blocker search: only the linked-candidate hash (`conf_anywhere_blocking_linked_candidate_hash_search`; ancestor search off) | **fails `PortSound` as stated** (counterexample `b1`: the third node of the `∃Q.C` chain is pairwise-blocked by an ancestor, but `KTest` fails on that unfinished state, so the port does not block it and applies rules there); **passes `KPStep`'s requirement** when every ancestor with a superset label is in the bucket searched: a non-nominal node is registered under every core concept added to its label (`u20.rs` `add_blocking_core_concept`, needs `conf_save_core_blocking_concepts_candidates`), the test node searches the bucket of one of its own core concepts, and a node without core concepts falls back to the initialization-concept hash. Not checked: that `add_blocking_core_concept` runs for every label addition |
    | candidate rejected if it is the node itself, the last tested blocker (already retested by `continue_individual_node_block`), a descendant of the node, nominal, or blocked | pass (these are `OFinal.rep_node` and acyclicity; descendants would not give a model) |
    | test: label size, initialization concept, then `is_label_concept_optimized_blocking` (`KTest`), then the propagation-binding check | pass for SHIQ (B1 implies the first two; the binding check only blocks less) |
    | `opt_det_exp_preporcessing`: plain subset test and `PRF_PROCESSINGBLOCKED` | pass: dead in production (initialised `false`, only ever set `false`, `u02.rs` ~3470; `true` only in `selftest.rs`) |
    | saturation caching (`PRF_SATURATIONBLOCKINGCACHED` and `PRF_SATURATIONSUCCESSORCREATIONBLOCKINGCACHED`): blocker search skipped, node reported not blocked | not modelled: successor creation is suppressed by the saturation cache instead of blocking; outside `PortSound` and `KPStep` |
    | priorities: generating rules after all non-generating rules, ancestors before descendants | not checked against the scheduler (`u02.rs` queues); this is the guard `KPStep.gen` assumes |
  - (4) Disjoint data properties with finite ranges and literals: not
    started in this pass (context budget).  Obstacle found: `DCount`'s
    construction picks the values of each data role separately (`WL x n P`,
    per role `n`), so two disjoint roles may share a value; the fix needs one
    witness list per object and type over all data roles together (the data
    top role `u`: `⊤ ⊑ ≤k u.c` per count axiom, every data role below `u`),
    and a new `truth` proof for `≤n p.c` read through `u`.

* Seventh pass (2026-11-28), the three requested gaps:
  - (1) Role disjointness: **done** for every role axiom the bridge admits
    (section 3: disjoint object and data properties, asymmetry as `(R, R⁻)`,
    irreflexivity and reflexivity as `Self` GCIs; with and without regular
    chains).  Open: disjoint data properties *together with* finite ranges or
    literals (count axioms) — needs an injective value construction with a
    global count over a data top role; and the bridge's value requirement for
    disjoint data properties is too small (counterexample `d17`, section 7),
    so the refinement claim "the cells meet `DType`'s `qBound`" is **false**
    for the current port.  Refinement obligations: the port's link and merge
    checks clash exactly on `NS.DClash` states (the port checks the role sets
    of single links and merges, `DClash` reads `Nbr`, the union over the tree,
    lateral and loop edges between the two nodes; they coincide because a
    lateral edge never doubles a tree edge, `NFinal.lat_tree`); disjoint
    roles are simple and reached by no chain (OWL's restriction; the bridge
    does not check it, the frontend's regularity check should).
  - (2) Blocking: **not covered by the ancestor-based proof, with the
    obligations stated** (`RPort`).  Facts from the Rust: the bridge enables
    only the anywhere *linked-candidate-hash* blocker search
    (`bridge.rs` ~9090: `conf_anywhere_blocking_linked_candidate_hash_search`;
    `conf_ancestor_blocking_search` stays false, `u31.rs` defaults); the test
    is Konclude's optimized subset test (`KTest`, B1–B5), not pairwise
    equality.  So the port does not "always also find an ancestor blocker":
    (i) the hash holds only candidates registered for core concepts, and
    (ii) even an ancestor that pairwise-blocks may fail `KTest` on an
    unfinished state.  Paper argument for (ii), not machine-checked: TBox
    `C ⊑ ≥2 R.C ⊓ ∃Q.C`, `Q ⊑ R` (`tests/konclude-ht-blocking/b1.ofn`), with
    the strategy "fire `∃Q.C` at every new node, never `≥2 R.C`": along the
    `Q`-chain every node has the label `{C, ≥2R.C, ∃Q.C}` (plus the TOP rule),
    pairwise blocking blocks the third node, but `KTest y w` fails for every
    ancestor `w`: the c-path fails at `KB5` (the predecessor `x` has `≥2 R.C`
    and `y` is an `R`-neighbour with `C`, not `¬C`), the a-path at `KB4` (`w`
    has one `R`-child with `C`, not two, and `y`'s edge `Q⁻` is not below
    `R`).  So a search that blocks *only* by Konclude's test has an infinite
    run under some strategy; termination of the test-only search depends on
    the strategy.  The port fires `≥` (priority 5) before `∃` (4) at a node,
    which avoids this run (`b1` answers at once); a proof for the port's
    priorities (every generating rule of an ancestor fired before a
    descendant is tested) is open.  What is proved instead: any search whose
    steps are `RStep`s terminates, is sound, and is exact given models at its
    final states (`bport_acc`, `owl_bport_exact_of_model`).  Refinement
    obligations O-B1/O-B2/O-B3: (O-B1) wherever the port applies a rule at a
    node, pairwise ancestor blocking does not block that node (the port blocks
    at least as much; with (ii) this needs the port's priorities, not only its
    test); (O-B2) every other port rule is an `RStep` (merge targets, NI
    partners, `≤` at nominals: section 6, fourth pass); (O-B3) at a port-final
    clash-free state the port's blockers give a model: for SHIQ `opt_model`
    covers B1–B5 with anywhere blockers on finished graphs; with nominals
    `NFinal` allows any pairwise-equal representative (`rep_node`,
    `pairwise` have no ancestor condition), but optimized *subset* blocking
    with nominals is not covered.
  - (3) Value-count mismatch: **cannot change an answer, and the weaker
    hypothesis suffices**.  The "2 values per cell" of
    `cell_literals_and_requirement` is not the guarantee that matters: the
    frontend gives every finite range an exact cover (count axioms, `DCount`'s
    capped types) when its size is at most the cover cap (at least 8) or at
    most the literals inside it plus the forced count `B`
    (`literal_profiles::data_count_bound`: `n` for a positive `≥n`, `n + 1`
    for a negative `≤n`, on data roles; `datatypes::exhaustible_ranges`,
    `frontend/mod.rs` ~2230), and drops the input otherwise; so every
    uncovered range has more than `B` free values, small two-value cells are
    covered (probes `d10`–`d15`: two-value intersections, differences and
    IEEE cells, all right on the bridge and the default route).  `DCountPol`
    proves that `qForce` (= `B`, at least 1) values per uncapped type suffice
    (`ddataC_exactP`), where `DCount` asked for `qMax` (which counts every
    `≤n` as `n + 1`).  Refinement obligation: the bridge's cells are the
    types of `axD` (every admissible combination of the bridge's atoms is a
    cell the frontend's exhaustion check sees).
  - Next steps requested by the coordinator (2026-11-28, after the seventh
    pass), not started (context budget), in order, with the plan:
    (a) a machine-checked non-termination witness for the priority-free
    test-only search: define `KStep` = the `rule` and `gen` constructors of
    `QStep` with `¬ KInd` (an ancestor blocked by `KTest` only) in place of
    `¬ Ind`; define the run by recursion (`S₀` the root with `C`,
    `Sₙ₊₁` = `gen` of `∃Q.C` at the deepest node, then two `rule` steps adding
    `≥2 R.C`, `∃Q.C`); invariants by induction (alive = the chain, labels
    `{C, ≥2R.C, ∃Q.C}`, `erole = {Q}`, one child per node); `KB5` fails at the
    predecessor, `KB4` at every ancestor (one `R`-child; `SubRole [Q ⊑ R] Q⁻ R`
    is false); conclude `¬ Acc` as in `NLoop`.  Then termination and
    exactness under the port's priorities (all generating rules of a node
    before any rule at its children; `≥` before `∃`) for the test-only
    search with anywhere blockers.
    (b) disjoint data properties with count axioms: `DCtx`-style injective
    values on the kept successors, a data top role `u` with every data role
    below it and `⊤ ⊑ ≤k u.c` per count axiom (sound: at most `k` values
    satisfy `c`; complete: the kept successors of one type are at most `k`).
    (c) the map from the port's blocking flags (`PRF_DIRECTBLOCKED`,
    `PRF_INDIRECTBLOCKED`, `PRF_PROCESSINGBLOCKED`, retest flags in
    `completion/u19.rs` `detect_individual_node_blocked_status`) to
    `PortSound`.
  - Not done in this pass: the port's priorities as a termination argument
    for the test-only search; disjoint data properties with count axioms; a
    formal map from the port's blocking flags to `PortSound`.

* Status after the fourth pass (2026-11-28):
  - (1) Role chains: done for the restricted search, but **not** with a new
    `XC` constructor.  Reason: an automaton state has no OWL class
    expression, so a constructor `allq` would break `xofOWL_sat` (the exact
    OWL translation every OWL theorem uses) and need a side condition in
    every OWL statement; and Konclude itself represents states as fresh
    concepts (`CCAQAND` with `CCAQALL` operands).  With fresh atoms the
    states are in the closure, the propagation is the existing terminology
    and `∀` rules of both search relations, and termination and exactness
    come from `NRExact` (`owl_rchain_exact`, `owl_rchain_classify`).
    `ctab_model` (word states) is not used: it covers only non-recursive
    chains.  Refinement obligations: the port's automata
    (`role_chain_automata.rs`) satisfy `RegAut` for the roles it rewrites,
    every role it leaves on the plain `∀` rule is reached by no chain, and
    its trigger/state/transition concepts are absorbed so that they behave
    as the four axiom shapes of `entryG`.  Not checked against the port:
    whether the port rewrites `∃R.C`/`≥` over complex roles (OWL forbids `≥`
    there) and whether it builds the inverse automata line by line; seven
    probes with recursive, inverse, hierarchy and transitive chains gave the
    right taxonomy (section 7).
  - (2) Model reuse and told subsumers: done (`NReuse`, `RChainKP`).  The
    reuse is stated for any sound refutation set, so Konclude's cache of
    pseudo-models is covered as long as each cached model comes from a
    complete clash-free state of some subject test (refinement obligation).
    Told subsumers are the closure of `a ⊑ … ⊓ b ⊓ …`; the port's told
    pre-pass must stay within that set (the proof of `rkanswer_exact` uses
    only `told_sound`, so widening `Told` to any entailed relation is a
    one-line change).
  - (3) Datatypes: done for the atomic fragment with value counts per
    type, finite ranges and literals, against OWL over a fixed datatype map
    (`DCount`, `DCountOWL`, section 3; fifth pass, 2026-11-28).  Open:
    disjoint data properties (needs role disjointness in the object
    language), and the refinement claims of section 7 (the gate admits only
    `DFrag` shapes; the port's cell certificates establish `DMapOK` with
    `qMax`).  The plan the first version followed: a
    two-sorted source (data properties, atomic data ranges = the bridge's
    `__dt__` concepts from the exact atomic map) translated to the object
    language: data properties become roles into elements marked by a fresh
    atom `Dat` (`Dat ⊑ ∀R.⊥` for every object role and its inverse, data
    roles' range `Dat`, `¬Dat` on every individual), each atomic range an
    atom, plus the datatype theory `ax_D` of the ranges used (inclusions,
    disjointness, empty ranges: what `datatype_effects_covered_by_unit_bottom`
    and the atomic map record).  Soundness of the translation is direct (a
    two-sorted model is a one-sorted one on `Domain ⊕ Val`).  Completeness
    needs, for every complete type of the atoms consistent with `ax_D`, at
    least `M` values (`M` = sum of the numbers of the data cardinalities),
    and a value assignment injective on the data successors of each
    element; an arbitrary model of the translation does not give that (a
    data element may be shared), so the completeness half should be proved
    on the model the search builds (`nmodel_of_complete`: data elements are
    tree nodes with one parent) or with `Dat ⊑ ≤1 R⁻.⊤` per data role.
    Literals (`DataHasValue`, data assertions) are nominal-like and fixed
    in the value space; first version without them.  Then OWL: a data part
    of `XC.toOWL` (`dataSome`, `dataAll`, `dataMin`, `dataMax` over
    `DataRange.datatype`) and a link to `OWL.Interp.dprop`/`drExt` for a
    datatype map whose atoms satisfy `ax_D` and the size condition.

* SHIQ: soundness, termination, dichotomy and the exact decision are proved
  for pairwise ancestor blocking (`QDecide`). Absorption
  (`xabsorb`) and the known-subsumer shortcut are done (`QAbsorb`).
  Konclude's optimized blocking B1–B5 with anywhere blockers is proved to
  suffice for model construction on finished graphs (`opt_model`). The SHIQ search
  blocks with Konclude's test (or pairwise) and keeps termination, dichotomy
  and the exact decision (`QS.BlockedBy`, `ofinal_of_complete`). Still open
  here: blockers outside the ancestors (the search uses ancestor blockers;
  `opt_model` itself allows any blocker), and a search that blocks *only* by
  Konclude's test. A test-only search would need that Konclude's test
  accepts on every long branch at the time the branch grows (the test reads
  successors and reapply queues of the blocker); pairwise implies the a-path
  only on finished graphs (`QFinal.toOFinal`, `pw_apath`), so adding the
  pairwise disjunct is what makes termination hold. Refinement obligation:
  the port's blocking decision, re-tested on change, coincides with
  `QS.BlockedBy` on the states where rules are applied.
* Status of the goal list (2026-11-28, third pass):
  - SHOIQ + Self: search built and sound (`NSearch`); every complete
    clash-free reachable state gives a model (`NDecide`, `NInvStep`); the
    fragment condition discharges the closure conditions (`NFrag`); the
    requirement invariant is proved (`NReq`).  The strategy-free relation
    does not terminate (`NLoop`), so the termination theorem has to be for
    the clash-free relation `NNextC S S' := ¬ S.Clash ∧ NNext S S'` (or a
    fairer one).  Open, in order:
    (a) termination of `NNextC`.  Done except for the nominal bound
    (`NTerm`): every clash-free run that creates at most `B` nominal
    positions is finite under every strategy (`nnextB_acc`), and the search
    terminates wherever the reachable states stay within such a bound
    (`nnextC_acc_of_bound`); without number restrictions the bound is the
    initial one and termination is unconditional (`nnextC_acc_noAtMost`).
    Open: the bound on the nominals the NN rule creates.  What is proved
    gives one half: the NN rule fires at most once per alive nominal and
    `≤` descriptor (its requirement survives and moves with merges,
    `NStep.nreq_keep`, `NStep.nreq_moves`), each firing creates at most
    `n` nominals, so the count is bounded once nominal *levels* (initial
    nominals level 0, NN nominals one above their creator; computable from
    `nnPos`, which encodes the creator) are bounded.  The level bound is
    Horrocks–Sattler's argument and needs their priorities: a blockable
    lateral neighbour of a level-ℓ nominal sits at depth ≤ D − ℓ, which a
    merge of a deep blockable neighbour of a *lower*-level nominal into a
    higher-level one would break; their priorities (nominal rule, NN rule
    and `≤` at nominals before generating rules) are what excludes this.
    Not done: the restricted relation and the level invariant.  Port check
    (2026-11-28): the port does **not** follow these priorities (section 7),
    so a proof for HS priorities would not cover the port's strategy.
    Coordinator decision (2026-11-28, later): prove termination for the
    port's own strategy, not HS's.  Done (2026-11-28, `NLazy`), except the
    bound.  Coordinator decision (2026-11-28, after the search): the port
    is being changed (branch `goal/konclude-port-fixes`) to run the NN step
    before the generating rules of the same node and to convert at most
    once per (nominal, `≤` restriction); the next proof step is
    termination for that changed strategy (HS level argument), which then
    discharges `Acc` in `owl_port_exact` and the subsumption and
    classification theorems.  Started (2026-11-28, `NStrat`): the
    restricted relation `RStep` is defined and has everything except the
    bound (section 3).  Why this form and not the literal "convert at most
    once per (nominal, `≤`)": after that one conversion a later blockable
    candidate of `x` with `c` is neither converted nor merged (the `≤` merge
    needs `n + 1` neighbours), so a finished state can keep a blockable
    lateral `r`-neighbour of a nominal with `≤n r.c`, which `NComplete` (and
    the model construction) excludes; the unravelled model can then give
    `x` too many `r`-neighbours.  The fix that keeps completeness is to
    merge later candidates into the nominals already made for `(x, ≤)` or
    to make a new one unequal to them (`RStep.ni`); then more than `n`
    conversions at `(x, ≤)` clash.  Why the level restrictions: Horrocks–
    Sattler's bound (their termination proof, property 6) uses that a
    blockable node lateral to a level-`ℓ` nominal has depth at most
    `λ − ℓ`; a `≤` merge at `x` of a lateral candidate into an arbitrary
    nominal neighbour `z` of `x` (allowed by the unrestricted port) breaks
    this when `z` has a high level, and a nominal merged into one of higher
    level carries its blockable lateral neighbours up.  HS define the level
    as graph distance to a nominal of the input, which avoids the first
    problem but makes their counting argument (positions created at a level
    vs. positions that later drop to it) informal; levels read off canonical
    positions avoid that.
    Done (2026-11-28, `NLevel`): the bound and termination for the
    restricted relation.  The invariant is the planned one with two
    changes: the per-(nominal, `≤`) count is bounded through
    `LInv.cnt_le` (a list of that many pairwise-unequal nominal
    neighbours, so more than `n` clash) and kept as `cntB ≤ N + 1` so it
    survives the nominal's death; and the invariant is proved only for
    clash-free reachable states (a nominal-rule merge of two listed,
    known-unequal nominals ends in a clash), the clash states being one
    step past a clash-free one (`RStep.nomC_le`).  Counting is by
    cardinality per level, not by a fixed position set (the index `i` of
    `niPos x k i` is any fresh one).  The plan's (L1)–(L4) are
    `shape`/`lvl`, `latD`, `indL`, `lists`/`cntB`.  So `Acc` in
    `owl_rport_exact` and in the subsumption and classification theorems is
    discharged (`NRExact`).  The generating-rule priority (NN before
    generating rules at the same node) is not needed; the merge
    restrictions of `RStep` are.  Refinement obligation for the port
    change: the port's NI step, `≤` merges and nominal merges satisfy the
    side conditions of `RStep` (level of merge targets, NI partners of
    level `≤ level x + 1`, new nominals unequal to all of them, no `≤`
    merge of a lateral candidate at a nominal).
    - Model: done as a separate relation `PStep` (`NStep` without the HS
      NN rule, plus `lazyNN`; a conversion is `NS.convert`: `mkN` of one
      fresh nominal, then `merge` of the candidate into it), so no `cases`
      on `NStep` changed.  Soundness, invariant, finished states,
      dichotomy, exactness given termination, budgeted termination, and
      unconditional exactness without `≤` are proved (section 3).  One
      conversion per step; the port's all-candidates step is a sequence.
    - Strategy: done abstractly (`PStrategy`): any choice of a whole rule
      instance wherever a rule applies; per-node priorities are one.  It
      inherits termination and the dichotomy.  The port's concrete
      priority function is not modelled (it restricts, it never enables).
    - The bound (open, now with evidence that it may fail): every
      clash-free conversion adds one created nominal position, every other
      step lowers the `NTerm` measure (`PStep.measure`), so termination of
      the port relation is exactly a bound on conversions along runs
      (`pnextC_acc_of_bound`).  The obstacle is as before: a conversion
      removes a blockable node at depth `d ≥ 2` and adds a nominal whose
      requirements the pruned subtree had met, so the new nominal regrows a
      tree, which may feed new candidates (to `x` or to the new nominal);
      a merge of the new nominal into an existing one prunes that tree
      again.  The random search (section 7) found inputs on which the port
      converts 900–20 000 candidates in 30–60 s without finishing, one of
      them (`nn-budget-0320`) finishing at once with the NN step off.  So
      termination under the port's own order is not to be expected without
      a change; what HS's argument needs and the port lacks is (i) the NN
      step (and `≤` at nominals) before the generating rules of the same
      node, and (ii) a conversion at most once per nominal and `≤`
      descriptor (HS guess `m ≤ n` new nominals once and add `≤m R.C`; the
      lazy step converts again for every new candidate).  Restriction for
      which termination is proved: runs within a nominal budget
      (`pnextB_acc`) and inputs without `≤` (`pnextC_acc_noAtMost`).
      Next proof step if wanted: HS's level invariant for the relation
      with HS's NN rule and priorities (the existing `NStep.nn`), which
      would give termination for a port changed in (i) and (ii).
    (b) done for the restricted strategy (`owl_rport_exact_full`,
    `owl_r_subsumption_exact`); for the unrestricted `NNextC`/`PStep` still
    modulo (a): `n_decide`, `owl_frag_exact`, `n_unsat_exact`,
    `n_subsumption_exact`, `n_subsumption_exactA`, `owl_n_subsumption_exact`
    assume `Acc` of `NNextC` at the initial state; discharged without number
    restrictions (`owl_frag_exact_noCount`, `n_subsumption_exact_noCount`,
    `owl_n_subsumption_exact_noCount`).
    (c) done (`NFrag`).
    (d) classification over the SHOIQ search: done without number
    restrictions (`owl_n_classify_noCount`, per pair of names, against OWL,
    with respect to TBox and ABox); with number restrictions done for the
    restricted strategy (`owl_r_classify`).  KP-set layer over the
    restricted nominal search done (`NRKPSet`: `ranswer_exact`,
    `ranswer_exists`).  Not done: Konclude's known-subsumer propagation
    across subjects (reusing one subject's model for another's
    candidates) and the told-subsumer pre-pass over the nominal search.
  - Next steps requested (2026-11-28, coordinator), not started, in order:
    (1) role-chain search with automaton states as a concept constructor
    (SROIQ regular RIAs): add a constructor `allq (q : Nat) (c : XC)` for a
    state of the role automaton of the RIAs (Horrocks–Kutz–Sattler) next
    to or replacing `allw` (word states, `XSyntax`; 10 files match on
    `allw`), the `∀`-propagation rule over automaton transitions in
    `NStep`/`RStep`, closure entries for all states (finite, so `nDepth`
    and `NTerm`'s measure still bound everything), and the model link via
    `ctab_model` (`QChain`); then the `NRExact` theorems with `O.chains ≠
    []` for regular hierarchies;  (2) Konclude's model reuse across
    classes (a complete open state of subject `A` refutes `A ⊑ B` for every
    `B` absent at its node, the `subject_open_model` read-off, applied
    across subjects) and the told-subsumer pre-pass over the nominal search
    (told subsumers are sound: each is an entailed subsumption);
    (3) datatypes.
  - Role chains: done at the tableau level — `ctab_model` (automaton
    states as words, roles as the least relation closed under hierarchy,
    transitivity and chains). Open: a search producing `CTab`s; with word
    states it terminates only for non-recursive regular chains, so the
    general case needs automaton states as a new concept constructor
    (Konclude's `CCAQALL` states), which touches every `XC` match.
  - Self: in the SHOIQ + Self search (`NSearch`: `Self` loops are
    neighbours; merging a node into its parent records the loop as
    `∃R.Self`); a SHIQ + Self input is the SHOIQ search without nominals.
    The SHIQ search `QS` itself still has no loops.
  - `CCEQ`: done — `lazy_model`, `cceq_refutes`; non-vacuity witness `cceq_nonvacuous` (host `A₀ ≡ A₁`, marker `A₂`). Hypotheses to check in
    the port (refinement): host atoms occur in no positive rule trigger
    except their own unfolding (`HostFree`), and the labels are closed
    under both unfoldings. Probes against the port (definitions by `∀`, `¬`
    and mixed conjunctions with the host on GCI left-hand sides) all gave
    the right taxonomy: the port puts such GCIs on TOP rather than
    triggering on the host.
  - Datatypes: not started. The gate (`exact_atomic_datatype_bridge_fragment`,
    `datatype_effects_covered_by_unit_bottom`, the blank-data-node witness
    search) is several hundred lines of case analysis; a proof needs a
    datatype extension of `XC` and of the semantics first.
* Anywhere blockers (see the seventh pass above for the port's actual configuration and `RPort`): `Fair.lean` covers any blocking status that blocks at
  least what optimized *ancestor* blocking blocks (an anywhere search finds
  the ancestor candidates too), but that the port's anywhere search always
  finds a blocker when an ancestor one exists, and that its non-ancestor
  blockers satisfy `FoldSpec`, are refinement obligations. That the port's
  queue order is fair in the sense of `FairNext` (no SOME while another
  rule is applicable anywhere in the unblocked part) is also an obligation;
  the port processes per node, so a proof must show its per-node priorities
  imply the global condition or replace it by a per-chain one.
* `CCEQ` partial-equivalence hosts and their candidate markers.
* The link to `OWL.Semantics` covers the SHI TBox axioms only; the
  normalisation from arbitrary OWL axioms (`equivalentClasses`, domain,
  range, inverse properties, ...) to source GCIs is the frontend's job and is
  not re-proved here.

## 7. Counterexamples

**Cached ABox edge at a new successor (2026-12-02, KM 1.9.0; found by the
justification-suite rerun, `fuzz-standard-fz4-m32_246`).**  Input
`engine/tests/fixtures/nominal_inverse_functional_self_loop_miss.ofn`
(5 logical axioms): `r` functional and inverse functional, `A ⊑ ∃r.{a}`,
`C ⊑ ∃r⁻.A ⊓ ∃r⁻.D`, `r(a, a)`. An instance x of C has r-predecessors y ∈ A
and z ∈ D; `r(y, a)` and functionality give x = a, then `r(a, a)` and inverse
functionality give y = z = a, so `C ⊑ A` and `C ⊑ D` (HermiT and
Konclude master agree; Konclude 0.7.0 does not finish in 60 s). KM 1.6.5 to
1.9.0 answered neither, with and without the saturation pre-pass.
Cause: class jobs start from the retained consistency base, where `a`'s edge
`r(a, a)` stays in the cached association and `a` carries the
neighbour-expansion block. The job for C merges its root into `a`, and `a`
then creates its r⁻-successor itself. The backend-synchronisation retest, whose
cardinality test adds a node's materialized links to its cached neighbours
and releases the block above an at-most bound, ran only for nodes marked
directly modified (new concepts, merges). The node's own new links did not
mark it, so `≤1 r⁻` at `a` saw the new successor and not the cached self-loop,
and the model of C stayed open without the merge. Fixed by scheduling the
retest after the node's own new links (∃, ≥, `Self`, nominal and new-nominal
links; `retest_native_nominal_after_new_links`, `u36.rs`); the block is
released only when a bound is at risk. Test
`new_successor_of_cached_nominal_meets_its_abox_self_loop`
(`engine/tests/benchmark_suite_regressions.rs`).

*Did the proof's model miss it?* No theorem is wrong. In `KPortN`/`NStep`
the ABox edges are edges of the graph from the initial state, and the
non-generating rules (`≤` merges among them) apply at every alive node, so
`≤1 r⁻` at `a` is applicable to `{a, y}` and a final clash-free state must
have merged them (`KPortNE.kportN_nofinal`). The port's backend cache, which
holds `a`'s edges outside the completion graph, is not modelled; the case
lies in refinement obligation 5 of section 5 (caches) and makes obligation 2
(completion) fail on the port's graph read without its cached edges. A
Rust-side check of obligation 2 that counts cached neighbours as edges would
have caught it; it is not implemented.

**Substituted trigger concept (2026-12-02, KM 1.9.0; found by the
2026-12-01 random-ontology suite, `scaled-alchi-250-1`).**  Input
`engine/tests/fixtures/el_transitive_range_miss.ofn` (13 axioms, EL plus a
transitive super-role): `C20 ⊑ C1 ⊑ ∃r3.C153`, `C153 ⊑ … ⊑ C137`,
`C137 ≡ C20 ⊓ ∃r8.C245`, `r3 ⊑ r7 ⊑ r8`, `r8` transitive, so
`C20 ⊑ C137`. KM 1.7.0, 1.8.0 and the release merge missed `C20 ⊑ C137` and
`C133 ⊑ C137` on every run of this file (the full 250-class ontology with
its axioms in another order: 1 of 40 runs). The unrelated `ObjectPropertyRange(r0 C8)` only moves the
input from the EL worker to the bridge (trigger-absorption source mode).
Cause: the saturation seed construction (`build_saturation_seeds_with_deadline`,
`bridge.rs`) put C20 in SUBSTITUTE mode, so C20 shared C1's saturation node.
Absorption gives `CCIMPL[C137, ¬X, ¬C20]` with `X` arriving by backward
propagation of `∀r8⁻` (transitive) from the C245 successor. `X` reaches the
shared C1 node, where C20 is absent, so the implication never fires; the
pre-pass then reported C20 sufficient with a row lacking C137 and the
KP-set took it without a probe. Konclude keeps every trigger operand of an
implication in COPY mode (`triggerImpHash`, `CTotallyPrecomputationThread.cpp`
2198-2219, filled by `addImplicationTrigger` in both triggered absorbers);
the port tested only whether the concept's own operands contained a
`CCIMPLTRIG`, a different set. Fixed by porting the set
(`implication_triggers`); test `saturation_trigger_operand_is_copied_not_substituted`
and `engine/tests/benchmark_suite_regressions.rs`.

*Did the proof's model miss it?* No theorem is wrong. `Saturation.lean`
gives each node its own seed and label and reads a subject's row only from a
node seeded with exactly that subject (`sufficient_row`, `hseed`); the
`SuffRegion.rule` condition would have required C137 in a node seeded with
C20. Node sharing between different seeds (SUBSTITUTE mode) is not part of
the model at all, so this optimisation sat entirely inside refinement
obligation 5 of section 5, which is stated and not proved. The gap is that
obligation, not an assumption of the Lean model. A Rust-side check of
obligation 5 for substituted nodes (the substituted subject's row must be
closed under the implications whose triggers it contains) would have caught
it; it is not implemented.

**Finite cells below the bound (2026-11-28, eleventh pass,
`tests/konclude-ht-datatypes/probes-e/e1.ofn`–`e16.ofn`, generator
`gen_e.py`, runner `run_e.py`, answers `results-e.jsonl`).**  The open probe
of section 3 (boolean and other enumerated finite cells, which the bridge
does not check against its value bound).  `km` built from
`goal/konclude-refine` at 376ac002 (working tree with two uncommitted
scheduler edits of that worktree, `completion/mod.rs`, `strategy.rs`), run
as `km classify --lines --route ht_bridge` and on the default route, compared
with HermiT 1.4.6 (consistency, unsatisfiable classes, subsumptions between
named classes; `Z ⊑ A` in every probe).  Inputs, all with pairwise disjoint
data properties: two booleans both forced to `"true"` by `DataHasValue`
(e1), by `∃p.{"true"}` (e2), by a one-value integer enumeration
`DataOneOf("1")` (e3), by the facet range `integer[1,1]` (e4); three
booleans with `∃` (e5) and with `≥1` (e6); control, two booleans with `∃`
(e7, satisfiable); mixed `∀p.{"true"}` with `∃p.Literal` on both roles (e8),
with boolean ranges and `∃q.{"true"}` (e9); subsumption `∃q.{"true"} ⊓
∃p.boolean ⊑ ∃p.{"false"}` (e10); three roles over `DataOneOf(1, 2)` (e11)
and over `integer[1,2]` (e12); `≥2 p.boolean ⊓ ∃q.boolean` (e13); ABox
with data assertions `p(a, "true")`, `q(a, "true")` (e14) and with `A(a)`
(e15); the definition `A ≡ hasValue(p, true) ⊓ hasValue(q, true)` (e16).
**Result: all 16 agree with HermiT on both routes** (the forced bridge route
answered every probe, `DROPPED 0`, no exit 3): `A`, `Z` unsatisfiable in
e1–e6, e8, e9, e11–e13, e16; e7 satisfiable with only `Z ⊑ A`; e10 `A ⊑ C`;
e14, e15 inconsistent.  No counterexample; the engine's disjointness clash
between value nodes together with the exact enumerated covers enforces the
joint count over the roles on these shapes, which is what the fresh
super-role `u` of `ddataC_disj_exact_fresh` does in the Lean model.  Not
shown: that this holds for every finite cell below the bound (only these
shapes were run), and the Rust refinement of the joint count itself.


**Disjoint data properties (2026-11-28, seventh pass,
`tests/konclude-ht-datatypes/d16.ofn`–`d18.ofn`).**  Ten pairwise disjoint
data properties `p0 … p9`, `A ⊑ ∀pᵢ.integer[1,9]` and a forced value on
each: `d16` with `A ⊑ ∃pᵢ.integer[1,9]`, `d17` with `Bᵢ ≡ ∀pᵢ.xsd:string`,
`A ⊑ ¬Bᵢ`.  `A` needs ten different values in a nine-value range, so `A` (and
`Z ⊑ A`) is unsatisfiable (HermiT 1.4.6: `A`, `Z` unsatisfiable).
`km classify` (this branch's release build, `konclude-ht-target`): on `d16`
the bridge defers (cell requirement `10 + 2 > 9`, right) but the default
route answers `A` satisfiable (**wrong**, `DROPPED 0`); on `d17` **both the
bridge (`--route ht_bridge`) and the default route answer `A` satisfiable
(wrong)**.  Cause on the bridge: the value requirement for disjoint data
properties (`cell_literals_and_requirement`, `successors`) counts `∀` as 0
and ignores polarity, so `¬∀pᵢ.string` (one witness each) adds nothing, the
requirement stays `0 + 2 ≤ 9`, and `integer[1,9]` (nine values, above the
cover cap 8, not exhaustible because the frontend's forced count `B` is 0
without number restrictions) gets no exact cover; the completion graph then
gives the ten data nodes no clash.  `DTypeDisj` shows what suffices:
`qBound` (every data quantifier occurrence, `∀` 1, `≤n` `n + 1`).  `d18`
(nine roles, satisfiable) is right everywhere.  Fix options (not applied, no
Rust edits in this pass): count `∀`/`¬∀` as 1 and `≤n` as `n + 1` in
`successors`, or include disjoint-data witnesses in `data_count_bound` so
the frontend covers such ranges.

**Random search for non-termination and wrong answers (2026-11-28,
`tests/konclude-ht-nn/`).**  `gen.py` generates small ontologies built to
trigger the port's NN step: nominals with `≤` over inverse roles whose
candidates are blockable nodes (chains and trees of blockable nodes that
point back to the nominal, regrowing below converted nodes), functional
and inverse-functional roles, `≥` forcing several candidates, two
nominals bounding each other's predecessors, NN nominals that need their
own NN step, mixed with random axioms (`≤`/`≥` with inverse roles,
nominals, unions, complements, role hierarchy, inverse properties; no
transitive roles, so every input is OWL 2 DL).  `run.py` runs each input
through `km classify --lines --route ht_bridge` (this branch's release
build, one thread, 60 s, NN trace on, counting NN firings and conversions)
and through HermiT 1.4.6 (OWL API 5.1.9, `oracle/Oracle.java`) and compares
consistency, unsatisfiable classes and named subsumptions.  `minimise.py`
drops axioms while the failure persists (`NN_CAUSED=1`: and the run with
the NN step off answers; `WRONG_SUB="A B"`: km answers without `A ⊑ B`
while HermiT entails it).

Inputs tried: 1500 (seed 1, mixed), 2000 (seed 2, `hard`: two or three
templates combined), plus batch 3 (seed 3, `hard`, see below).  In batches
1 and 2 (3500 inputs) the NN step fired on 1448 inputs and converted a
candidate on 804; 3394 answers agreed with HermiT, 1 differed, 58 were
encoder defers (the bridge does not take them), on 19 km answered and
HermiT timed out or failed; on 28 inputs km reached the 30 s probe budget
or the 60 s limit (exit 3 "no verdict", or timeout), 18 of them after
900 to 20 000 conversions, 10 with fewer than 20, and on 19 of the 28
HermiT answered within 60 s.  Found:

1. **Wrong answer (missing subsumption), also on the default route.**
   `found/wrong-1738-min-noinv.ofn` (5 axioms):
   `A ⊑ ∃s.{o}`, `{o} ⊑ ≤2 s⁻.A`, `≤2 s.⊤ ⊑ B`, `B ⊑ ∃s.{o}`,
   `∃s.⊤ ⊑ A`.  Every element has `≤ 2` `s`-successors (then `B`, so an
   `s`-successor) or `≥ 3` (so an `s`-successor): every element is in `A`,
   hence an `s`-predecessor of `o`, so there are at most two elements, so
   every element has `≤ 2` `s`-successors and is in `B`: `⊤ ⊑ A ⊓ B`.
   HermiT: `A ⊑ B`, `B ⊑ A`, and every declared class below both.
   `km classify` (route `ht_bridge` and the default route): only `B ⊑ A`,
   `C/D/E ⊑ A`; `A ⊑ B` is missing.  With `X ≡ A ⊓ ¬B` added
   (`found/wrong-1738-unsat-class.ofn`) km reports `X` satisfiable (HermiT:
   unsatisfiable).  As an ABox test (`(A ⊓ ¬B)(x)`,
   `found/right-1738-abox.ofn`) km correctly answers inconsistent, so the
   defect is in the class-test path (the test node is blockable), not in
   the clause encoding.  Unchanged with the NN step off, with saturation
   off, without the saturation cache, without deterministic subsumers.
   The NN step fires in this input (three conversions at `o`).  The Lean
   model says what a model construction needs here: no blockable lateral
   `s⁻`-neighbour of `o` with `A` may remain where `o` has `≤2 s⁻.A`
   (`pcomplete_ncomplete` / `no_lat_C`: complete states have none); a
   blocked copy of such a node would give `o` unboundedly many
   `s`-predecessors in `A`.  A port check of whether a blocked or the root
   test node escapes the NN step is the next step.  Original input:
   `found/wrong-1738.ofn`; `found/wrong-1738-min.ofn` is the same with
   `s ≡ r⁻`.
2. **Budget runs (no answer).**  `found/budget-1473-min.ofn` (3 axioms:
   `⊤ ⊑ ∃s.(≤2 s⁻)`, `(≤1 s⁻.C) ⊑ {p}`, `{p} ⊑ ≤1 s⁻.(≤2 t.B)`): HermiT
   answers at once (consistent, no subsumptions); km with route
   `ht_bridge` grows to 10.5 GB and gives up after 196 s at its saturation
   budget ("5 budget subjects without a model"), the same with the NN step
   off (so not the NN step); routes `auto`, `nominals`, `cb_plain1` and
   `ht_general` do not answer in 30–60 s either.
   `found/nn-budget-0320.ofn` (25 axioms): inconsistent by HermiT; km
   with the NN step converts about 10 000 candidates in 30 s and does not
   answer; with the NN step off it answers in 0.3 s but wrongly
   (`CONSISTENT 1`), so there the NN step is what keeps the answer sound and
   also what does not finish.  Minimised with `NN_CAUSED=1` to
   `found/nn-budget-0320-min.ofn` (6 axioms):
   `(≤1 t.{p}) ⊑ (≥2 t⁻.C) ⊔ B`, `B ⊑ ∃s.C`, `C ⊑ ∃s.{o}`,
   `{o} ⊑ ≤2 s⁻.C`, `C ⊑ ≤1 s⁻.B`, `(≤2 s⁻.A) ⊑ ∃r.(≤2 s)`.  HermiT:
   consistent, no subsumptions, at once.  km, route `ht_bridge`: 5436
   conversions after 5 s, 13 652 after 15 s, 27 254 after 30 s, no answer
   (1.6 GB); with the NN step off: correct answer in 0.06 s.  The
   conversions repeat on a few candidates (the largest count, 1148, on one
   node) and the new nominal identifiers stay below 90 distinct values, so
   this looks like the lazy step being redone across backtracking branches
   (no conversion is remembered: every new candidate is converted again),
   not like an unbounded number of alive nominals; it may be an
   exponential search rather than an infinite one.
3. **Wrong answer caused by the NN step (missing subsumptions).**  Batch 3
   (seed 3, `hard`, 2000 inputs, complete): NN step fired on 859, converted
   on 484; 1950 agreed with HermiT, 1 differed (this one), 2 encoder
   defers, 28 km answers where HermiT timed out or failed, 19 budget runs
   (HermiT answered 14 of them).
   `found/wrong-nn-3-1157-min.ofn` (11 axioms; original
   `found/wrong-nn-3-1157.ofn`): `A(o)`, `A ⊑ ∃s.A`, `A ⊑ ∃r.{o}`,
   `{o} ⊑ ≤3 r⁻.A`, `s` functional, `A ⊑ ∃s⁻.B`, `B ⊑ ∃s⁻.B`,
   `B ⊑ ∃t.{o}`, `{o} ⊑ ≤1 t⁻.B`, `E ⊑ ∃s.{q}`, `s ⊑ t`,
   `E ⊑ ∃r.C ⊓ B`.  Since `s ⊑ t`, every `B` is a `t`-predecessor of `o`
   and `o` has at most one, so there is one `B` element `b`; it has an
   `s`-predecessor in `B`, so `s(b, b)`; `o` has an `s`-predecessor in `B`,
   so `s(b, o)`; `s` is functional, so `b = o ∈ A`: `B ⊑ A`, `E ⊑ A`.
   HermiT: `A ⊑ B`, `B ⊑ A`, `E ⊑ A`, `E ⊑ B`.  km (route `ht_bridge` and
   the default route): `A ⊑ B`, `E ⊑ B` only.  With the NN step off
   (`KM_HT_NO_NN_RULE=1`) km gives HermiT's answer, so the lazy NN step
   makes the class test of `B` open wrongly (about ten conversions or
   nominal successors in the run).  In the model this would be an unsound
   open answer: a complete clash-free port state for `B ⊓ ¬A` cannot exist
   (`owl_p_consistent` would turn it into a model), so the port's state
   reported as a model is not complete in the sense of `PComplete` (a rule
   still applies) or the conversion does not keep the edges (the candidate's
   `s`/`t` edges must move to the new nominal, `NS.convert` = `mkN` then
   `merge`).  Port-side diagnosis not done.

**Role-chain probes (2026-11-28, fourth pass, `tests/konclude-ht-chains/`).**
Seven small inputs with regular chains, checked by hand: the recursive chain
`r ∘ s ⊑ r` with `A ⊑ ∀r.B` and the test classes `A ⊓ ∃r.∃s.¬B` (and
three `s` steps), through inverses (`C ⊑ ∀r⁻.D`, `C ⊓ ∃s⁻.∃r⁻.¬D`), a
subsumption read through the chain (`E ≡ ∃r⁻.A`, `F ≡ ∃s⁻.E`: `E ⊑ B`,
`F ⊑ B`, `F ⊑ E`), a chain below a hierarchy (`r ∘ s ⊑ t`, `t ⊑ u`), the
left-recursive `r ∘ s ⊑ s`, and a chain with a transitive `s`, plus one
non-entailment (`A ⊓ ∃s.∃r.¬B` satisfiable).  `km classify --lines`
(this branch's release build; routes `ht_bridge` and default) gave the
expected answer on all seven, at once.  No counterexample for the chain
part; the automaton conditions of `RegAut` were not checked against
`role_chain_automata.rs` line by line.

**Datatype gate and finite ranges (2026-11-28, fifth pass,
`tests/konclude-ht-datatypes/`).**  Reading `exact_atomic_datatype_bridge_fragment`
(`bridge.rs`): the gate admits the families `finite` and `boolean`
(it defers only data-property *probes* on roles with a finite range), and it
admits literal value concepts (`__dt__val__…`, families `double`,
`decimal`, `anyURI`, …).  So the gate is **wider than `DType`**: finite ranges
below `qBound` and literals reach the bridge, and `ddata_exact` does not cover
them (its `hreal` fails for `xsd:boolean` with `≥3`).  This is a gap in the
proof, not a wrong answer: on four probes the bridge and the default route
gave the right taxonomy (`A ⊑ ≥3 p.xsd:boolean`: `A` unsatisfiable;
`≥2 p` with `∀p.{true}` and range boolean: unsatisfiable;
`≥2 p.xsd:integer ⊓ ≥3 p.xsd:boolean`: unsatisfiable; the bridge defers the
unqualified `≥3 p` with a boolean range).  To close the gap the Lean
datatype theory needs value counts per type (`axD` plus a size function,
the port's value-count cells) instead of the uniform lower bound.

**Port checks requested (2026-11-28, fifth pass).**
(a) Datatype gate admits only the proved shape: **failed** against `DType`
(finite ranges, literals); see the sixth pass below.  (b)–(d): sixth pass
below.

**Port checks, sixth pass (2026-11-28, by reading the Rust; no Rust
changed).**

(a) Datatype gate vs `DCount`/`DCountOWL`.  Finite ranges and literals are
now covered: the frontend turns a finite range into an exact enumerated
cover by literals (`exact_enumerated_cover`) and a literal into a singleton
concept (`L(x) ∧ L(y) → x = y`), which are the cover in `axD` and the count
axiom `(L, 1)`; the port's singleton merge is global, the Lean axiom is per
data role, both sound and complete for the two-sorted semantics because data
roles are never inverted.  Five new probes (`tests/konclude-ht-datatypes/`
d5–d9: `¬(≤2 r.xsd:boolean)`, `¬(≤2 r.integer[0,1])`,
`¬(≤1 r.{"a","b"}) ⊓ ∀r.{"a"}`, `¬(≤2 r.{"a","b"})`, range `integer[0,1]`
with `¬(≤2 r.integer)`) all give `A` unsatisfiable on the bridge and the
default route, correct.  What the gate admits beyond the Lean statements:
**disjoint data properties** (`disjoint_role_pair_clause` on data roles;
the gate then asks the cells for "sum of all quantifier bounds + 2" values,
which is `DType`'s injective construction, but the Lean object language has
no role disjointness, so this is not proved).  Remaining refinement
obligations, not checked line by line: every axiom the gate admits is a
`DFrag` shape (data fillers are Boolean combinations of `__dt__` atoms,
data roles never inverted, never transitive, inclusions within one sort);
the cell certificates (`decimal_cells_exact`, the IEEE cell checks,
`cell_literals_and_requirement`) establish `DMapOK.real` with `qMax`.  A
possible mismatch: the port requires 2 values per cell when successors may
be forced distinct, `qMax` is 3 for the admitted `≤2` (`n + 1` witnesses
for the `¬(≤2)` direction).  It matters only for an uncapped type with
exactly 2 values; the frontend enumerates every finite range it knows, so
no such type was found (d6, d9 use `integer[0,1]` and are right).

(b) Role automata vs `RegAut` (`preprocess/role_chain_automata.rs`,
`bridge.rs` role-chain pass): **record pass, with the ε-moves of the port's
automaton read as compositions**.  `inv`: the bridge adds the inverse of
every chain (`object_chains.push((inv right, inv left, inv super))`).
`none`: the bridge marks the super role of every chain and all its
indirect super roles complex (`set_role_complexity(true)`), and only
complex roles are rewritten (`transform_forall_propagations`), so a role on
the plain `∀` rule is reached by no chain.  `start`: `begin --R--> end`, the
end state carrying the filler (`convert_automat_concept`).  `trans`:
transitivity is the chain `R ∘ R ⊑ R` (bridge) and becomes the ε-loop
`end → begin` (`generate_role_chain_automat_concept_chain`, pure
transitivity); a transitive sub-role `T ⊑ R` is recursion-critical and gets
its own state pair with its own loop, so the loop does not leak into other
sub-roles of `R`.  `sub`: the `AQALL` arm (`completion/u05.rs`) resolves
the role hierarchy and the inverse direction through
`ht_all_rule_target_links`, as the plain `∀` rule does.  `chain`: each
chain element gets a state pair glued between the chain's begin and end,
left/right recursive chains loop through the end/begin state.  `sound`:
transitions come only from chains, the hierarchy and transitivity (plus a
self-loop for the universal role, which is sound).  Three branches drop a
chain element silently (element already being unfolded, `transStart ∧
transEnd` with inner elements, missing inverse role); they would break
`chain` (completeness) and can only be reached by irregular hierarchies,
which the frontend rejects ("irregular object-property chain hierarchy",
probe `tests/konclude-ht-chains/p8-irregular.ofn`).  Not done: a formal
map from the port's ε-automaton to an `Aut`.

(c) Told pass vs `Told`: **the told pass is `Told`, the port goes
further**.  `source_told_named_subsumer_closure` is exactly `Told` (named
left side, named conjuncts of the right side, `≡` both ways, transitive
closure).  But `source_named_subsumer_closure_seeded` adds the DEFINITION
rule (`D ⊑ M` and every top-level conjunct of `D` known for `N` give
`N ⊑ M`), which is outside `Told`: concrete case `N ⊑ A ⊓ ∃r.B`,
`M ≡ A ⊓ ∃r.B` gives `N ⊑ M` with no told chain (`known_not_told`).  It is
entailed, and the Lean answer now covers it: `NReuseK` (`Known` = both
rules over top-level conjuncts, `rkanswerK_exact`).  Not checked: the
`seed_pairs` that the mixed native profile feeds into the closure.

(d) Model cache only from complete clash-free states: **record pass**.
Pseudo-model and possible-subsumer messages are produced by
`analyse_kpset_completion_model` on the root of a subject probe only when
`bridged_classify_subject_with_root` returned a model: the drive ended
without a clash (a clash returns all classes with `authoritative`, for
which the analysis is skipped), without a STOP (`None`), and without a
cross-branch wipe (`completeness_poisoned` → `None`).  The satisfiable
expansion cache is written (`cache_satisfiable_individual_nodes`) only on
that same path.  The final branch of a non-deterministic drive is a
complete clash-free state, so its model is a model (`state_model`); the
occurrence unsat cache is opt-in (`KM_HT_UNSATCACHE`) and not used in
production.  Not checked: the saturation pre-pass's own cache
(`satcache=true`, covered by `Saturation.lean` only for the SHI part).

The budget runs of item 2 are not proofs of non-termination (a run may finish with
more time), but they are inputs inside the bridge's language on which the
port's search does not finish within its budgets while HermiT decides
them in under a second.  In production the budget turns them into a
defer, so no wrong answer comes from them.

Strategy deviation recorded
2026-11-28 (not a wrong answer): the port does not use Horrocks–Sattler's
rule priorities nor their NN rule.  Concept priorities
(`completion/strategy.rs`, `CConcreteConceptProcessingOperatorPriorityStrategy`):
`{a}` 7, `≥` 5, `∃` 4, `≤` 3 (+ < 0.5 by cardinality); only an unqualified
`≤1` (functional) gets 5.5.  So `≤` at a nominal, and with it the port's
NN step, runs *after* the generating rules of the same node, the opposite
of HS's order (`≤` at nominals and NN before generating rules); priorities
are per node queue, not global.  The port's NN step (`ht_apply_nn_rule`,
`completion/u08.rs`, Konclude's lazy new nominals, `mConfLazyNewNominalGeneration`)
moves every blockable qualified candidate into a fresh nominal node and
leaves the identification to the `≤` merge branching, instead of guessing
`m ≤ n` new nominals with `≤m R.C`; for functional roles it creates one
nominal successor and merges all candidates into it.  Soundness is not
affected (each step is a sound rule); termination of this strategy is not
covered by HS's proof and not by the Lean model (`nnextB_acc` covers it
only within a nominal budget).  Proof-model finding
(2026-11-28, third pass): the strategy-free SHOIQ + Self rule relation has
an infinite run (`nnext_not_acc`, `NLoop.lean`), through clash states only:
`(≥2 R.C)(o)`, `C ⊑ {o}`; Konclude stops at the first clash, so the port is
not affected, but termination must be stated for clash-free states.
Proof-side defect found and
fixed 2026-11-28: the earlier `NFinal` was unsatisfiable (see section 3,
SHOIQ + Self search), so the SHOIQ model-construction theorems proved
before that date were vacuous; they now hold for real graphs, as
`nfinal_of_complete` shows.  Probes of the `CCEQ` read-off
(2026-11-28, `km classify`, route `ht_bridge`, this branch's build): hosts
defined by `∀r.E`, `¬E`, `F ⊓ ∀r.E` and `∃r.E` with the host on the
left-hand side of `A ⊓ B ⊑ C` or inside `∃r.A ⊑ C`, subjects forcing the
definition through disjunctions; all twelve taxonomies were correct. The
bridge's own guard
(`bridge_input_guard`, ORE 4669) records a known port defect family outside
the guarded input.
