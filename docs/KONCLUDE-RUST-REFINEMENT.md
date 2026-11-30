# Rust refinement of the Konclude-port hypertableau

Goal: tie the Rust code of `engine/src/konclude_ht/` (entry
`konclude_ht::bridge`) to the Lean results of
`docs/KONCLUDE-HT-ALGORITHM-PROOF.md`, so that what the Rust publishes is
covered by machine-checked theorems.

Status (2026-11-29, seventh session): both checkers are much faster and
still proved (section 6i): the negative half no longer loops cubically over
the signature (`checkNegF`) and checks graphs without a label table
(`NLazy.lean`, `checkNegL_sound`); the positive replay no longer rebuilds the
internalised TBox per step. The certificate writer wrote local names instead
of IRIs whenever the tableau ran in a child process (fixed). Certified mode:
**11 of 33** answered corpus ontologies published certified (was 8), median
overhead 1.0 s; negative half 11 accepted, 10 time out, 12 rejected; no wrong
answer found.

Sixth session: the two untraced rejections (`15672`,
`9024`) are **not wrong answers**: the port blocks with Konclude's optimized
blocking (now covered by a proved check, `Cert/NOCheck.lean`, `NOFinal` of the
proof doc) and keeps definitions `A ≡ ∀S.D ⊓ P` lazily unfolded (handled by
an untrusted, checked repair in the driver); section 7k. **`km classify
--certified`** publishes the bridge answer only when both Lean checkers accept
it: 8 of 33 answered corpus ontologies certified, overhead section 6h.
Negative half still 11 of 33 (section 6h). Fifth session: **negative half accepted for 11 of the 33
answered corpus ontologies** (was 6; section 6g): delayed individuals' labels
and ABox links come from the backend cache, root blockers are unfolded, and
the checker is faster (flat label table, graphs before finite structures,
super-role iteration stopping at its fixpoint; section 7j). Fourth session: **graph certificates for the negative
half are proved and run** (section 4c, 6f): a Bool checker for the hypotheses
of `NFinal (xtop X)` over the port's finished graph (`Cert/NFCheck.lean`:
`nfinal`, `fg_nonsub`, `fg_sat`, `fg_consistent`), a proved translation of the
parsed source into `XTBox`/`XABox` (`Cert/SrcX.lean`: `trOnt_model`), and the
combined negative check over finite models and graphs (`Cert/NegGraph.lean`:
`checkNegG_sound`); `#print axioms`: `propext`, `Classical.choice`,
`Quot.sound`. The KPortW input `w2` (no finite model of the port's tree shape)
is now certified; on the 40 corpus ontologies the negative half is accepted
for 6 of 33 (was 3; 13 time out at 300 s, section 6f). Third-session status (2026-11-28): **the KPortW non-termination is fixed**
(section 7g: the optimized blocking test counted the blocker's link to a
merged-away node; with blocking working, a wrong answer that the C++ Konclude
also gives appeared and is fixed in the satisfiable expander cache); the 5500
generated inputs still agree with HermiT wherever both answer, no wrong
answer (section 6d); certificates: nominal lines shared in a base file
(3.6 GB → 316 MB on `ore_ont_15615`), the positive checker proves only the
transitive reduction and looks pre-checked pairs up in a hash set
(`ore_ont_2228` 20.4 s → 2.0 s; section 6e). Second-session status: refutation certificates for the
positive half are proved (`checkPos_sound`) and run (section 4, 6b): 283 of
288 answered inputs accepted, 235 inputs with the whole classification
proved exact; on 40 corpus ontologies the writer costs a median 1.54× and
the checkers accept only 3 (negative) and 13 (positive) of 33 (section 6c);
the KPortW input makes the bridge defer, also in class tests
(section 7f). First-session status: method
chosen (section 1); the **model certificate** for the negative half of a
published classification is proved and runs end to end (section 3): on 300
generated nominal/number-restriction inputs it certifies 237 of the 260
consistent answered inputs, and on the pre-fix binary it rejects both known
wrong answers exactly at the missing subsumption (section 6). The
refutation certificate for the positive half is designed, not built
(section 4). The datatype counterexamples `d16`/`d17` of the algorithm
agent are fixed (section 7).

## 1. Method and why

| method | what a success proves | fits this code? |
|---|---|---|
| (a) Charon + Aeneas translation of modules into Lean, refinement proof against the Lean model | the translated Rust functions compute what the model computes, for all inputs | No, except for small kernels. The port is about 307k lines of C++-shaped Rust (arenas, COW data boxes, dependency tracking, intrusive iterators, hash maps everywhere, `std::env` switches). The EL agent (`docs/EL-RUST-REFINEMENT.md`, branch `goal/el-algorithm`) needed a 600-line rewrite of a 1-kloc rule loop into Aeneas' subset plus trait contracts for every store; the port's rule application alone (`completion/u01.rs`..`u35.rs`) is two orders of magnitude larger and the stores are the hard part. |
| (b) Verus / Kani / Creusot proofs in Rust of the invariants the Lean proof needs | the invariants hold for the Rust code (Verus/Creusot: all inputs; Kani: up to a bound) | No. Verus and Creusot need the code rewritten in their dialect; Kani cannot explore the arena/hash-map state of one completion task beyond toy sizes. The link to the Lean theorems would be an informal argument in every case. |
| (c) per-run certificates checked by a Lean-proved checker | *this run's* published answer is correct (sound checker), whatever the Rust did | Yes. Chosen. The Rust is untrusted; it only has to write down what it found. |

**Chosen: (c), in two halves**, matching the two halves of a published
classification (consistency, unsatisfiable classes, strict named superclass
row of every other class):

1. **Model certificates (negative half; built, section 3).** Every finished
   clash-free completion graph is written as a finite structure (blocked
   nodes folded onto their blockers). A Lean checker evaluates each
   structure against the *original parsed OWL source* and checks that for
   every class published as satisfiable there is an element, and for every
   pair `(a, b)` of source class names where `b` is not published above `a`
   there is an element in `a` and not in `b`. Accepted ⇒ the ontology is
   consistent, those classes are satisfiable, and **no entailed subsumption
   is missing** from the published taxonomy (`checkNeg_sound`).
2. **Refutation certificates (positive half; designed, section 4).** For
   every published subsumption / unsatisfiable class / inconsistency, the
   closed search, as a tree of rule applications ending in clashes, replayed
   by a checker whose every rule is proved sound.

Why not hybrid with (a) now: the kernels small enough for Aeneas (the
blocking test `is_label_concept_optimized_blocking`, the KP-set candidate
filter) are exactly the parts whose *results* the certificates check
directly, so translating them buys nothing per run. Aeneas remains the
right tool if a certificate checker ever needs a Rust-side function to be
trusted (none does so far). The tools are installed under `$HOME/opt`
(Aeneas b434e6e8, Charon d8d7ce8d, see the EL doc), so this stays open.

### What each method guarantees, precisely

* (c) proves the published answer of one run; it says nothing about runs
  that were not checked, nor that the Rust always produces an answer (the
  bridge may still defer; deferring is allowed by design, section 1 of the
  proof doc). The algorithm-level theorems (termination, completeness of
  the restricted strategy) remain the argument that the port *will* find an
  answer and a certificate; the checker makes the answer it found
  trustworthy without trusting the Rust.
* The model checker does not use the algorithm model at all; it uses the
  OWL semantics (`ContextCalculus.OWL.Semantics`) and the proved finite
  evaluator `OWLFrontend/FiniteModelCheck.lean` (`checkModel_sound`,
  `evalClass_exact`). That is stronger than a refinement to the model: it
  does not depend on the absorption, the encoder or the datatype gate being
  faithful.
* Through the obligations of section 5 of the proof doc: a rejected model
  certificate is a *finished graph that is not a model of the source* —
  that is, obligation 2 (finished graphs are finished in the Lean sense) or
  3 (the blocking justifies folding) or 6 (absorption faithful) failed at
  that graph, or the producer lost information. Obligation 7 (KP-set
  read-off) for the negative half is checked outright: a candidate the port
  dropped must be separated by an element of an accepted model.

## 2. What is trusted

For an accepted model certificate:

* Lean 4.30.0-rc2 kernel and compiler (the checker is compiled code;
  `#print axioms` of `checkNeg_sound`, `sep_refutes`: `propext`,
  `Classical.choice`, `Quot.sound`; no `sorry`, no `native_decide`).
* The Lean OWL functional-syntax parser `ContextCalculus.OWL.parse` reads
  the same ontology the Rust read (it is the project's existing parser; it
  is code, not proved against a grammar).
* The classification decoder of `KMHTModelCertCheck.lean`
  (`decodeClassification`): it fixes *which* claims the theorem is about,
  so it must read `km classify --iris full` output literally (pairs
  `[sub, sup]`, list `unsatisfiable`; the superclass row of `a` is read as
  everything reachable from `a` along the published pairs, which only
  weakens the claim).
* Not trusted: the Rust producer (`ht_cert_write_fixpoint`,
  `--export-model`), the model decoder and the prefix expansion of the
  checker. Whatever they build is an interpretation that is checked against
  every source axiom.

Not covered: data properties (the finite evaluator refuses data axioms, so
any input with a data axiom is rejected), and unsatisfiability /
subsumption claims (positive).

## 3. Model certificates: what is built

Lean:

| file | content |
|---|---|
| `lean/ContextCalculus/KoncludeHT/Cert/ModelCert.lean` | `checkNeg` (models of the source, exact class signature, witness per satisfiable row, separation per unpublished pair), `NegExact`, `checkNeg_sound`, `sep_refutes` |
| `lean/KMHTModelCertCheck.lean` | executable `km-ht-model-cert-check SOURCE.ofn EXPORT.jsonl CLASSIFICATION.json [EXPORT.jsonl ...]`: reads `km-model-v1` line files (primary and `aux_*` model of `--export-model`, and the per-fixpoint files below), prints why a certificate is rejected (reporting only) |

Rust (producer, untrusted):

* `km classify --export-model FILE` (existing; `docs/MODEL-EXPORT.md`).
* New: `KM_HT_CERT_DIR=<dir>` makes the port write every clash-free
  fixpoint of a completion task (`completion/u02.rs` hook,
  `bridge::ht_cert_write_fixpoint`) as `fix-<pid>-<n>.jsonl`: elements =
  nodes neither merged, purged nor indirectly blocked; a directly blocked
  node is one unravelling step (an element with its blocker's label and its
  blocker's links to successors and nominal nodes, besides its own link to
  its parent); classes = positive named concepts of the label; individuals
  from `__nom__` concepts; edges = node links and Self loops, closed under
  the RBox rows of the bridge; names mapped to source names by the
  frontend's `iri_map`.
* Certificate mode is `KM_HT_NO_SATURATION=1`: subjects the saturation
  pre-pass answers have no completion fixpoint to write. On the 300 inputs
  below the published answers with and without the flag are identical.

Results: section 6.

## 4. Refutation certificates (positive half): built (second session)

**What an accepted certificate proves** (`checkPos_sound`,
`lean/ContextCalculus/KoncludeHT/Cert/RefCert.lean`): if the published
classification says *inconsistent*, the parsed source has no model; every
class published unsatisfiable is unsatisfiable; every published superclass
`b` of `a` (read transitively, as in section 2) is entailed: `EntailsSub O a b`.
Together with `checkNeg_sound` (section 3) an input accepted by both checkers
has its whole published classification proved exact against the OWL direct
semantics of the source.

**Calculus.** A claim is the unsatisfiability of a finite fact set (`[]`,
`{0 ∈ A}`, `{0 ∈ A, 0 ∉ B}`). Facts: `x ∈ C`, `x ∉ C` for *source* class
expressions `C`, edges `r(x,y)` for object property expressions, `x = y`,
`x ≠ y`, `x = a` for individuals. A certificate is a tree of steps
(`Step`): one-premise rules (`⊓`, `⊔`, `¬`, `=n`, `Self`, `hasValue`,
`oneOf`, closing `⊥`/`¬⊤`/`x≠x`/`¬≥0`, edge inversion, `=` symmetry), two-premise
rules (clash `x∈C, x∉C` up to a proved-sound syntactic equality `ceq`, `∀`,
`¬∃`, `¬Self`, `¬oneOf`, same name ⇒ equal, substitution of equals), the
internalised TBox (`tboxCE`: `¬C ⊔ D` for `C ⊑ D`, equivalence, disjointness,
disjoint union, domain, range, functional, inverse functional, reflexive,
irreflexive), ABox and RBox axioms applied to premises (`axF`: class and
role assertions, negative role assertions, same/different individuals, role
inclusions with chains, equivalent, inverse, symmetric, transitive, disjoint,
asymmetric roles), generating rules with fresh variables (`∃`, `¬∀`, `≥n`,
`¬≤n`: `n` fresh pairwise unequal successors), the `≤n`/`¬≥n` merge over
`n+1` (resp. `n`) listed successors (one child per pair, `y_i = y_j`), the
cut `x ∈ C | x ∉ C` (choose rule, semantic branching), and fresh names for
individuals. `apply_sound`: every step maps a satisfying valuation of the
parent to one of some child; `check_sound` by induction on the tree.
Steps reference premises by position, so the certificate is small and the
checker needs no search.

Because the calculus works on the source and not on the port's absorbed
terminology, the planned *terminology link* (absorption faithful, obligation
6) is not needed for an accepted certificate: nothing about absorption,
the encoder, the automata or the datatype gate is trusted.

**Producer (untrusted).** The plan was a trace hook in the port
(`addConceptToIndividual`, link install, merge, branch creation). It is
**not built**: the port's facts are on absorbed concepts and fresh trigger
atoms with no source meaning, so a trace would need the per-run terminology
link first. Instead `km-ht-ref-cert-check` (`lean/KMHTRefCertCheck.lean`)
contains its own proof search (semi-naive saturation, `⊔` with lazy-unfolding
heuristics, generation with a depth bound and pairwise-blocking heuristic,
`≤`-merges and choose by cut, fuel bound) that *produces* the tree, and then
runs the proved `checkPos`. So per run the guarantee is the same as with a
port trace (the published positive answer is entailed), but the proof is
found again rather than copied from the port's closed search; inputs where
the search fails are rejected (no claim is made), and the search does not
scale to large TBoxes (section 6). Writing the port's trace in this format
remains the way to scale; the format is the `Step`/`Proof` tree.

Not covered: data properties (no data rule; data facts are inert, so claims
that need data reasoning are rejected), anonymous individuals in the ABox,
role chains of length > 2 in the search (the checker accepts any length).


### 4c. Graph certificates for finished pairwise-blocked graphs (fourth session)

**What an accepted graph proves.** `FG.check` (`lean/ContextCalculus/KoncludeHT/Cert/NFCheck.lean`)
takes a written graph (forest positions, incoming tree roles, lateral links,
direct blocks with their blockers, the node of every individual) and a truth
table `tab` over a closure list; `nfinal`: if the check passes, the graph with
labels `{⟨c, ¬tab c (rep x)⟩ | c ∈ closure}` is `NFinal (xtop X)` for the
translation `X` of the source. Then `nmodel_of_final` gives a (possibly
infinite, unravelled) model, and `fg_model` turns it into an OWL model of the
*source* (`SrcX.trOnt_model`); so every unblocked node with `A` and not `B`
refutes `A ⊑ B` (`fg_nonsub`), shows `A` satisfiable (`fg_sat`) and the source
consistent (`fg_consistent`). `checkNegG` (`Cert/NegGraph.lean`) is `checkNeg`
with graph witnesses added: `checkNegG_sound` gives `NegExact` (consistency,
satisfiable rows, no missing entailed subsumption).

**The check.** Labels are not written; the driver computes `tab` by evaluating
every closure concept bottom-up over the graph (atoms and `Self` roles as the
port wrote them), and the check re-verifies it: at every unblocked node
`tab c x = evalOne x c` for every closure concept (Boolean operators, `∃`/`∀`
and the counts over the graph neighbours `nbB` = tree, lateral and `Self`
neighbours with the role hierarchy, nominals at the individual's node), every
GCI `¬C ⊔ D` holds, the NN condition at nominal nodes, the transitive-role
condition (`∀R.C` with `R ⊑ S` transitive propagates `∀R.C`), and directly:
the forest shape, blockers unblocked of length at least 2, **pairwise
blocking** (the blocker's parent and the blocked node's parent agree on the
whole closure, equal incoming roles), lateral edges symmetric between
unblocked nodes with a nominal end and never parallel to a tree edge, the
ABox at the individuals' nodes, number restrictions and `Self` only on simple
roles, and the closure closed under subconcepts and transitive retargets.
`nbB ↔ NNbr` and the candidate list's completeness are proved
(`nnbr_iff`, `cand_of_nnbr`); the super-role table is the proved `supsOf`
iteration, checked closed for every role queried (`supsOf_complete`).

**The translation** (`SrcX.trOnt`, proved per axiom, `trAx_sound`): class
expressions (all object constructors; `exact` as `≥ ⊓ ≤`, `oneOf` as `⊔` of
nominals, `hasValue` as `∃R.{a}`), subclass, equivalent, disjoint (pairs),
disjoint union, domain, range, role inclusions of length 1, equivalent and
inverse roles, symmetric, transitive, functional, inverse functional,
reflexive (`⊤ ⊑ ∃R.Self`), irreflexive, class/role/negative role assertions,
same and different individuals. Data: the graph model has no data values
(`xtoOWLInterp` sets `dprop` empty), so data axioms that hold without values
are translated as nothing (data domain, range, functional, sub/equivalent/
disjoint data properties of named properties, negative data assertions, keys
with a named data property) and data class expressions become `⊤`/`⊥`
(`∃p.r`, `≥n p.r` with `n ≥ 1`, `hasValue` → `⊥`; `∀`, `≤`, `≥0` → `⊤`);
`trOnt_model` carries the hypothesis "no data values" and `fg_model`
discharges it. Not translated (the graph route then declines): data
assertions, role chains of length > 1, disjoint and asymmetric roles,
`owl:topObjectProperty`, anonymous individuals, datatype definitions.

**Writer** (`KM_HT_CERT_GRAPH=1`, `bridge::ht_cert_write_fixpoint`, untrusted):
`gfix-<pid>-<n>.jsonl` (`km-graph-v1`) per clash-free fixpoint: positions
from the ancestor links (roots: nominal nodes and test roots), incoming roles
from the links to the parent, lateral links between unblocked nodes, `Self`
roles, blockers (the port's, resolved through merges), named classes and
individuals of unblocked nodes. `KM_HT_CERT_ONLY_GRAPH=1` skips the finite
files. The checker reads `gfix` files when given (`@LIST` reads paths from a
file), drops subtrees under data roles, gives `SameIndividual` partners the
node of the representative, and skips a graph none of whose written node
types is new against the graphs already accepted (all untrusted).

**Trusted, in addition to section 2:** nothing new: the driver, the label
table, the signature, the super-role table and the graph selection are
untrusted inputs of a proved Bool function; the translation is proved.

## 5. Obligations of the proof doc (section 5/6) and their status

| obligation | how it is (to be) discharged | status |
|---|---|---|
| each port step is a Lean step | refutation trace replay (section 4) | open |
| finished graphs finished in the Lean sense; blocking meets the conditions | model certificate per finished graph (stronger: model of the source) | checked per run where accepted |
| RStep queue order (merge targets of no higher level, new-nominal partners ≤ level+1, ≤-merge not of lateral candidates at nominals) | needed only for termination; per run, termination is observed and the answer is certified, so not needed for correctness of a checked answer | not needed for checked answers |
| DDB backjumping, semantic branching prune only closed subtrees | refutation replay (section 4) | open |
| saturation, sufficiency, caches only from complete clash-free states | negative half: caches show up as `cached` nodes in a fixpoint file; the certificate is accepted only if the folded graph is a model anyway. Positive half: open | partly |
| absorption faithful | negative half: not needed (source is checked). Positive half: terminology link (section 4) | partly |
| KP-set output shape | negative half: checked (`checkNeg`); positive half: open | half |
| datatype gate; value-count cells | the model checker refuses data axioms | open |
| O-B1 (rules applied only where pairwise ancestor blocking does not block), O-B2 (other rules are `RStep`s), O-B3 (port blockers give a model at a final state) of the proof doc's seventh pass | O-B1/O-B2: termination and completeness only, not needed for a checked answer; O-B3: exactly what a model certificate checks per final graph (accepted ⇒ the written structure is a model); the uncovered case "subset blocking with nominals" shows up as rejected structures | O-B3 checked per run where accepted |
| port-fixes points (side candidate, level+1, functional arm) | termination/completeness only; a wrong decision there shows up as a missing subsumption, which the model certificate catches | covered per run for answers |

## 6. Results

Corpus: 300 inputs of `tests/konclude-ht-nn/gen.py` (seed 1; nominals,
`≤`/`≥` over inverse roles, functional and inverse-functional roles, ABox),
`km classify --route ht_bridge`, 30 s, `KM_HT_NO_SATURATION=1`, checker on
all fixpoint files.

| outcome | inputs |
|---|---|
| certificate accepted (consistency, satisfiable classes and every non-subsumption proved) | 237 |
| rejected: a class published satisfiable or a pair published unrelated has no witness in any structure that is a model | 23 |
| published inconsistent (positive claim; nothing for a model certificate to check) | 28 |
| bridge does not take the input (exit 3) | 12 |

In all 23 rejections the separating element exists in a written structure
that fails a source axiom (`scripts`: `unsep.py`), and 15 of them have no
structure that is a model at all. The failing axioms are counting ones
(`≤`/`≥`, functional, inverse functional) where the one-step unravelling adds
predecessors, nominal bounds `{o} ⊑ ≤n s⁻.C` with copies of blockers linked
to `o`, and unprocessed nominal nodes of individuals the test never reached
(empty label, so `⊤ ⊑ B` fails there). Some inputs (for example
`⊤ ⊑ ≥3 r.D` with `r` inverse functional) have no finite model, so no
finite structure can certify them: they need the tableau certificate of
section 4b. HermiT agrees with every one of the 300 published answers
(`tests/konclude-ht-nn/results-2026-11-28/batch1-after`).

Without `KM_HT_NO_SATURATION`: 153 accepted, 107 rejected (86 of them a
class answered by the saturation pre-pass with no fixpoint). The existing
`--export-model` writer gives 126 accepted; 100 of its exports fail a source
axiom (it merges harvested components and drops edges), and on 4 inputs it
panics (`model_export.rs:1920`, an edge index past the element list; only
with `--export-model`).

**The certificate catches the known wrong answers.** Pre-fix binary
(`02287e2a`, the NN probe-root bug of `docs/KONCLUDE-PORT-FIXES.md`) with the
writer cherry-picked:

| input | pre-fix | fixed |
|---|---|---|
| `wrong-1738-min-noinv` | rejected: `A` not published below `B` is unseparated; 9 of 16 finished graphs are not models | accepted (10 of 11) |
| `wrong-1738-min` | rejected, same pair | accepted |
| `wrong-nn-3-1157-min` | rejected: `B` not published below `A` unseparated | accepted |

So a run that publishes a missing subsumption cannot get a certificate,
and the rejected graphs are exactly the finished graphs that were not
finished in the Lean sense (obligation 2).

### 6b. Refutation certificates: results (second session)

Same 300 inputs, published answers of the fixed binary, checker
`km-ht-ref-cert-check` with fuel 200000 and depth 8, 60 s per input:

| outcome | inputs |
|---|---|
| accepted: every positive claim proved | 283 of 288 answered inputs |
| search ran out of time (no claim certified, nothing wrong found) | 5 (`0059`, `0069`, `0103`, `0149`, `0152`) |

Total checker time 325 s for 288 inputs (median about 0.1 s). Joined with
the model certificate (section 6): **235 inputs have the whole published
classification proved exact** (both halves accepted), 26 of the 28
published-inconsistent inputs are proved inconsistent, 22 have the positive
half proved and the negative half rejected (the cases of section 6).

`found/` inputs (60 s for `km`, 120 s for the checker): on the pre-fix binary
(`02287e2a`) every positive claim of `wrong-1738*` and `wrong-nn-3-1157*` is
accepted, as expected: its bug is a *missing* subsumption, which only the
model certificate can catch (section 6: it does). On the fixed binary the
extra subsumptions of `wrong-1738*` are not certified within 120 s (search
too weak, not a rejection of a wrong claim); `wrong-nn-3-1157*` accepted;
`budget-*` and `nn-budget-0320` get no answer from `km` within 60 s.
Wrong-claim sanity check: a hand-made classification claiming a false
subsumption, a false unsatisfiable class and a false inconsistency is
rejected for exactly those three claims. No rejection exposed a wrong
answer.

### 6c. Certificate overhead on 40 corpus ontologies

40 bridge-answered ORE ontologies (`results-2026-11-28/cert-overhead-40-list.txt`,
every third of the bridge-answered list of `goal/ht-usage-test` sorted by
time; table `cert-overhead-40.tsv`), `--route ht_bridge`, 120 s:

* Answers identical in all 40 with and without saturation and with and
  without the writer; 33 answered, 7 deferred.
* Time on the 33: 9.6 s in total with saturation (normal mode), 29.1 s with
  `KM_HT_NO_SATURATION=1`, 154.8 s with the writer on; median per ontology
  cert/no-saturation 1.54×. The writer dominates on large runs:
  `ore_ont_15615` 0.58 s → 41.5 s, 4459 files, 3.6 GB; median certificate
  directory 3.5 MB, total 9.2 GB. The writer writes every clash-free fixpoint
  in full; writing only the fixpoints that separate a needed pair, or
  deduplicating, is the obvious fix (not done).
* Checkers: the model certificate accepts 3 of 33 (rejections: data
  axioms the finite evaluator refuses, 6; nominal/count axioms failing in the
  folded structures; 9 time out at 300 s); median model-check time 10.6 s.
  The refutation search accepts 13 of 33 (19 time out at 300 s, one
  rejection); `ore_ont_2228`: 483 positive claims, 174252 steps, 19 s. So on
  real ontologies the certificates are mostly not yet obtained; the search
  producer is the bottleneck (section 4).

### 6d. 5500 generated inputs after the KPortW fix (third session)

`tests/konclude-ht-nn/run.py` over batches 1-3 (`gen.py` seeds 1-3), binary
`e5c41ad0`, one thread, 60 s, 12 GB virtual, 10 in parallel on 12 cores,
HermiT 1.4.6; compared with the batch results of the previous fix pass
(`results-2026-11-28/batch*-after`, with the rerun of 137 inputs):

| outcome | previous | now |
|---|---|---|
| agree with HermiT | 5355 | 5350 |
| wrong answer | 0 | 0 |
| bridge does not take the input, or no answer within its budgets (HermiT answered) | 60 + 22 | 82 |
| km answered, HermiT failed or timed out | 49 | 54 |
| other (both failed, km time-out) | 14 | 14 |

The five fewer agreements are HermiT failures under the heavier load (six
inputs where HermiT timed out or failed now, km's answers unchanged) and one
input (`2-1404`) that needs 22 s on both binaries and ran into the 30 s
phase budget under load. No input changed from agree to a different answer.
km's total time on the inputs both runs answered: 655 s before, 643 s now.

### 6e. Certificate size and checker speed (third session)

* **Writer.** Elements are named by node id; the lines of nominal nodes are
  written once into `base-<pid>-<n>.jsonl` and a fixpoint whose nominal part
  (element lines and edges among them) equals the base refers to it in its
  header (`"base"`); the model checker's decoder prepends the base (decoder,
  untrusted). `ore_ont_15615`: 4228 files, 3.6 GB → 316 MB (4228 of 4228
  fixpoints use the base); writing time unchanged (about 48 s against 0.6 s
  without certificates: building the lines, not the I/O). A fixpoint whose
  element types (sets of source classes) were all written twice already is
  skipped (`KM_HT_CERT_ALL=1`, `KM_HT_CERT_TYPE_COPIES`); and
  `tests/konclude-ht-cert/prune.py` deletes files that cover no needed
  separation. Neither helps much on corpus ontologies: every class test
  contributes its own subject's witness (15615: 4459 → 4228 files; prune
  keeps 3434).
* **Positive checker.** `PosCert.via` lets a published pair `(a, b)` be
  split at `m` (`a ⊑ m`, `m ⊑ b`, depth at most the number of rows;
  `okSubN_sound` by transitivity of `EntailsSub`), and `PosCert.direct`
  lists pairs whose proofs are checked once and then looked up in a hash set
  (`okTable_sound`, via `Std.HashSet.contains_ofList`). The producer plans
  the splits (through the superclass with most superclasses among those with
  fewer than `a`) and searches proofs only for the transitive reduction; its
  duplicate test hashes facts structurally (was `reprStr`). `ore_ont_2228`:
  483 claims, 94 proved directly, 174252 → 33182 steps, 20.4 s → 2.0 s.
  `#print axioms checkPos_sound`: `propext`, `Classical.choice`,
  `Quot.sound`. A hand-made false subsumption is still rejected.

* **The 40 corpus ontologies again** (binary `e7c1edac` writer, final
  checkers `c556a7e8`; tables `results-2026-11-28/cert-overhead-40-session3.tsv`
  (field separator garbled to `t` between status and seconds) and
  `ref-cert-40-session3.tsv`): answers identical in all 40 with and without
  saturation and the writer; 33 answered. Time on the 33: 13.9 s normal,
  32.0 s without saturation, 164.1 s with the writer (median
  cert/no-saturation 1.44×, was 1.54×). Certificate directories 9.2 GB →
  1.7 GB in total (`ore_ont_1340` 2.8 GB → 29 MB, `ore_ont_15615` 3.6 GB →
  323 MB). Model certificate: still 3 of 33 accepted (20 rejected, 8 time
  out at 300 s, one decline, one abort of the checker on 15615's 4229
  files); the rejections are as before data axioms, count/nominal axioms in
  folded structures, and, newly diagnosed, individuals whose nominal nodes
  the class tests never processed (empty label, so their class assertions
  fail; `ore_ont_11889`, also with the old writer). Positive certificate:
  **15 of 33 accepted** (was 13): new `ore_ont_1603` (2765 claims, 348
  proved directly, 141 s) and `ore_ont_15672`; faster e.g. `ore_ont_9557`
  297 s → 34 s, `ore_ont_541` 10.4 s → 1.6 s; 17 time out at 300 s (was 19),
  `ore_ont_7901` rejected for one claim without a proof (as before). The
  search, not the replay, is the remaining cost on the large TBoxes.

### 4b. Next: tableau certificates for inputs without a finite model

`NFinal` (`NModel.lean`) is a finite description of a possibly infinite
model (pairwise blocking, unravelling). A Bool checker for `NFinal` over a
written graph (lists of nodes, labels as `XS` lists, edges, `rep`, `blk`),
with `check = true → NFinal T G` and then `nmodel_of_final` and the OWL link,
certifies the inputs the finite structures cannot. It needs the port's
terminology `T` (positive half's terminology link, section 4) and pairwise
blocking at the written blocked nodes (the port blocks by optimized subset
blocking; obligation O-B3 of the proof doc says this is not covered with
nominals, so the writer must recheck pairwise equality and report).

## 7. Counterexamples and fixes

**Disjoint data properties, `d16`/`d17` (found by the algorithm agent,
proof doc section 7).** Ten pairwise disjoint data roles each forced to one
value in `integer[1,9]`: `A` is unsatisfiable, but the bridge (`d17`) and
the default route (`d16`, `d17`) said satisfiable. Fixed in two places,
matching the proved conditions (`DTypeDisj`'s `qBound`, `DCountPol`):

* `bridge.rs` `cell_literals_and_requirement`, `successors`: `∀` (either
  polarity) counts 1, `≤n` counts `n + 1` (was 0 and `n`).
* `frontend/literal_profiles.rs` `data_count_bound`: with disjoint data
  roles, single forced witnesses (positive `∃`/`≥1`, negative `∀`/`≤0`) are
  added to the sum, so `integer[1,9]` gets an exact cover.

After the fix neither route gives a wrong answer on `d16`/`d17`; both run
out of budget instead (the bridge defers after its 60 s budget, the default
route did not finish within 20 minutes): the exact cover turns the input
into a pigeonhole search (ten nodes, nine values) that the tableau does not
finish. HermiT answers at once. `d18` (nine roles, satisfiable) and
`d1`–`d15` agree with HermiT on both routes. Tests:
`engine/tests/bridge_disjoint_data_values.rs` (fixtures with HermiT
answers; `d16`/`d17`: no wrong answer within 15 s on either route, `d18`:
exact on both), unit test
`count_bound_counts_single_witnesses_on_disjoint_data_roles`.

No other answer-changing difference was found: all 300 corpus answers agree
with HermiT and every certificate rejection is explained above.

## 7b. Eighth-pass Rust checks (blocking, candidate hash, scheduler)

1. **Stale blocks when a blocker's children change** (merge, prune; B3a/B4
   read them; no retest trigger found by the algorithm agent). New
   diagnostic `KM_HT_BLOCK_RETEST_ALWAYS=1` (`completion/u19.rs`): every
   blocked-status check retests as if the blocker had changed. Differential
   over 700 generated inputs (300 of seed 1, 400 of seed 7 `hard`, forced
   bridge, 30 s): published answers identical with and without the switch in
   all 700. No input found where a stale block changes an answer; not proved
   absent. Per run, a stale block that yields a non-model is caught by the
   model certificate (the structure is dropped and the pair stays
   unseparated).
2. **Every label addition registers the node in the linked-candidate hash.**
   Pass. The only production insertion primitive is
   `insert_concepts_to_individual_concept_set` (`u36.rs`); its four callers
   (`add_concept_to_individual`, `add_concept_to_individual_return_concept_descriptor`,
   `add_one_concept_to_individual_concept_set`, `u04.rs`
   `add_concept_to_individual_with_skip_function`) each call
   `add_blocking_core_concept` for a newly inserted descriptor, which adds
   the node under the descriptor in `blocking_individual_node_linked_candidate_hash`
   when the concept is a core blocking concept. Nominal nodes are not
   registered (they are never blockers). Other `insert_concept_get_clash*`
   uses are in tests.
3. **Scheduler priorities: does not match `KPStep.gen` literally.**
   `conf_strict_indi_node_processing = true` (`u31.rs`): the next node is the
   shallowest one with pending work (`le_priority`: depth first, then concept
   priority), and within a node concepts go by operator priority
   (`strategy.rs`: atoms 14, `⊓` 13, …, `≥n` 5 (5.0 for unqualified `n ≤ 2`),
   `∃` 4, `≤n` 3 (5.5 for unqualified `n ≤ 1`), `¬≥`
   3). Two deviations from the guard "no non-generating rule applicable
   anywhere, no generating rule at a proper ancestor":
   (a) a shallow node's `∃`/`≥` runs while deeper or sibling nodes still have
   pending deterministic rules (ancestors first holds, "generating last
   globally" does not); (b) within a node, a qualified or `n ≥ 2` `≤` merge
   (and `¬≥`) runs after `∃`/`≥`. Neither changes answers (every theorem is
   strategy-free for soundness and for exactness given termination); they
   leave the termination proof of `KPrio` inapplicable as stated. What the
   port does guarantee: when a node generates, all its ancestors have empty
   queues. Not changed in the Rust (it is Konclude's order; changing it
   affects performance everywhere); the algorithm side would need a
   `KPStep` variant with the guard "ancestors saturated, ≤ at the node may
   follow".
4. **Ninth pass: when a node creates successors, its ancestors have no
   applicable ∀, transitive ∀, choose, ≤ or ∃/≥ rule and there is no clash**
   (by reading `strategy.rs`, `process/node.rs` `le_priority`, `u31.rs`).
   * Clash: pass — a clash stops the task before the next rule.
   * Class tests (`conf_strict_indi_node_processing = true`): pass *given
     queue completeness* — the next node is the shallowest one with any
     pending concept, so when a node generates, every ancestor has an empty
     processing queue. That equals "no applicable rule" only if every rule
     made applicable by a later change (a new neighbour for `≤`/choose, a
     back-propagated `∀` over an inverse role) re-queues the concept at the
     ancestor (reapply queues). That completeness was not checked line by
     line.
   * Consistency/ABox tests (`conf_cons_restricted_non_strict_indi_node_processing = true`):
     **fails by reading** — the non-strict order compares concept priority
     first, so a deeper node's `∃` (priority 4) can be taken while an
     ancestor still holds a `≤n`, `n ≥ 2` or qualified (3) or `¬≥` (3) concept.
     No input was built that shows an effect; answers are unaffected in any
     case (strategy-free soundness and exactness), only the termination
     argument is.

## 7d. Tenth pass: rules made applicable later re-queue at the node (item 5)

Checked by reading `completion/u08.rs` `ht_install_role_successor_edge`,
`completion/u35.rs` (link creation), `process/context.rs`
`node_install_individual_link`, and by probes.

* Every production link creation goes through
  `create_new_individuals_links_reapplyed` (callers in `u09`, `u16`, `u25`,
  `u34`, `u35`, `u36`) or the u08 installer, and every one of them consumes
  the per-role reapply queue of the node that gains the neighbour
  (`apply_reapply_queue_concepts_restricted`): the source's queue for the
  link role and for every non-inverted indirect super-role, the
  destination's queue for every inverted indirect super-role, and the
  destination's queue for the inverse role over the mirror link (so an armed
  `∀R⁻.C` or `≤n R⁻` at the destination fires back over the new link). The
  non-reapplying variants (`install_individual_node_role_link`,
  `create_new_individuals_links`) are used only in self-tests. Merge
  relocation (`u10.rs`) installs with `install_individual_node_role_link_reapplied`
  and consumes the queue.
* `node_install_individual_link` consumes only the queue of the exact link
  role; the super-role coverage depends on the indirect super-role lists
  carrying inverted entries. Not proved from the code; probed instead.
* Probes (`R ⊑ S`, `R ⊑ S⁻`, late links to a nominal carrying `∀S⁻.C`,
  `≤0 S⁻.¬C`, `≤1 S⁻` with `∃S⁻.C`, and late links by a `≤1 S` merge of an
  `R`-successor into an `S`-successor that carries `∀S⁻.C` or `≤0 S⁻.¬C`,
  9 inputs): `A ⊑ C` published on the bridge and the default route in all,
  and the refutation certificate accepts every one.
* Not closed: completeness of the inverted entries of the super-role lists
  for every RBox shape (role chains, equivalent inverse roles).

## 7e. Datatypes in the certificates (item 3): what blocks it

`EntailsSub`, `Unsatisfiable` and `Inconsistent` of `OWL/Semantics.lean`
quantify over *every* datatype map. Under that reading `integer[1,9]` need
not have nine values, so a positive claim that depends on the value space
(the `d17` pigeonhole) is not entailed in Lean's sense, and no sound
refutation checker for that target can accept it. Datatype-free reasoning
over data properties (`∃p.r ⊓ ∀p.¬r`, functional data properties) is
entailed and could get rules; the value-space reasoning needs a target with
a fixed datatype map (`DCountOWL`'s two-sorted map is the natural one). The
model checker refuses data axioms for the same reason (it evaluates under
the trivial map). Not built.

## 7f. KPortW input: the bridge does not terminate (also in class tests)

Input of the algorithm agent (`KPortW.lean`, `kportNW_not_acc`): ABox
`a : C`; `C ⊑ F`, `C ⊑ ∃R.C`, `C ⊑ ∃R⁻.G`, `C ⊑ ≤1 R⁻.F`, `G ⊑ F`, and
variants (`tests/konclude-ht-nn/found/loop-kportw-w*.ofn`). HermiT answers
all in under 1 s (`C ⊑ F`, `C ⊑ G`, `G ⊑ F`); the default route answers in
20 ms (another engine). The bridge **defers after its 30 s read-off
budget** on every variant: with the ABox in the consistency phase, and
without ABox (`w2`, smallest `w6`: `C ⊑ ∃R.C`, `C ⊑ ∃R⁻.G`, `C ⊑ ≤1 R⁻`) in
the class test of `C` (6565 nodes after 30 s, one choose/merge branching
per level). No wrong answer, only no answer.

So the non-termination is not specific to the consistency-test order: it
also happens under the strict class-test order, and with the *unqualified*
`≤1 R⁻` (priority 5.5, already before `∃` at the node). A diagnostic switch
running every `≤` and `¬≥` before the node's generating rules
(priority 5.5) changed nothing on any variant, so the proposed scheduler
change was not made (reverted). The mechanism is open: the merge at each new
level targets the parent (`R⁻`-neighbours: the parent and the generated
`G`-node), and pairwise blocking does not stop the chain. Candidates to
check next: blocking tests after a merge into the parent (stale block
status), the parent-blocking obligation below.

**Blocked by the own parent (obligation of the algorithm agent).**
`tests/konclude-ht-nn/found/selfloop-parent-block.ofn` (`A ⊑ ∃R.A`,
`A ⊑ ¬∃R.Self`, `R` irreflexive): the port blocks the successor by its own
parent; the published answer is right (HermiT agrees), but the folded
finite structure has an `R` self-loop and the model certificate rejects all
three structures. No input found where it changes an answer (unravelling
never creates a self-loop); it costs certificates only, and needs either a
two-copy folding in the writer or the tableau certificate of 4b.

## 7g. KPortW non-termination: cause and fix (third session)

**Cause: the blocker's ghost link.** Instrumented with
`KM_HT_BLOCK_TEST_TRACE=1` (prints every blocking test with both labels and
the step of Konclude's optimized test, B2-B5, that fails). On `w6`
(`C ⊑ ∃R.C`, `C ⊑ ∃R⁻.G`, `C ⊑ ≤1 R⁻`) the chain is `1000 → 1002 → 1004 → …`;
the `∃R⁻.G` witness of node `1002k` is created and merged into its parent
(`MERGE 1003 into 1000`, `1005 into 1002`, …). From the third level on, the
tested node and its parent have exactly the labels of an earlier pair, so
the test should succeed, but it failed every time at **B3/B5**: for the
blocker's `≤1 R⁻` it counted the blocker's `R⁻`-successors deeper than the
blocker and found one, the link to its own `∃R⁻.G` witness, which had merged
into the blocker's parent. Konclude deletes that link (`removeIndividualLink`,
cpp 21258-21283); the port keeps it as a ghost and filters ghosts in
`ht_role_successor_links`, but the B3/B5 and B4a counting loops of
`is_label_concept_optimized_blocking` (`completion/u19.rs`) iterate the raw
successor hash. So no chain node was ever blocked, in class tests as well as
in the consistency test; the scheduler is not involved (the earlier
diagnostic that ran `≤` first could not help).

**Fix.** Both loops skip ghosts (successors merged away or purged); B4a
still treats a ghost merged into a nominal as before (`nominal_guard_rejected`).
This makes the counted set exactly the blocker's neighbours other than its
parent, which is `NS.ONbr` of the Lean `KTestN` (B3a/B4 count `ONbr`), and
merged nodes are not nodes of the Lean state. Counting fewer successors in
B3/B5 only removes a false violation; in B4a it removes successors that the
unravelling cannot copy, so blocking became stricter there, never looser.
The blocks that now succeed on the KPortW inputs go by the a-path
(c-blocking fails at B3 because the `≤` has no operand or the parent
carries it positively), with the tested node's own parent as blocker; that is
the "never by the own parent through the c-path alone" obligation of the
proof doc respected.

**The fix exposed a wrong answer, also in the C++ Konclude.** With blocking
working, `w2` (`C ⊑ F ⊓ ∃R.C ⊓ ∃R⁻.G ⊓ ≤1 R⁻.F`, `G ⊑ F`, no ABox) published
`C ⋢ G` (HermiT: `C ⊑ G`). Cause (`KM_HT_SATEXP_TRACE=1`): the `C` probe
wrote a satisfiable expander cache entry for the chain node, and the
`C ⊓ ¬G` probe reused it for its depth-1 node under an `F`-parent, so the
merge that makes the parent a `G` never happened. The reuse check
(`is_satisfiable_cached_compatible`) tests the ancestor only against the
"branched/critical" concepts of the entry, and a full at-most restriction is
critical only for `cardinality > 1` (Konclude,
`CSatisfiableExpanderCacheHandler.cpp` 669-687, ported literally in
`completion/stubs.rs`). A full `≤1 R⁻.F` is not harmless: the cached node's
own `R⁻`-witness is a second `F`-neighbour under an `F`-parent. The local
Konclude v0.7.0-1138 (`~/konclude-build/Release/Konclude classification -w 2`;
with one worker it hangs at "Precomputing") gives the same wrong answer on
`w1` and `w2` (taxonomy `C < F`, `G < F`, no `C < G`), and answers `w4`/`w6`
right. Fix in the port: every full at-most restriction with `n ≥ 1` is
critical (`satexp_min_critical_cardinality`;
`KM_HT_DIAG_SATEXP_KONCLUDE_CARD=1` restores Konclude's bound, and with it
`w2` is wrong again).

| input | before (`8befc04a`) | after |
|---|---|---|
| `w1` (ABox) | defers after 30 s | exact, 0.07 s |
| `w2` | defers after 30 s | exact, 0.03 s (`C ⋢ G` with only the blocking fix) |
| `w4` | defers after 30 s | exact, 0.03 s |
| `w6` | defers after 30 s (6565 nodes) | exact, 0.03 s |

Same with and without `KM_HT_NO_SATURATION`. Test
`engine/tests/bridge_kportw_termination.rs` (HermiT answers as fixtures,
20 s cap, both modes). Certificates on the four: the refutation certificate
accepts every positive claim (61-158 steps); the model certificate rejects:
the structure of the `C` probe folds the node blocked by its own parent onto
it and fails `≤1 R⁻` (as `selfloop-parent-block` in section 7f), and
`w1`/`w4` lack witnesses for `F`, `G`, `H` (answered without a fixpoint of
their own). These inputs have no finite model of the tree shape the port
builds, so they are inputs for the `NFinal` checker (section 4b).

## 7h. Open after the third session

* `NFinal` checker (item 3): `owl_shoiq_nonsubsumption` (`NOWL.lean`) already
  gives the OWL statement for a finished pairwise-blocked graph over
  `xtop O`; missing are a Bool checker with `= true → NFinal`, a translation
  of the parsed source into an `XTBox` with a proved model correspondence,
  and a writer emitting labels in that translation (the port's labels are
  absorbed concepts). The KPortW inputs (section 7g) and `selfloop-parent-block`
  need it: they have no finite model of the shape the port builds.
* Datatypes (item 4): not started; target and obstacle as in section 7e.
* Saturation-answered classes (item 5): the positive half does not depend on
  saturation (the producer searches from the source); the negative half
  still needs `KM_HT_NO_SATURATION=1` because saturation leaves no
  completion graph to write. Not changed.
* Writer cost: 48 s against 0.6 s on `ore_ont_15615` (building the lines);
  nominal nodes left unprocessed by class tests should take their lines from
  the consistency test's graph.


### 6f. Graph certificates on the 40 corpus ontologies (fourth session)

Binary `km` of commit `feda19ec` (writer), checker of this session; per
ontology `KM_HT_NO_SATURATION=1 KM_HT_CERT_GRAPH=1`, 120 s for `km`, 300 s
for the checker on all `fix` and `gfix` files (tables
`results-2026-11-28/graph-cert-40-session4*.tsv`, script
`tests/konclude-ht-cert/graph40-one.sh`).

| outcome (33 answered) | ontologies |
|---|---|
| negative half accepted (finite models or graphs) | 6: `2228`, `11291` (new, by graphs only), `4827` (new, 298 s), `10769`, `13762`, `2654` |
| checker timed out at 300 s | 13 (`1340`, `1603`, `2313`, `2397`, `2627`, `9024`, `10781`, `11623`, `12698`, `13035`, `15491`, `15615`, `15672`) |
| rejected: classes that need data values (data assertions, `∃p.D` forced) | 7 (`178`, `7901`, `8006`, `9557`, `10321`, `11016`; `10321` has 10 of 13 graphs accepted) |
| rejected: role chains (outside `NFinal`) | 3 (`394`, `541`, `6934`) |
| rejected: individuals' nodes with empty labels | 6 (`1902`, `5572`, `9002`, `11889`, `13887`; see 7i) |

The KPortW input `w2` (section 7g, no finite model of the tree shape) is now
accepted (4 of 4 graphs); `selfloop-parent-block` is still rejected: the port
blocks a node by the test root, and `NFinal` needs blockers of length at
least 2 (a blocker with a parent). No rejection showed a wrong answer: every
rejected graph fails for one of the reasons above. The checker no longer
aborts on `ore_ont_15615`; it times out (4228 graphs).

**Cost.** The check is a full truth table: every closure concept at every
node of every checked graph. `ore_ont_12698` (25005 axioms, 15450 graphs of
2 nodes) does not finish in 300 s. Ways out: Hintikka-style partial labels
(write the port's labels translated to source concepts and check only those;
needs the terminology link of section 4), or checking one witness graph per
row only.

## 7i. Fourth session: open items

* **Empty individual labels** (item 2, `5572`, `11889`, ...): even the first
  fixpoint has most individual nodes with an empty label and no `__nom__`
  concept (e.g. 39 of 47 in `5572`). The likely cause is Konclude's backend
  synchronization (`PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING`): the
  individuals' state lives in the backend cache, not in the graph. The writer
  must take these nodes' labels and links from the backend cache (or from the
  consistency test's graph). Not done.
* **Writer speed** (item 2): not changed.
* **Positive checker** (item 3), **saturation-answered classes** (item 4),
  **datatypes with a fixed map** (item 5): not started this session. For
  item 5 the graph route now covers data axioms that hold without values; the
  remaining data obstacle is classes that need a value (`∃p.D`, data
  assertions), which needs `DCountOWL`'s fixed map in the translation.
* **Build environment:** `lake build` could not start `lean` (the
  overcommit limit was reached, `cannot allocate memory`) and the shared
  package cache had lost `LeanSearchClient`'s build. Modules were compiled with
  `lean` directly from a generated setup file and the checker linked by hand
  (`tests/konclude-ht-cert/build/`: `gen_setup.py`, `lb.sh`, `link.py`;
  `LeanSearchClient` built privately in `/mnt/data1/leechuck/km-work/lsc-build`,
  missing package objects compiled into `lsc-build/objs`). One early
  `lake build` attempt re-cloned the `LeanSearchClient` source into the shared
  cache (no build there).

### 6g. Graph certificates on the 40 corpus ontologies (fifth session)

Writer of commit `0dc41d5b`, checker `chk7` (driver of `0dc41d5b`, proofs of
`63ec92d0`); same protocol as 6f (120 s `km`, 300 s checker, table
`results-2026-11-28/graph-cert-40-session5.tsv`).

| outcome (33 answered) | ontologies |
|---|---|
| negative half accepted | **11** (was 6): `2228`, `11291`, `4827` (298 s → 55 s), `10769`, `13762`, `2654`, new `11889`, `13887`, `5572`, `1902`, `9002` |
| checker timed out at 300 s | 11 (`1340`, `1603`, `2313`, `2397`, `2627`, `10781`, `11623`, `12698`, `13035`, `15491`, `15615`) |
| rejected: classes that need data values | 6 (`178`, `7901`, `8006`, `9557`, `10321`, `11016`) |
| rejected: role chains | 3 (`394`, `541`, `6934`) |
| rejected, no longer a time-out | 2: `15672` (a root node fails a GCI with a `∀` on the left; a few graphs fail pairwise blocking), `9024` (pairwise blocking and GCIs at deep nodes; 99 of 329 graphs accepted, rows left without witness) |

All five empty-label rejections of 6f are accepted. The rejections of
`15672` and `9024` were not traced to the end (certificate directories are
deleted after each run); the positive half of both was accepted before and
HermiT-free evidence of a wrong answer was not found, so they are recorded as
writer/blocking gaps (the port's blocking is not pairwise, obligation O-B3),
not as counterexamples. Unfolding blocked children of roots as well
(`573776e3`) changed neither. The positive half was not re-run (15 of 33,
section 6e).

## 7j. Fifth session (2026-11-29)

* **Empty individual labels (item 1): fixed in the writer.** Nominal nodes
  flagged `PRF_SYNCHRONIZEDBACKENPROCESSINGDELAYING` take their label from
  the algorithm's backend replay (`native_nominal_backend_replay`: the cached
  full concept set, asserted and deterministic cached concepts, the own
  nominal) and their links from its cached neighbour roles; every nominal
  node also gets its ABox role assertions as links (with the neighbour
  expansion blocked by the backend synchronization they are not installed
  in the graph). `ht_cert_write_fixpoint` now takes the replay map (call in
  `completion/u02.rs`). Untrusted like the rest of the writer. Effect:
  `ore_ont_11889` accepted (580 of 581 graphs); the others: section 6g.
* **Test-root blockers (item 4): handled in the writer, no Lean change.** A
  node blocked by a root is written unblocked with the root's label, `Self`
  roles and lateral links, plus one copy of every unblocked child of the
  root, each blocked by that child (blocker of length 2, its parent the root,
  whose label must equal the copy's parent's: the checker tests this).
  `selfloop-parent-block` is now accepted (3 of 3 graphs); `w2` still
  accepted.
* **Checker speed (part of item 2), proofs unchanged except one:**
  (a) the driver's label table was a map from nodes to sets, and every
  insertion copied the shared inner set (quadratic per node); now one flat
  set of (concept, node) pairs. (b) The driver checks the graphs first and
  decodes and checks the finite structures only if the graphs alone do not
  certify the claim (`ore_ont_11889`: 202 s → 36 s). (c) `iterR` (the
  super-role iteration inside the proved `chkRoles`) stops at its fixpoint
  instead of always running `2|H|+2` rounds; `iterR_sound`, `iterR_mem`
  re-proved; `#print axioms` of `fg_nonsub`, `fg_sat`, `fg_consistent`,
  `checkNegG_sound`: `propext`, `Classical.choice`, `Quot.sound`.
  The port-label (Hintikka) check of item 2 is **not built**: it needs a new
  soundness theorem (truth lemma in one direction over labels, with
  defaults for absent atoms) and the terminology link from the port's
  absorbed concepts; the remaining cost is the full truth table over the
  closure at every node.
* **Not started this session:** role chains in the graph checker (item 3),
  the positive-checker search (item 5), saturation-answered classes and
  datatypes with a fixed map (item 6).

### 6h. Graph certificates and certified mode on the 40 corpus ontologies (sixth session)

Writer of commit `63af054c` (`km9`), checker `chk9` (proofs of `d8927dc8`:
pairwise or optimized blocking; driver with the lazy-unfolding repair of
section 7k); 120 s `km`, 300 s checker, 4 ontologies at a time on CPUs 36–47
(table `results-2026-11-28/graph-cert-40-session6.tsv`, script
`tests/konclude-ht-cert/graph40-one8.sh`).

| outcome (33 answered) | ontologies |
|---|---|
| negative half accepted | **11** (unchanged): `2228`, `10769`, `11291`, `11889`, `13762`, `13887`, `1902`, `2654`, `4827`, `5572`, `9002` |
| checker timed out at 300 s | 13: the 11 of 6g and now `15672`, `9024` (the repair variants cost time) |
| rejected: classes that need data values | 6 (`178`, `7901`, `8006`, `9557`, `10321`, `11016`); `7901` is down to 2 classes without a witness (`Score`, `UnificationXref`; 97 of 99 graphs accepted) |
| rejected: role chains | 3 (`394`, `541`, `6934`) |

`15672` and `9024` without a time limit (900 s): `15672` 96 of 180 graphs
accepted (was 0), 16 classes without a witness and 3 unseparated pairs left;
the remaining rejected graphs fail GCIs at the fresh children of the repair
(a fresh node needs successors of its own, e.g. `∃`-consequences of its
atoms) or optimized blocking at a few nodes. `9024`: 101 of 329 graphs
accepted (was 99), 34 classes without a witness, 5 unseparated pairs; graphs
fail range-like GCIs `⊤ ⊑ ∀r.C` and the transitive-role condition. So item 1
is traced and its two causes are handled (one proved, one by an untrusted
repair that is checked), but neither ontology is accepted yet.

**Certified mode** (`km classify --certified ONT`, `engine/src/bin/km.rs`,
`certified_classify`): a child `km classify --route ht_bridge --iris full`
with `KM_HT_NO_SATURATION=1 KM_HT_CERT_GRAPH=1` writes the graphs; the
negative checker (`KM_CERT_NEG_CHECKER`) and the positive checker
(`KM_CERT_POS_CHECKER`) run on the source and the answer; the JSON answer is
printed only if both exit 0, otherwise stdout stays empty, the reason goes to
stderr and the exit code is 4 (fail-closed). Options other than the ontology
are refused, so the printed bytes are exactly the checked answer. Corpus run
(600 s per ontology, 3 at a time; `results-2026-11-28/certified-40-session6.tsv`,
script `tests/konclude-ht-cert/certified40-one.sh`): **8 of the 33 answered
ontologies are published certified** (both halves accepted: `2228`, `2654`,
`10769`, `11291`, `1902`, `9002`, `13762`, `4827`); 17 hit the 600 s limit
(the 11 negative-half time-outs of 6g, and `11889`, `13887`, `394`, `6934`,
`8006`, `11016`, where the two checkers together take longer), 8 are refused with exit 4 (`5572`: positive half rejected; `7901`: both;
`10321`, `15672`, `178`, `541`, `9024`, `9557`: negative half rejected), and the
7 inputs the bridge does not answer are refused as well. In every certified
case the printed answer is byte-identical to the plain bridge answer.
Overhead: the plain bridge takes 0.02–0.09 s on these 8 ontologies; certified
0.6 s (`10769`) to 397 s (`4827`; negative 63 s, positive 334 s), median about
28 s. Writing the graphs costs almost nothing (child classify 0.03–0.30 s);
the cost is the checkers (full truth tables in the negative half, proof search
in the positive half).

## 7k. Sixth session (2026-11-29): `15672` and `9024` traced

**No wrong answer.** Both rejections come from two ways in which the port's
finished graphs differ from what the checker expected, not from a wrong
published answer (both answers agree with the default `km` route; the
positive halves were accepted before; the mini inputs below give the right
answer in every variant tried, `m1`..`m11`, `$HOME/tmp/konclude-refine/mini`).

1. **The port's blocking is Konclude's optimized blocking, not pairwise.**
   `is_label_concept_optimized_blocking` (`completion/u19.rs`) is the B1–B5
   test of Horrocks and Sattler's optimized SHIQ blocking: the blocker may be
   the blocked node's own parent (`15672`: `[20,27,57]` blocked by `[20,27]`)
   or a node under another parent (`[20,27,56]` by `[20,26]`). The pairwise
   check (`chkPair`) rejects these. **Fixed in Lean** (no writer change):
   `Cert/NOCheck.lean` checks the a-path conditions of the proof doc's
   `NOFinal` (`NOModel.lean`, Konclude's optimized blocking with nominals):
   for every directly blocked node `y = x ++ [k]` with blocker `w`, B2 (every
   `∀S.f` of `w` reaching back over `y`'s incoming role holds at `x`, with
   transitive retargets), B3 (`≤ n S.c` at `w`: `x` lacks `c`, or fewer than
   `n` other `S`-neighbours of `w` have `c`), B4 (every generating concept of
   `w` met by `x` or by `n` neighbours of `w` other than its parent), and a
   blockable parent; B1 and clash freedom hold by construction (a blocked
   node's label is its blocker's). `nofinal` proves `NOFinal … (fun _ => False)`
   (the c-path is never used); `NCore` (in `NFCheck.lean`) factors the
   blocking-free fields of `NFinal` out of the old proof so both checks share
   them. `checkG = check ∨ checkO`; `checkNegG` now uses it
   (`fgG_nonsub`, `fgG_sat`, `fgG_consistent`, `checkNegG_sound`;
   `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`).
   Writer: a node blocked by a test root or a blocked child of a root is
   still unfolded one step (a blockable parent is needed); blocked children
   of the blocker are now copied as blocked by their own blockers instead of
   skipping the unfolding (`9024`: `[0,8]` blocked by `[0,1]`).
2. **Lazily unfolded definitions.** For `A ≡ ∀S.D ⊓ P` the port keeps `A` as
   a `CCEQ` concept with no reverse rule: a node with `P` and no
   `S`-neighbour never gets `A` (it gets only the partial-equivalence
   marker), and Konclude refutes the candidate `A` by model merging in the
   KP-set analysis, not in the graph (`BRIDGE-KPSET-SKIP … propagated-false`).
   So the written graph fails the GCI `∀S.D ⊓ P ⊑ A` at such nodes (`15672`:
   `agent-driven-role ≡ ∀classifies.rational-agent ⊓ role`). Minimal input
   `m1`: `ADR ≡ ∀classifies.RA ⊓ Role`, `C ⊑ Role`, `a : Role`; the port
   answers correctly (`C ⋢ ADR`), every graph was rejected. **Handled in the
   untrusted driver** (`repairOnce` in `KMHTModelCertCheck.lean`), two
   variants per graph, each checked by the proved `checkG` like any graph:
   (a) a failing GCI whose right side is a conjunction of atoms adds those
   atoms at the node (the defined class by its definition, as lazy unfolding
   means); (b) at test roots, a failing GCI with a vacuous `∀S.D` on the left
   gets a fresh `S`-child that refutes `D`: blocked by an existing node
   without `D` that has the atoms the node's universals force (below a
   blockable node), or a copy of such a node whose children are blocked by
   the original's children (below a root), or an empty node. `m1` is now
   accepted.

Results after the fix: section 6h.

### 7l. Open after the sixth session

* Items 1 and 6 done (above). Not started this session: the port-label
  (Hintikka) negative check (item 2: needs a one-direction truth lemma over
  partial labels and the terminology link; it is now also what would remove
  the lazy-unfolding repair, since partial labels need no value for defined
  classes), role chains in the graph checker (item 3: `T.chains = []` is a
  hypothesis of `nmodel_of_final` and `nomodel_of_final`), the positive search
  (item 4), datatypes with a fixed map and saturation-answered classes
  (item 5; `7901` is down to two classes needing values).
* The repair of section 7k leaves fresh nodes without successors of their
  own; graphs whose fresh node needs `∃`-consequences stay rejected
  (`15672`). A port-side fix would be to run, in certificate mode, the probe
  `C ⊓ ¬A` for each candidate `A` refuted by model merging, so the graph with
  the refuting successor is written by the port itself.
* The certified mode has no time budget of its own; the caller bounds it.

### 6i. Seventh session (2026-11-29): speed of both checkers, certified mode again

Binaries: writer `km14` (commit `c8ded63a` + the certified-mode change of
`08f50819`), negative checker `chk13` (`c8ded63a`), positive checker `pos14`
(`08f50819`). Negative half alone: 120 s `km`, 300 s checker, 4 at a time on
CPUs 36–47 (`results-2026-11-28/graph-cert-40-session7.tsv`). Certified mode:
600 s per ontology, 3 at a time, `KM_REF_THREADS=3`
(`results-2026-11-28/certified-40-session7.tsv`, script
`tests/konclude-ht-cert/certified40-one.sh`).

**What was slow and what changed** (all proofs re-checked, `#print axioms`
`propext`, `Classical.choice`, `Quot.sound` for `checkNegF_sound`,
`checkNegL_sound`, `FG.lzOK_checkG`, `checkPos_sound`):

1. *Negative half, outer loop cubic in the signature.* `checkNegG` looked every
   class name up linearly in the signature for every pair (rows × classes ×
   classes) and recomputed the class names per row. `checkNegF`/`checkNegC`
   (`Cert/NegFast.lean`): names indexed by an untrusted map whose answers are
   re-checked against an array equal to the signature list; witnesses come from
   an untrusted index and are re-checked (unblocked node of an accepted graph
   with the atom); per row only the atoms of one witness are visited (a class
   whose atom is absent there is separated by that witness). This needed the
   atoms of a node to be listable: `FG` now has `atm` (atoms) and `tabO` (the
   rest), `FG.tab` is a definition; all earlier proofs unchanged.
2. *Negative half, the label table.* The graph check re-verified a table over
   the whole closure at every node (closure × nodes per graph).
   `Cert/NLazy.lean`: the table is *defined* by evaluating the concept over
   the graph (`FG.lazy`, `evL`), so it agrees with one evaluation step by
   definition (`lazy_eval`) except at `Self` concepts (checked); per node only
   the GCIs remain, indexed by an atom the left side needs (`key`: a GCI whose
   left side needs an atom the node lacks holds there), plus the NN condition
   on the closure's number restrictions at nominal nodes and the
   transitive-role condition on its quantifiers (only with transitive roles);
   per blocked node the optimized-blocking conditions on the closure's
   quantifiers (other concepts satisfy them trivially, `optC_of`), or pairwise
   blocking as before. The closure-only conditions are checked once for all
   graphs (`lzGlob`). `lzOK_checkG`: the cheap check implies the full
   `checkG` of the lazy graph, so `fgG_nonsub`/`fgG_sat`/`fgG_consistent`
   apply unchanged; `checkNegL_sound` gives `NegExact`. The driver builds no
   table any more (atoms and `Self` roles only).
3. *Writer: local names instead of IRIs* on large inputs. When the frontend
   runs as a subprocess or the tableau runs in a child process (`spawn_ht`),
   the certificate writer never received the frontend's name map and wrote
   internal local names, which the checker cannot resolve (`ore_ont_2397`:
   every class without a witness). The map is now set on every frontend path
   and left in the certificate directory (`iri-map.json`) for child processes.
4. *Driver*: the super-role lookup computed its default (`supsOf`) eagerly on
   every call; one graph check per variant instead of two.
5. *Positive half, the replay.* `check` looked the internalised TBox up with
   `(tboxCE O)[k]?`, recomputing the whole internalised TBox at every `gci`
   step. `RefCert.Ctx` carries the TBox and the axioms as arrays with proofs
   that they are the source's lists; `checkPosC_sound`, `checkPos_sound`
   re-proved. `ore_ont_4827`: 334 s → 21 s (search 1.2 M steps).
6. *Positive half, the search (untrusted)*: rule partners indexed (clash
   partners by variable and concept hash, rule partners by variable, RBox
   axioms by position), the unindexed search as fallback, goals in parallel
   (`KM_REF_THREADS`). Certified mode runs both checkers at the same time.

**Negative half alone** (33 answered): 11 accepted (the same 11 as in 6h),
now all but one in under 4 s (`11889` 97 s → 1.0 s, `13887` 112 s → 1.0 s,
`4827` 63 s → 3.6 s; `13762` 109 s, accepted by finite structures because the
graph route declines role chains); 10 time out at 300 s (`1340`, `2313`,
`2397`, `2627`, `10781`, `11623`, `15491`, and `12698`, `13035`, `15615`,
which have role chains and so fall back to the slow finite structures); 12
rejected (data values: `178`, `7901`, `8006`, `9557`, `10321`, `11016`; role
chains: `394`, `541`, `6934`; `15672`, `9024`, `1603`: graphs failing as in
7k, no longer time-outs). No rejection showed a wrong answer.

**Certified mode** (33 answered; both checkers at the same time; final run
with the ABox-free search of point 7, `pos15`, commit `d8d5025c`,
`results-2026-11-28/certified-40-session7b.tsv`; the run before it,
`certified-40-session7.tsv`, had 9):

| outcome | ontologies |
|---|---|
| published certified (both halves accepted) | **11** (was 8): `2228`, `2654`, `10769`, `11291`, `1902`, `9002`, `13762`, `4827`, new `5572`, `11889`, `13887` |
| refused, negative half rejected (positive accepted) | 7: `10321`, `178`, `9557`, `541`, `15672`, `9024`, `1603` |
| refused, both rejected | 1: `7901` |
| 600 s limit (negative half) | 14: `394`, `13035`, `11016`, `8006`, `6934`, `11623`, `1340`, `15615`, `10781`, `2313`, `15491`, `2397`, `12698`, `2627` |

Positive half where it finished: 18 of 19 accepted (only `7901` rejected, one
claim without a proof, as before). Overhead on the 11 certified: plain
bridge 0.02–0.13 s, certified 0.16 s (`11291`) to 110 s (`13762`, finite
structures), **median 1.0 s** (was 28 s); `4827` 397 s → 21 s.
Every certified answer is byte-identical to the plain bridge answer.

7. *Positive search without the ABox* (untrusted): for a consistent input
   without nominals the ABox cannot matter for a class claim, so the search
   first starts without the individuals (the proof is checked from the goal
   facts alone either way), then with them. `11889`: more than 600 s → 2.6 s.

**What is left slow.** Negative half: per blocked node the optimized-blocking
conditions evaluate every quantifier of the closure at the blocker (`2397`:
15.5 k blocked nodes, 4.5 k distinct blockers in 3000 graphs); a relevance
filter by role (a quantifier whose role is unrelated to the blocked node's
incoming role and to the blocker's parent satisfies B2–B4 without
evaluation) is the next step; decoding 78 k graph files (`2627`) costs
minutes by itself. Positive half: no time-out left where the negative half finishes.

### 7m. Open after the seventh session

* **Item 1 (port-label check)** was replaced by the table-free check of 6i:
  it removes the label table (the dominant cost) without a terminology link,
  because the labels are *defined* by evaluation over the source translation.
  It does not remove the lazy-unfolding repair of 7k (the repair is still
  needed for graphs where the port refuted a defined class by model merging),
  and the port-side fix (an explicit `C ⊓ ¬A` test per candidate ruled out by
  model merging, in certificate mode) is not built.
* **Negative-half time-outs (10)**: optimized-blocking conditions over all
  quantifiers of the closure per blocked node (role-relevance filter is the
  next step, see 6i); role-chain inputs (`12698`, `13035`, `15615`) fall back
  to the finite structures, which are slow.
* **Role chains (item 3)** and **datatypes / saturation-answered classes
  (item 4)**: not started this session (`T.chains = []` is still a hypothesis
  of `nmodel_of_final`/`nomodel_of_final`).
* **Build environment.** The shared package cache's `plausible` was
  re-cloned without its build on 2026-11-29 22:43 (not by this worktree; no
  `lake` command was run here). Plausible (same revision `86210d4`, as pinned)
  is built privately in `/mnt/data1/leechuck/km-work/plausible-build` with
  package name `plausible` (setup JSON per module, so the C symbols are
  `initialize_plausible_*`); `tests/konclude-ht-cert/build/gen_setup.py`
  points there.

### 6j. Eighth session (2026-11-30): negative-half speed, what the time-outs really are

Binaries: writer `km17` (commit `190c5dcf`; certificate output unchanged by
default), negative checker `chk21` (`190c5dcf`), positive checker `pos15`.
Certified mode as in 6i (600 s, 3 at a time, `KM_REF_THREADS=3`):
`results-2026-11-28/certified-40-session8.tsv`. Negative half alone on
single ontologies: `tests/konclude-ht-cert/neg-one-s8.sh` (600 s, with a
time stamp per progress line).

**Profile first.** Stack samples (gdb) of the seventh-session checker on
`2397`: 100 % in `optC` → `evL` (the blocking conditions at the blocker).
After each fix the next cost showed up; in order:

1. *Role-relevance filter for optimized blocking* (`Cert/NLazy.lean`,
   `optC_skip`, `optY_optC`). At a directly blocked node `y` with blocker
   `w`, a quantifier `Q S.d` whose role `S` is neither in `relL y` (super-roles
   of the inverse of `y`'s incoming role, and of transitive roles below them)
   nor in `parL w` (roles by which `w`'s parent is a neighbour of `w`) meets
   B2–B4 without evaluation: B2 and B3 hold by their first disjunct, and for
   B4 the neighbours of `w` other than its parent are all its `S`-neighbours,
   so the evaluation of `Q S.d` at `w` already gives the count
   (`oSuccs_lazy`). `lzOK` calls `optY`, which skips such quantifiers by two
   hash lookups. Non-vacuity: `Cert/NLazyRelNV.lean`
   (`optC_skip_nonvacuous`, `transOK_rel_nonvacuous`).
2. *Transitive-role condition* only for quantifiers whose role is a
   super-role of a transitive role (`transRel`, `transOK_rel`); `lzOK` takes
   the filtered list `qt` (`11623`: 26 transitive roles).
3. *Super-role table* checked once per role of the signature (`roleOK`, in
   `lzGlob`, set `good`) instead of once per edge of every graph
   (`supsOf` was recomputed per node; `11623`).
4. *Accepted graphs re-checked once* (`checkNegC_lazy_sound`,
   `checkNegC_nil_sound`): the driver computed `goodLazy` twice (once with
   the written finite structures, once with all of them).
5. Driver (untrusted): the witness index was built with `push` on a shared
   array (quadratic; `2397` 214 s → 25 s); `repairOnce` only looks at GCIs
   indexed by an atom of the node; the rejection reason (`why`, a full
   closure check) is computed for the first 25 rejected graphs only;
   repairs stop once 20 rejected graphs got none that helped.

All proofs re-checked; `#print axioms` gives `propext`, `Classical.choice`,
`Quot.sound` for `lzOK_checkG`, `optC_skip`, `checkNegC_lazy_sound`,
`checkNegC_nil_sound`, `checkNegF_sound`, `checkNegL_sound`.

**Negative half alone, after the fixes** (single runs, 600 s):

| ontology | before (6i) | now |
|---|---|---|
| `2627` (no roles, 39 k graphs) | over 300 s | **accepted, 420 s** |
| `2397` | over 300 s | graph part 90 s, all graphs read; 3368 of 6283 accepted, the rest rejected (below), so it falls back to the finite structures, which time out |
| `11623` | over 300 s | **rejected in 240 s** (37 classes without a witness) |
| `2313`, `15491` | over 300 s | still over 600 s: almost every graph rejected, each graph large (`2313`: 2000 nodes, the whole ABox) |
| `4827`, `13887` | 3.6 s, 1.0 s | 2.1 s, 0.8 s (still accepted) |

**Certified mode** (`certified-40-session8.tsv`): unchanged at **11 of 33**
published certified (the same 11), 8 refused (the same 8, all with the
positive half accepted except `7901`), 14 at the 600 s limit. Every
certified answer is byte-identical to the plain bridge answer. `2627` and
`11623`, whose negative half alone now finishes (420 s, 240 s), still do not
finish in certified mode even alone with a 1500 s limit
(`tests/konclude-ht-cert/certified40-one.sh` with the limit raised); the
certified-mode stderr says nothing before the kill, so whether the
positive half or the certified writer run is the slow part was not traced.

**Why the remaining graphs are rejected (no wrong answer found).** The
rejections are not slowness any more but three shapes of the port's graphs
that the evaluation-based check does not accept:

* *Nodes left unexpanded by the satisfiable-expansion cache* (`2397`:
  `Artery` nodes with no successor although `Artery ⊑ ∃…`). Konclude marks
  such a node `PRF_SATISFIABLECACHED` and never expands it; the certificate
  graph then fails the GCI there. `KM_HT_CERT_NO_SATCACHE_BLOCKING=1` turns
  only this cache blocking off (writer change, opt-in): `11623`'s graphs then
  fail on the transitive-role condition instead, and `2397`'s writer run
  goes from 26 s to more than 300 s, so it is not the default.
* *Accidental truths.* The check evaluates every closure concept at every
  node and requires the blocking and transitivity conditions for all of
  them; the port only keeps them for concepts actually in its labels. In
  `2313` a blocker evaluates `∃r.A` to false only because its own
  neighbours lack `A`, and B2 then forbids `A` at the blocked node's parent
  (`optimized blocking fails`); in `11623`/`15491` a `∀S.D` that holds by
  evaluation is not propagated along a transitive sub-role (`transitive role
  condition`). Both go away only with the port-label check (item 2 of 7l:
  one-direction truth lemma over the port's partial labels).
* *Lazily unfolded definitions* (7k), unchanged.

### 7n. Open after the eighth session

* **Port-label (Hintikka) negative check** is now the main item: it is what
  the remaining rejections of `2313`, `11623`, `15491`, `2397` (and
  `15672`, `9024`, `1603`) need. The port-side `C ⊓ ¬A` probe for candidates
  refuted by model merging was not built.
* **Role chains** (`12698`, `13035`, `15615`, and `394`, `541`, `6934`):
  not started; the graph route still declines them.
* **Datatypes / saturation-answered classes** (`178`, `7901`, `8006`,
  `9557`, `10321`, `11016`): not started.
* **Speed still missing**: the lazy evaluation is unmemoised (`evL`
  re-evaluates nested concepts per call); a memoised evaluator proved equal
  to `evL` would cut the per-node GCI cost on `2313`/`15491`. Decoding the
  graph JSON is about 8 ms per graph (`2627`: 300 s for 39 k graphs).

## 7c. `--export-model` panic

`model_export.rs` indexed past the element list when harvested bridge
components disagree (seed-1 inputs 0127, 0138, 0144, 0186). The writer now
declines such a raw model (status `declined`) and the cell test is bounds
safe; test `engine/tests/export_model_edge_bounds.rs`. The root cause (which
harvest step produces an index past the merged element list) is not found.

## 8. Reproducing

```
# checker
cd lean && lake build km-ht-model-cert-check
# producer (certificate mode)
KM_HT_NO_SATURATION=1 KM_HT_CERT_DIR=$D km classify --route ht_bridge --iris full IN.ofn > $D/cl.json
echo '{"kind":"model","format":"km-model-v1","status":"none"}' > $D/none.jsonl
lean/.lake/build/bin/km-ht-model-cert-check IN.ofn $D/none.jsonl $D/cl.json $D/fix-*.jsonl
```
