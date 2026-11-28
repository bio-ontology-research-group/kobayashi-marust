# Rust refinement of the Konclude-port hypertableau

Goal: tie the Rust code of `engine/src/konclude_ht/` (entry
`konclude_ht::bridge`) to the Lean results of
`docs/KONCLUDE-HT-ALGORITHM-PROOF.md`, so that what the Rust publishes is
covered by machine-checked theorems.

Status (2026-11-28, first session, branch `goal/konclude-refine`): method
chosen (section 1); the **model certificate** for the negative half of a
published classification is proved and runs end to end (section 3); the
refutation certificate for the positive half is designed, not built
(section 4).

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
  nodes neither merged, purged nor indirectly blocked; directly blocked
  nodes folded onto their blocker; classes = positive named concepts of the
  label; individuals from `__nom__` concepts; edges = node links, Self
  loops, closed under the RBox rows of the bridge.

Results: section 6.

## 4. Refutation certificates (positive half): design

Not built yet. The plan, so that the next session can start:

* Calculus checked: the port's own terminology, not the source. A
  certificate has two parts.
  1. *Terminology link*: the encoded terminology (local rules
     `triggers ⇒ consequent`, domain rules, RBox, automata as fresh atoms)
     with, for every fresh atom, the source class expression or automaton
     state it stands for; the checker verifies that every rule is a source
     entailment of a small fixed shape (`absorb` and `chElim` shapes of
     `Absorption.lean`, `QAbsorb.lean`, `RChain.lean`). This discharges
     obligation 6 per run.
  2. *Closed tree*: per closed test, the sequence of rule applications of
     `XStep`/`NStep`/`RStep` (node, rule, premises, conclusion, branch
     index), with clashes at the leaves. DDB backjumping: an alternative
     skipped by a backjump gets the subtree of the alternative that was
     explored, which the checker replays again (valid exactly when the
     clash did not depend on the choice, which is what the port's dependency
     sets claim). Semantic branching: the negated earlier alternative is an
     ordinary fact of the later branch. Caches: an unsat-cache hit is a
     reference to an earlier certified subtree.
* Checker: executable step function over finite fact sets, soundness of
  each step from `XSoundness`/`NSearch` (`n_inconsistent_of_closes`), then
  `owl_n_*` for the OWL statement.
* Producer: the port already records dependency track points for every
  fact; a trace hook at `addConceptToIndividual` / link install / merge /
  branch creation writes them.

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
| port-fixes points (side candidate, level+1, functional arm) | termination/completeness only; a wrong decision there shows up as a missing subsumption, which the model certificate catches | covered per run for answers |

## 6. Results

(see below; updated as runs finish)

## 7. Counterexamples

(none yet)

## 8. Reproducing

```
# checker
cd lean && lake build km-ht-model-cert-check
# producer
KM_HT_CERT_DIR=$D km classify --route ht_bridge --iris full --export-model $D/export.jsonl IN.ofn > $D/cl.json
lean/.lake/build/bin/km-ht-model-cert-check IN.ofn $D/export.jsonl $D/cl.json $D/fix-*.jsonl
```
