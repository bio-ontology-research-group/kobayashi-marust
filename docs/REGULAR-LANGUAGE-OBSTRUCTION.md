# An admitted role hierarchy with a nonregular word language

The existing Lean regularity predicate accepts a six-role hierarchy whose
A-word language is not regular. The new proofs establish this in Lean's
kernel, using an exact balanced-word test and an infinite family of distinct
deterministic-automaton states. Consequently, a total exact finite-word-
automaton compiler for **every** currently `Regular` hierarchy cannot be the
missing completeness construction.

This result does not prove that ontology reasoning is undecidable. It changes
neither production admissibility nor the `Regular` predicate, and it does not
claim that the existing guarded chain encoding gives incorrect answers.

## The matching source and OWL input

The hierarchy has four axioms over six distinct roles:

```text
P     ⊑ A
Q     ⊑ B
C B C ⊑ P
A D   ⊑ Q
```

The formal source is
[`RegularLanguageObstacle.lean`](../lean/ContextCalculus/SROIQ/RegularLanguageObstacle.lean),
with A, B, C, D, P, Q represented by positive role indices 0 through 5. The
[`OWL functional-syntax fixture`](../lean/testdata/regular-language-obstruction.ofn)
contains precisely those four inclusions and declarations of the six named
properties. The correspondence is explicit and manually reviewed; this report
does not add a parser-correspondence theorem.

`accepted_regularity` proves `regularB ontology = true` by kernel reduction.
`regular` derives the existing semantic order predicate through
`regularB_iff`. The relation requiring B,C below P and A,D below Q, with the
inverse-left pairs, explains why this check accepts: no strict edge cycle or
reverse unary path is present in the two checks considered separately.

## Exact language proof

For natural numbers i and j, define the word

```text
slice(i,j) = C^i A (D C)^j.
```

`gen_slice_iff` proves, for **all** i and j,

```text
Gen ontology (slice i j) A  ↔  i = j.
```

Here `Gen` is the existing inductive role-word language, with unary hierarchy
closure and inverse rules. This is an exact slice result, not the insufficient
claim that a language merely contains a nonregular subset.

The necessary direction uses integer weights:

```text
A = P = 0
B = Q = D = -2
C = 1
weight(inverse R) = -weight(R).
```

Every unary inclusion preserves weight, and every chain body has the same
summed weight as its head, including flipped rules. `gen_weight` proves that
every generated word has its head's weight. A slice has weight i-j, while A
has weight zero, so an accepted slice requires i=j.

For sufficiency, `wrap` proves that an A-word w yields the A-word C w D C:
first use A D ⊑ Q ⊑ B, then C B C ⊑ P ⊑ A. Starting from the one-letter
A-word and repeating this construction yields every balanced slice.

[`RegularLanguageObstacleDFA.lean`](../lean/ContextCalculus/SROIQ/RegularLanguageObstacleDFA.lean)
then proves:

* `prefix_states_injective`: any deterministic automaton recognizing the
  exact A-language must reach different states after every two distinct
  prefixes C^i and C^j. The suffix A(DC)^i distinguishes them by `gen_slice_iff`.
* `no_finite_dfa`: no such automaton has a finite state type.
* `language_not_regular`: nonregularity using Mathlib's standard
  `Language.IsRegular` predicate.
* `accepted_nonregular_language`: the same fixed hierarchy satisfies the
  current `Proc.Regular` predicate and has that nonregular role language.

All audited endpoints depend only on `propext`, `Classical.choice`, and
`Quot.sound`. There is no `sorryAx`, unchecked native-decision axiom, or
unproved language-regularity premise.

## Current predicate, W3C text, and original SROIQ assumptions

These three boundaries must remain distinct.

The current `RegOrder` in
[`RegularCheck.lean`](../lean/ContextCalculus/SROIQ/RegularCheck.lean)
requires an irreflexive, transitive, inverse-left-compatible order; a strict
pair must not contradict a reverse unary hierarchy path. Chain-shape
requirements apply to bodies of length at least two. `needOf` adds no strict
pairs for singleton inclusions. The transitive closure of strict dependencies
therefore does not include ordinary unary hierarchy edges.

The printed [W3C OWL 2 Structural Specification, second edition, section 11.2](https://www.w3.org/TR/owl2-syntax/#Global_Restrictions_on_Axioms_in_OWL_2_DL)
has those same property-order conditions on this ordinary-role fragment. No
omitted bullet was found that requires mixed closure of strict chain edges
and unary hierarchy edges. [Section 3.4](https://www.w3.org/TR/owl2-syntax/#Imports)
defines axiom closure as imported axioms with anonymous individuals standardized
apart, not closure under logical consequences. This comparison with the W3C
text is source review, not a formalization of the entire W3C specification.

By contrast, [Horrocks, Kutz and Sattler, The Even More Irresistible SROIQ,
KR 2006, Definition 2](https://www.cs.ox.ac.uk/people/ian.horrocks/Publications/download/2006/HoKS06a.pdf)
applies its order restrictions to every role inclusion, including ordinary
single-role inclusions, apart from the stated special cases. Here P ⊑ A and
Q ⊑ B require P < A and Q < B. Together with A < Q and B < P from the chains,
these force the cycle P < A < Q < B < P. This example is therefore outside
that original SROIQ hierarchy condition.

Thus the discrepancy is between the printed W3C bullets and the stronger
hypotheses of the original automaton construction; it is not an identified
missing W3C check that can be silently inserted. Handling equivalent or
inverse-symmetric roles also requires a justified normalization, so making
all unary inclusions strict is not a general compatibility-safe repair.

The retrieved [W3C errata page](https://www.w3.org/2001/sw/wiki/OWL_Errata)
shows no listed repair for this issue; its displayed last edit is 2014-08-05
and it directs readers to mailing-list discussions for unprocessed reports.
The [2008 working-group correction](https://lists.w3.org/Archives/Public/public-owl-wg/2008Sep/0277.html)
found during review adds inverse compatibility, which KM already checks; it
does not address mixed hierarchy closure. This is not an exhaustive claim
about all subsequent discussions.

The Rust source
[`frontend/conformance/roles.rs`](../engine/src/frontend/conformance/roles.rs)
(lines 107–135 at the recorded baseline) has the same separation: it traverses
the strict chain-dependency graph and checks reverse reachability in the unary
hierarchy, without interleaving unary edges into the strict traversal. No Rust
implementation was changed for this investigation.

## Observed behavior of the existing classifier

The recorded existing debug binary was invoked on one CPU, with a 3 GiB
address-space limit per process and a 30-second wall-clock timeout:

```text
km classify --lines lean/testdata/regular-language-obstruction.ofn
```

It exited with status 0 in approximately 0.018 seconds, wrote no stderr, and
printed:

```text
CONSISTENT 1
DROPPED 0
```

This shows that this binary accepted this role-only fixture and returned a
consistency result rather than a conformance refusal. The result itself is
correct: interpreting every role as empty satisfies the four inclusions.
There are no class restrictions demanding recognition of the problematic
word language, so this run neither exposes a wrong answer nor validates a
complete algorithm for arbitrary uses of the hierarchy. The binary's hash
is recorded; it is not asserted to have been built from this isolated
worktree's source. The address-space limit is inherited per process, not a
measured aggregate peak-memory bound.

## Reproduction and scope

Evidence is in
[`results/goal-audit/regular-language-obstruction/`](../results/goal-audit/regular-language-obstruction/README.md):
source and fixture hashes, the pinned toolchain/dependency baseline, successful
axiom reports, and exact classifier stdout, stderr, limits, status, and binary
hash. No native binary is included.

```sh
python3 results/goal-audit/regular-language-obstruction/verify.py
python3 results/goal-audit/regular-language-obstruction/verify.py --compile
```

The first command checks hashes and recorded axiom reports. The second also
compiles only the two new proof modules using the existing dependency cache,
one thread and private outputs. It does not invoke Lake or a native build.
These modules have not been added to the frozen release-gate worktree or
changed its production paths.

The earlier four-role raw-stack obstruction is a different example: it proves
infinite raw stacks, while its possible finite initial-language automaton was
only explored empirically. The result here is stronger and specific to this
six-role example: even the initial word language has no exact finite automaton.
A continuation abstraction or other future decision construction must respect
that boundary. The full reasoning-completeness goal remains open.
