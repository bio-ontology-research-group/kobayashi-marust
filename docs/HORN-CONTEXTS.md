# Horn contexts: soundness and completeness

This is the argument for `engine/src/horn_contexts`. Since release 2.1.5 the default route starts it by itself for an input its default settings cannot do
(`orchestrate/handoff.rs`, docs/LARGE-ONTOLOGIES.md); `KM_HORN_CONTEXTS=1` tries it first on every input, `KM_HORN_CONTEXTS=0` never uses it. It is a written proof, not a Lean one. Nothing is published unless the
proved rows (lower bound) and the rows in the checked models (upper bound) are the same for every class; otherwise KM takes its ordinary route.
Steps that only choose what to try next (order of alternatives, look-ahead, names to avoid, sharing order) are not argued: their result is checked.

Clause shapes (H): `A→B`, `A1&..&An→B` (B may be false), `Q→∃f:r^±.{fills}`, `X(s)&r(s,t)→D(t)`, `X(t)&r(s,t)→D(s)`,
`r→C(s)`, `r→C(t)`, role inclusions, inverses, disjoint roles. "Protected" atoms = named classes (and any atom used outside H).
Everything else is treated in sections 5 and 6 or refused by `clauses.rs::convert`.

## 1. Simplification (`simplify.rs`). Every step keeps, for every class A, the protected atoms in the least model of H + A(a), and whether it clashes.
- Unary cycles: members are equivalent. Merge.
- Dead: an atom with no producer is never derived; clauses with it in the body never fire. An unprotected atom without consumer is dropped.
- Single unary producer p of q (and no other producer): q is derived exactly where p is. Merge.
- Single unary consumer q→c, no other use of q: q is only ever used to give c. Replacing q by c derives c in the same places.
- All producers and consumers unary: replace by the compositions p→c (resolution; q itself is not asked for).
- Equal consumers: partition P of atoms; a~b only if both unprotected and for each consuming clause of a there is one of b of the same
  shape with ~-equivalent head (for conjunctions: the SAME other body atoms), and vice versa. Claim: if the merged set derives class [d] at
  an element then the original derives some d'~d there. Induction over derivations; the only delicate case is a conjunction A&C→D where the
  original has A'~A and C'~C: from A'~A there is A'&C→D1, D1~D (same C); so C consumes with other body atom A', and C'~C gives
  A'&C'→D2, D2~D1. (n-ary: one body atom after the other.) The original derives nothing the merged set does not. Protected atoms are alone
  in their class, so nothing changes for them.
- Equal producers: a~b if they have the same producing clauses up to ~ (existential fillers: the same existential). Induction over the
  height of a derivation: a is derived at an element iff b is. Merge.

## 2. Contexts as differences (`base.rs`, `nodes.rs`)
L(f) = least label of the f-successor type when nothing is pushed into it, L(A) for a class A; computed with one context per type.
A context is (f, G), G a set of pushed atoms with G ∩ L(f) = ∅; its label is L(f) ∪ D.
Edge rule: if n=(f,G) has trigger Q of g, its g-successor is the context (g, Push(label(n)) \ L(g)).
Up rule: what the successor context sends back is added to n. These are Kazakov's Horn-SHIQ contexts (key = everything pushed), with the
key written relative to L(g).
- Dropping L(g) from the key loses nothing: L(g) holds at every g-successor in every model, by soundness of the unpushed calculus.
- Soundness: by induction every label is a consequence for an element that is an f-successor and has received G. While a label grows, its
  edge moves from (g,G1) to (g,G2), G1 ⊆ G2. What was taken from (g,G1) stays right: labels are monotone in the key.
- Completeness: at the fixpoint, unfold from the root context along the CURRENT edges. All shapes of H hold in the unfolding: local clauses by
  local closure, existentials by the edge rule, forward role clauses because the current key contains every push not in L(g), backward ones
  by the up rule. A context without a current edge into it occurs in no unfolding, so it need not be processed.
- Edge order, scheduling and skipping of unreferenced contexts therefore do not influence the result, only the number of contexts made.
Termination: finitely many keys (worst case exponential, as the problem requires).

## 3. Splitting a definition from its recognition, and skipping witnesses (`clauses.rs::split`, `nodes.rs::satisfy`)
Q is an internal name with one existential Q→∃R.C. Its producers are of two kinds: ordinary ones, and RECOGNISERS, whose firing at x means that
x has an R-path (a word of L(R), the role language) to an element in C: the clause C(t)&R(s,t)→Q(s) and the accepting states of an automaton for (R,C).
Recognisers now give Rec_Q; Q⁻ is read wherever Q was read; Q→Q⁻, Rec_Q→Q⁻.
- Equivalent on the class names (Plaisted-Greenbaum): in a model of the split set interpret Q as (∃R.C); Q⁺ ⊆ (∃R.C), and (∃R.C) ⊆ Q⁻ because
  the recognisers are complete for R-paths; every reader of Q is monotone in Q⁻, every producer of Q (ordinary) lies in Q⁺ ⊆ ∃R.C. The converse
  direction (a model of the old set gives one of the new) is Q⁺=Q⁻=Rec=Q.
- Skip rule: at a context whose label contains Rec_Q before the Q-successor is made, no successor is made.
  Leaving out a rule application can only lose consequences, so the LOWER bound stays sound without any condition.
  It is NOT complete by itself (found by test small2-000701, 27 Dec): contexts can lie on a cycle. If x's successor is described by the same context, Rec_Q at x can rest on
  Q at the successor, whose Rec_Q rests on the next one, and so on; every label is right, no element of C exists. The same can happen when an
  edge is redirected to a larger context that skips the witness the reason rested on. (An earlier version of this section claimed a proof by time of creation;
  it is wrong for contexts, which stand for many elements.)

## 3b. Checking the witnesses (`witness.rs`)
Whatever is claimed from a model (section 6.2) needs for every used context n and every Q in its label with Q->ex R.C: a successor for it, or in the unfolding an
R-path to an element with C. The second is decided on the finished graph by a search for a finite derivation of the fact (n,Rec_Q):
  - a not a path atom: holds if it is in the label (elements and atoms of the model are defined by the labels);
  - a is an existential atom with a recogniser: holds if n has the successor; otherwise if (n,Rec) has a derivation;
  - a derived by a local clause with at most one path atom in the body: if that one has a derivation; by the up move of a successor in use: if the source fact
    has one there; given by the edge itself or by the filler: holds;
  - a in the key (sent by the predecessor): if for EVERY used predecessor some source fact has a derivation there.
The search is depth first with a bound on depth and on steps; a fact that is already open on the current path counts as not derived. So "found" always comes with a
finite derivation tree, and by induction on its height every element described by n has the finite path (the 'every predecessor' clause covers whichever predecessor
the element has). "Not found" may be wrong in the strict direction only: the successor is then made after all and the run continues; what still fails at the end makes
the model unusable. Atoms that simplification merged count as path atoms if one member is one, which is only stricter.
Found facts are kept between checks with their premises, in the order found, so premises come before what they support. Before a check every fact is removed whose
context changed, or one of whose premises was removed. "Changed" is: an edge out of or into the context was made or redirected; a predecessor came into use that was not
in use at the last check; the shares of its or its predecessor's successors were recomputed. Labels only grow, keys and existing edges stay, so every step of a kept fact is still
valid, and the kept facts are finite derivations by induction on their order.

## 3c. Shortcuts that save work
- Warm start: a new context (g,G2) is filled with the label difference of an existing finished or unfinished context (g,G1) with G1 a subset of G2. Everything in (g,G1)
  is a consequence of G1 (section 2, soundness), hence of G2; labels are monotone in the key. Only used outside model runs: there labels also hold chosen
  alternatives, which are not consequences.
- Relevance: a context whose label, successors and successors' labels did not change since a complete check in the parent state is not checked again. The conditions
  (a)-(e) of 6.2 at n mention only: atoms of n that occur in a disjunction or trigger a counting rule (`decides`), atoms at successors that a counting rule counts or
  forbids (`counted`), and the presence of edges it counts (`edge_counts`). A change of one of these marks n (or n's successor) as changed; new contexts are always checked.
  The shortcut needs that complete check: a context not in use in the parent state was not looked at and is always checked.
  Contexts for which a virtual alternative was used are re-examined if any body atom of a clause with that alternative arrives (also in `decides`).

- The order of successors (largest label first) only changes how often the rule applies.

## 4. One encoding per consumer (`clauses.rs::drop_encodings`)
A consumer "Γ & R-path to F → Δ" is encoded by __ria__ (same-orientation automaton), __trans__/__chain__ (one level) and, where the frontend found
that converses matter, by __riab__ (minimised automaton for L(R) with both orientations; completeness as documented at
chain_consumer_automaton_clauses in frontend/preprocess.rs). If a __riab__ group has the same source F and at least the same (Γ,Δ), the others are
implied: each of their words is in L(R). They are removed; the positive and the __not__ copy together.
That __riab__ accepts exactly L(R) is proved in Lean for the automaton before minimisation (km_consumer_lang, km_consumer_sound in
lean/ContextCalculus/CBAlg/FrontRIAConsumer.lean), for every language whose unfolding is not recursive; for recursive ones preprocess.rs emits no __riab__ group at all
(so the step finds nothing to compare with and removes nothing). NOT covered by Lean: that the Rust code is that automaton, and its minimisation step.

## 5. Self (`clauses.rs::instantiate_loops`)
Q(x)→r(x,x): x is its own r-neighbour. Every role clause for a role above r (closure under inclusions and inverses; the inverse of a loop is
the same loop) holds with s=t=x; that instance, guarded by Q, is a local clause. r(x,x)→Q'(x) fires exactly for loops, which only come from
such Q (a loop cannot arise otherwise: successors are new elements). Chain words with loop letters are covered because the automaton moves are among the
instantiated role clauses.

## 6. Outside Horn (`choose.rs`, `search.rs`)
Setting: no nominals, no (in)equalities, no universal role, no data axioms. `orchestrate/horn_contexts.rs` refuses every other source.
Class assertions: each individual a gets a fresh class X_a, and ClassAssertion(C a) becomes X_a < C. The ontology has a model iff the TBox has one in which
no X_a is empty: the disjoint union of models with an instance of X_a, one per a, is a model of the TBox (nothing in it relates different components), and a is
read as the instance of X_a. If all X_a are satisfiable the assertions entail no subsumption beyond the TBox: add a counter-model to the union. If one is not,
or no class at all is satisfiable, the attempt gives no answer.
Property assertions must form trees when all assertions between two individuals are one undirected edge (a cycle or a loop is refused). From a root down, the edge
from a to b becomes X_a < ex P_ab.X_b with a fresh P_ab below each asserted property (or its inverse, by direction). An instance of X_root then has a P-successor
in X_b for each child b, and so on: one element per individual, with every assertion true. So the argument above holds with one model per tree. Conversely, in a
model of the ontology read X_a as {a} and P_ab as {(a,b)}; and the added classes and properties can be empty, so the TBox entails nothing new about its own names.
SubObjectPropertyOf(.. owl:topObjectProperty) holds in every model and is dropped.

6.1 Lower bound. Every fact of the Horn part is a consequence (sections 1-5).

6.2 Upper bound by models. Starting from the finished Horn state, open disjunctions are decided by adding one alternative in a context, then the Horn
rules run on. At the end every context reachable from the root of A is checked:
  (a) no contradiction, nothing pending, all witnesses exist (3b); (b) every disjunction whose body holds has a true alternative; (c) every at-most restriction whose trigger holds has at
  most max counted neighbours (D is read as D-, section 3: a neighbour recognised to be in D counts): successors with multiplicity (an at-least-n existential stands for n distinct successors; merged equal existentials add up)
  plus 1 if the edge from the predecessor can count, whether or not the predecessor is in the filler; (d) the same for 'two neighbours in D -> Q or equal';
  When (c) fails, and always before a rule of kind (d) is applied (also when Q is a name the run tries to avoid), successors may be shared first (`share_successors`): successors are taken in a fixed order; if all fillers of successor i hold at an earlier successor j
      whose edge has at least the roles of the edge of i, the w_j distinct elements kept for j are also elements i asks for, so i needs only w_i minus the sum of such w_j more. Elements kept
      for different j are distinct, so the sum counts distinct elements. The order is free (the largest label first is a heuristic). Taking elements away violates no clause except existentials, and those are served by j; section 3b is checked again
      without the removed ones;
  (e) edges with disjoint or asymmetric roles are contradictory; loops are treated in section 5.
Then the unfolding along the current edges is a model of the whole ontology (complex roles closed under the chains; the role automata carry every
universal restriction over them; restricted roles are simple, so counts, disjointness and asymmetry see only direct edges and loops). Its root is in A. Hence A is
satisfiable, and a class not in the root's label is not a superclass of A.
A true disjunction without storing anything: for a disjunction without body, an alternative a that has no consequence in this context (no clause fires, no
existential, nothing is sent to a neighbour, no at-most restriction with trigger a is exceeded) may be read as true, unless a is a class (it is
reported), is counted at a neighbour, or is in the body of a disjunction (`observed`). All such atoms of a context are tried
together, so clauses with two of them in the body are covered. The atoms are internal, so no class name is affected.
The choice of alternatives (previous conflicts are avoided) is a heuristic and has no influence on correctness: only checked models count.

6.3 Case distinction. For a context n=(f,G) with an open disjunction a1|..|ak, the contexts (f,G+ai) are saturated. Every element described by n has all of G and
some ai, so it is described by one of them: what all not contradictory ones share holds in n; if all are contradictory, n is. Nesting is allowed for the same reason.
The contexts made to test whether two successors can be one element (counting) are treated like alternatives: what is proved in them, up to a contradiction,
is about any element that has both keys. Sound for any depth; not complete (what all send to the predecessor is sent there, but a conflict between one alternative and the predecessor is not seen), which is why it is only used to prove, never to refute.

6.3a Few classes left. When few of the classes (one in forty) are undecided, a new engine is started for these alone (`search.rs::classify`). Each engine works on
the whole ontology and only leaves out contexts not reachable from its classes, so its proofs and its checked models are as good as those of the first one. For a class the proved
superclasses of all engines are united and the models of all engines intersected; it is closed when both agree. Remembered clashes only guide choices.

6.3b Counting (`choose.rs::certain`). An existential k carries certain(k), a number of successors that are CERTAINLY pairwise different: certain=n only if the
input has the n existentials of Q with the same role and filler and all n(n-1)/2 clauses Q(x) & f_i(x)=f_j(x) -> false; otherwise 1. When simplification makes two
existentials of one atom equal, the larger `certain` stays (each Q still has that many); atoms whose existentials differ in `certain` are not "equal consumers" and are not merged for
that reason. (The other number, `weight`, a sum, is an upper count and is used for models only.)
At an element x described by n, successor groups i and j are APART if the context (g_i, key_i + key_j + fillers_j) is contradictory: an element that is in both groups is an
f_i-type successor of x and has everything in key_i, key_j (consequences of x being its neighbour over the edge) and fillers_j. It would be described by that context.
If groups i1..ik are pairwise apart, all are r-neighbours of x and in D (D is in their labels), then x has at least certain(i1)+..+certain(ik) different r-neighbours in D.
More than the maximum of an at-most restriction whose trigger holds: n is contradictory. At least 2 for 'two neighbours in D -> Q or equal': Q holds.
The predecessor of x is not counted. Sound; not complete (groups that can be merged in pairs but not all at once are not seen).

6.3d Inherited choices. In some runs the successor of n is given the alternative that already holds at n (key + a) instead of choosing for the shared context. Like
6.3c this only adds facts, and the result is checked in full.

6.3c Merging in a model run (`merge_successors`). Successor i may be given the key and fillers of j as well. Adding facts to a context never harms: the result is checked like any
other model (6.2). Afterwards i serves as elements j stands for, by the sharing step.

6.3e Look-ahead (`look_ahead`). The successor of one edge gets a context of its own (key + chosen alternative). The alternatives are saturated in turn, and one is passed
over if its context is contradictory or what it sends back contradicts the predecessor. This is 6.3d with a better choice; it only adds facts and the result is checked in full.
Existentials that repeatedly had no witness are given a successor at every context of the same type (`no_skip_base`): more rule applications, never fewer.
The names a class should not get (`avoid`) and the clash counts only order the alternatives.

6.4 Result. Rows of 6.1/6.3 are true, rows excluded by 6.2 are false. If for every class the two agree, the classification is complete and correct.
Otherwise the method gives no answer.

6.4 The proved state after a model run (`search.rs::trial`, `snapshot.rs`). A model run adds chosen facts to the engine, so it must not leave a trace in
what counts as proved. Where the system can fork, the run is made in a copy of the process and only its report (classes with their names in a checked
structure, clashes to avoid) comes back. Elsewhere (Windows; `KM_HC_TRIAL=file`) the run is made in place: before the first run of a series the engine is written
to a file, and after every run, also one that stopped at a limit, the engine is replaced by what is read from that file. (A run that panics ends the process,
in place and in a forked copy alike in the released program, which is built to abort; the supervising process then goes on without the method.) Claim: the engine after
reading equals the engine before writing in every value an algorithm reads. Every type writes all its fields and is built from all of them (a struct pattern
and a struct literal without `..`, so the compiler refuses a forgotten field); vectors, queues, bit sets and the slots of the atom sets come back in the same
order; hash tables come back with the same entries. Their inner order is not kept; it is not kept from one start of the program to the next either
(every table has a seed of its own, drawn anew in each process), so no answer may rest on it, with or without this step. Not written: the tables of the program, the limits and the checker, which a run cannot change
(shared references). Between two runs of a series the caller changes two clash counts, which are kept past the reading. The file is not trusted: it is the only copy of the proved
state during a run. It is made new for every state, under a name with a random part, only if no such file exists, private to the user; on Unix the name
is removed at once, on Windows the file is opened without sharing and deleted by the system with its last handle. It is read back through the handle it was
written with, never by name. The writer keeps in memory the length, a random key drawn for this one file and, for every block of 1 MiB, a keyed sum
(SipHash-1-3 of the standard library) over the number of the block, its length and its bytes; the reader compares the length first and the sum of each block
before any byte of the block is used. Claim: a file that differs from the one written in any bit, length or order of blocks, or is the complete state of
another run, is refused, except with probability 2^-64 per changed block for a change made without knowledge of the key; a refusal ends the method without
an answer. Tests: every bit of a small state and every 61st byte of a state of many blocks changed, every cut, a longer file, the state of another run of the
same length, two blocks exchanged (`snapshot.rs`); the test switch `KM_HC_TEST_RUN=<n>:damage` changes a bit during the n-th run of a real classification
(`tests/large_method_everywhere.rs`, on every system of the build workflow). Tests: every unit test of the method asks both ways and compares; with
`KM_HC_TRIAL_CHECK=1` the state read back is written again and the two files are compared byte for byte (tables are written in key order for that). A forked copy reads nothing from the environment (`settings`, read once before): the lock that guards the environment may be held by another thread at the fork and is then never released in the copy.

## 7. Renaming to complements (`clauses.rs::rename`, `admissible`)
Seed: internal X with clauses -> A | X and A & X -> false, A not internal, so X is "not A". The flipped set F is the closure of X under heads: a clause with a flipped
body atom has head false or another internal atom, which becomes flipped (at most one flipped body atom per clause, one head). For every flipped Y a new atom nY
("not Y"); output: (i) each Horn clause unchanged, (ii) for each clause with a flipped atom its contrapositive over the nY, (iii) Y & nY -> false. NOT rewritten: the
existential clauses X -> ex r.C of a flipped X ("D clauses"), and clauses with a flipped atom as the filler of an existential; they stay as in (i).
Sound: read nY as "not Y": all output clauses hold in every model of the input.
Completeness needs that an element that is neither Y nor nY causes no harm. Condition checked by `admissible` for every flipped group, else the seed is not renamed and
-> A | X stays an ordinary disjunction (checked in 6.2):
  each flipped Y is (a) a seed without D clause; or (b) has exactly one existential Y -> ex r.C, and every clause with head Y has either only unflipped body atoms and no role
  atom, or is a recogniser of ex r.C (C(t)&r(s,t) -> Y(s), or a state of the automata / markers for role r and source C, or a step of such a marker through a role
  into Y); or (c) neither, and is not the filler of any existential.
Claim: a model M of the output gives a model M' of the input with the same unflipped atoms and roles.
  Definition of Y in M': (a) not A; (b) the elements with an r-successor in C (C as in M', r closed under the role axioms); (c) the least sets closed under the clauses with
  head Y, taking everything else as in M'. (Definitions of kind (b) refer to a filler that is defined before; the frontend's names are nested expressions, so this is well founded.)
  Two facts, by induction along these definitions, and for (c) and role markers along the derivation:
   (1) Y in M  =>  Y in M'.   (a) A & X -> false is in (i). (b) Y in M has its successor with C in M, so C in M'. (c) Y in M rests on a clause with head Y (it is no filler), whose
       flipped body atom is in M' by induction. In M we use labels, which are derived facts.
   (2) Y in M'  =>  nY not in M.  (a) nX -> A is the contrapositive of -> A | X. (b) an r-path to an element in C of M'; there nC is not in M; if nY held at the start, the
       contrapositives of the recognisers would carry nC along the path (section 4: the automaton accepts the path). (c) the contrapositive of the last clause:
       nY and the unflipped body atoms give 'not' of the flipped body atom, or false.
  Now every input clause holds in M': seeds by (a). Clause with flipped head Y: (a) unflipped body B -> X: X in M by (i), use (1); flipped body Z -> X: Z in M', so nZ not in M by
  (2), so nX not in M; if A held, A & X -> false read as A -> nX would give nX. So not A. (b) recogniser: by definition; unflipped body: (1). (c) by definition.
  Flipped body, head false: contrapositive and (2). D clauses: by definition (b). Existential with a flipped filler: (1). Clauses without flipped atoms: unchanged.
  Number restrictions, disjunctions and Self clauses with a flipped atom make the converter leave the seed alone (one head, one existential, concept heads only).


## 8. The independent check of every model (`export.rs`, `orchestrate/finite_check.rs`); replaces the trust of 6.2
Review r2 found that the test of 6.2 trusted the run it tested (labels only grow, closure from the work queue, role axioms enforced when an edge is made, unchanged
contexts skipped, the witness cache, reuse of contexts), and defect D3 was of that kind. Since release 2.1.5 the test of 6.2 only selects CANDIDATES. A class is reported
as satisfiable, and its element's classes as the upper bound of its superclasses, only after this:
 1. `export.rs` writes a finite structure: elements (one per context reached from the candidate classes and per successor slot), for each element the NAMED classes of
    its label, for each successor edge the role of its existential (a role the source does not name, such as the one made for an asserted edge, is written as the
    source roles directly above it), a loop for each Self atom, and the element of each individual.
 2. `finite_check::check` reads the SOURCE (the ontology text the method was handed, parsed again by the worker; not the clauses, not the role automata of the
    frontend) and evaluates every axiom on the structure. Its interpretation: classes as labelled; roles = the least relations that contain the written edges and
    satisfy the Horn role axioms (sub-roles, inverses, symmetry, transitivity, chains, reflexivity). Non-simple roles are read through automata the check builds
    itself from the role axioms. Number restrictions, Self, and disjoint / irreflexive / asymmetric / functional roles are evaluated on simple roles; elsewhere the check declines.
 3. The structure is written in up to four shapes, and the first one the check accepts is used: (a) folded, one element per context and slot; (b) folded, but the
    successor over an edge that makes its predecessor a counted neighbour (the edge, read backwards, is below the role of an at-most restriction or of a functional
    role, and a counting clause of the engine applies at the successor) is an element of its own for that predecessor, as long as the chain of such edges does not
    come back to a context it passed (a folded successor has all its predecessors as neighbours, the tree
    model has one); (c) three layers, successors of layer k in layer k+1 mod 3 (the folded structure has loops and 2-cycles the tree model does not have: Self on the
    left, irreflexive, asymmetric); (d) both. If an axiom still fails at some elements, every candidate that reaches such an element is dropped and the rest is
    written and checked again. The shapes are guesses of the writer; which shape is right is decided by the check alone.
 3b. A run asks the check only for classes whose upper bound it would lower. The shape accepted last is tried first in the next run.
 4. Reported for a class C: the named classes at its element e in the accepted structure, and only if C itself is among them.
Claim: what is reported is true if the check is right. The accepted structure I is a model of the source, e is in C^I, so C is satisfiable; a named D not at e has
e in C^I \ D^I, so C is not below D. No property of the construction is used: a wrong label, edge, closure, witness or automaton can make the check fail (the class
goes to the ordinary route) but cannot make a wrong structure pass.
Individuals: the worker's clauses have fresh classes for individuals (section 6), the source it checks against has the assertions. The individuals get a
structure of their own: the contexts below the classes of the root individuals, the individuals placed in it (root individuals at the element of their class, others
at the successor made for the asserted edge), checked against the whole source WITH every assertion. Every other structure is checked against the source without the
assertions, and the final answer is given only if some run verified the structure of the individuals: the disjoint union of a model M1 of the whole source and a
model M2 of the source without assertions is a model of the whole source (no nominals, no universal role, no rules: every class expression and role axiom is
evaluated inside one part; the individuals stay in M1), and it keeps e of M2 outside D.
What is still trusted for a NEGATIVE answer (C satisfiable, C not below D):
 (t1) the parser of the source (shared with every route of KM) and `finite_check` (about 900 lines; cross-checked against `model_check` on written-out relations by
      unit tests and, with `KM_HC_CHECK=both`, on every structure of up to 3,000 elements in the test families);
 (t2) the rewrites KM applies to the user's file before any route sees it (lenient rewrites when asked for, removal of idle DL-safe rules, closed enumerations as
      assertions): the structure is a model of the rewritten source;
 (t3) for sources with individuals, the disjoint-union argument above.
What trusting the rewrites (t2) cost (review r5, finding F3, repaired in 2.1.5): a rewrite before the parser wrote two different operands of an n-ary
`DisjointClasses` / `DisjointUnion` as one text (`DataSomeValuesFrom(p rdfs:Literal)` and `DataMinCardinality(1 p)`; a defined datatype and its definition; a
restriction over a bottom property and `owl:Thing`), the parser then took one for a repeat, and the check, which reads the same rewritten text, accepted a
structure in which the two are not disjoint. The input is now prepared before every rewrite (`frontend/disjoint_apart.rs`, called from
`orchestrate/input.rs::prepare`): an operand that is not a class name gets a binary axiom with every other operand, and a binary axiom whose operands become one
text `Z` is read as "`Z` is empty" by the parser and so by the check. The check still reads rewritten text; what it no longer depends on is any rewrite keeping
two operands apart.
What trusting the parser cost (review r4, finding F1, repaired in 2.1.5): the parser removed repeated operands of `DisjointClasses` / `DisjointUnion` AFTER
simplifying them, so `DisjointClasses(A ObjectIntersectionOf(A owl:Thing))` gave no axiom on any route, and none for the check either: a structure with a member
of A passed. The parser now compares the operands as source expressions (`parse.rs::structural_key`). The check no longer takes the parser's word for it:
`model_check.rs::disjointness_as_written` reads these two axiom kinds from the source text again and asks every two operands that are not the same text (names
resolved) to be disjoint. That is more than the specification asks when two operands are one expression written in two ways (`ObjectIntersectionOf(A B)`,
`ObjectIntersectionOf(B A)`); then a model can be refused and the method gives no answer. The other n-ary axioms were read for the same pattern: none removes or
compares operands after a simplification (EquivalentClasses, SameIndividual: chains of pairs, no removal; DisjointObjectProperties, DisjointDataProperties,
DifferentIndividuals: names or one inverse, compared by IRI; unions, intersections, enumerations: a repeated member changes no meaning).
Not trusted any more: clausification, the role automata of the frontend, sections 1, 3-5 and 7 as far as they are used for models, and all of 6.2/6.3c-e and 3b.

### 8a. Two ways the check saves work, and why they change no verdict (`finite_check.rs::targeted`, `region`)
Both concern conjuncts `some r.F` with r not simple (a transitive role, a chain), which the check decides by a search through structure x automaton.
 1. Asked elements only. For `A < .. and some r.F and ..` (A a class name) the axiom fails for that conjunct exactly at the elements of A that are not in
    `some r.F`; for `A = N1 and .. and some r1.F1 and ..` (Ni class names) exactly at the elements of A outside some Ni or some `some rj.Fj`, and at the elements of
    all Ni outside A that are in every `some rj.Fj`. This is the definition of the two axioms written out, so only those elements are ASKED whether they are in
    `some r.F`; the list of all elements of `some r.F` is no longer written. The search that answers is the one used before, with the same automaton.
 2. Region. Before a search the pairs (state, element) are marked that a run of the automaton can be in when it starts at an asked element; the search, which
    runs backwards from the elements of F, ignores unmarked pairs. A bit that the full search gives to (start state, asked element) is passed along a chain of
    pairs each of which is reachable forwards from that asked element, so all of them are marked and the bit still arrives; no new bit can arise from taking
    fewer steps.
Tests: `KM_HC_CHECK_MODE=plain` is the check as it was (no shortcut), `noregion` only the first. The unit tests of `finite_check.rs` run every structure (among
them 4,000 random ones, and hand-made ones that violate a single axiom at a single element) in all five combinations and require the SAME set of failing
elements, and the same verdict as the plain check with written-out relations. `km finite-check` runs the check alone on a written structure.

## 9. Positive answers (C below D, C unsatisfiable)
A reported subsumption is a fact of the lower bound: D is in the label of the context (C, {}) at the Horn fixpoint, or was added by a case distinction (6.3) or by
counting (6.3b); C unsatisfiable is the atom false there. Each step is sound by an argument in this file: clauses are consequences of the source (frontend, shared with
the ordinary route); simplification keeps consequences on named classes (1); context labels are consequences (2, soundness); skipping a witness only removes rule
applications (3); one automaton per consumer (4); Self instances (5); case distinctions and counting (6.3, 6.3b); renaming adds only consequences (7, "Sound").
These are NOT replayed by an independent checker: a positive answer has no small certificate here.
What is done instead since 2.1.5 (`orchestrate/horn_contexts.rs::confirm_by_part`): when the method has its answer, the ordinary route of KM classifies the EL
part of the source (axioms built from class names, intersections and existential restrictions; sub-properties with chains, transitivity, domains, ranges) in a
process of its own. What follows from part of the axioms follows from all, so (i) a row of that answer missing in the method's answer REJECTS the method's
answer (the input goes to the ordinary route), and (ii) every subsumption of the method that the part also gives rests on two derivations that share the parser
only. Measured on Uberon: the part is classified in 13 s, and 326,381 of the 327,750 direct subsumptions (99.58 %) follow from it; none of the 495 unsatisfiable
classes does (they need inverse properties), and 1,369 subsumptions do not. For those nothing is replayed. What limits a mistake on this side: the answer is given only if
the lower bound equals the upper bound, and the upper bound is now verified (section 8). A fact wrongly proved for C (D in the label although C is not below D)
therefore needs every verified model's element of C to carry D as well, and a class wrongly proved unsatisfiable never gets a model; both are possible in
principle, so positives rest on the written arguments plus tests: the comparison of whole answers with the ordinary route, the hypertableau route and Konclude on
the generated families (HermiT and Konclude as references). On Uberon no other reasoner could re-decide a sample (Konclude ran out of 60 GB): there the
subsumptions rest on the arguments and on the equality with the answer of the ordinary route.
