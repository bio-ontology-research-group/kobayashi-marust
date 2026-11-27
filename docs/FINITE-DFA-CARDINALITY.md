# Exact finite-automaton language cardinality

Four new modules prove and implement exact cardinality for the language of a
concrete deterministic finite automaton over a finite alphabet. They count actual
words, handle the empty word and empty alphabets, and remove a finite list of
excluded words by value. This is groundwork for datatype pattern cells; it does
not implement XML Schema regex parsing or turn the arbitrary map parameter `pat`
into a computable matcher.

All theorem and definition names below are under
`ContextCalculus.OWL.Datatypes.FiniteDFA`.

## Proven boundary

`ProductiveCycle M` means there are a reached state, a prefix reaching it, a
nonempty word returning to that state, and a suffix reaching acceptance.
`infinite_iff_productiveCycle` proves that this is equivalent to infinitely many
accepted words. One direction repeats the nonempty loop and distinguishes words
by length. The other uses Mathlib's `DFA.evalFrom_split` and finiteness of bounded
length words over a finite alphabet.

Let `N` be the number of states. `length_lt_of_no_cycle` proves that when no
productive cycle exists, every accepted word has length strictly below `N`.
`finite_encard` therefore gives the sum of the exact fixed-length counts for
lengths zero through `N - 1`. The upper bound is proved from the automaton,
not a configurable search budget.

`cycle_iff_bounded_long` proves an executable alternative to graph search:
a productive cycle exists exactly when an accepted word has length in
`[N, 2N)`. Repeated loop deletion shortens any longer accepted witness into that
window. `infiniteB_correct` connects the Boolean count test to the actual cycle
predicate; it does not assume a caller-provided closure or reachability result.

`languageSize_correct` returns `none` exactly for an infinite language, and
`some n` for exact finite cardinality `n`, including zero. The reference finite
word sets use `List.ofFn`; each function on a finite index type corresponds to
one word. The reference enumeration is a specification, not the intended large
alphabet evaluation path.

`languageSizeWithout_correct` removes the set of words in a finite list.
Duplicates remove one value; excluded words not accepted by the automaton remove
none. Infinite languages remain infinite after removal. These statements concern
actual words, not the number of symbolic character classes or accepting paths.

## Weighted executable interface

`classifiedDFA classify step accept start` has states `Fin m` and reads a concrete
letter through `classify : A → C`. Both alphabets are finite. Its acceptance is
the supplied Boolean predicate. `weightedFixedCount_correct` connects the existing
array-backed `weightedDP` to the exact count of concrete accepted words.

`weightedSize_correct` and `weightedSizeWithout_correct` give the same complete
finite/infinite answer using weighted counts. Their weight equality premise is
precise: `weights = weight classify`, where each weight is the cardinality of
the classifier's concrete alphabet fiber. Passing `weight classify` discharges
this by reflexivity; a closed Unicode interval table can instead use its proved
equality. No class is assumed inhabited. Zero-weight classes cannot create an
accepted nonempty word or a false infinitude result.

The tests use three concrete letters split into classes of sizes one and two.
Exactly two-letter words number nine, not four. Further controls cover duplicate
exclusions, rejected exclusions, reachable dead loops, unreachable accepting
loops, productive loops, finite removal from an infinite language, and an empty
alphabet whose only accepted word is empty. The latter distinguishes a symbolic
self-loop from a loop labeled by an actual letter. All tests are kernel checked.

Each weighted count uses linear depth in the requested length, `m` states and
`|C|` classes. Recomputing all counts independently up to `2m - 1` currently takes
O(m³ |C|) arithmetic operations; integers may be large. A shared layer table
could reduce this to O(m² |C|). Neither path enumerates all concrete words.
Constructing class weights by direct evaluation still scans the finite concrete
alphabet; proved interval counts avoid that scan for suitable Unicode classes.

## Integration still required

Boolean pattern membership can use Mathlib's DFA intersection and complement
constructions and then this exact cardinality procedure. Their language
equivalences still need to be connected to the parsed pattern syntax and the
existing datatype profiles. Product automata can grow substantially.

The remaining work includes a concrete XML Schema regex parser, exact Unicode
character/property semantics, the required matching convention, a proved finite
automaton construction, and lifting word counts to interpreted datatype values
with literal-point removal. The current `pat : String → String → Prop` supplies
none of those algorithms or regularity conditions. The role-language obstruction
also remains separate: these theorems require an actual finite automaton and do
not prove that an arbitrary admitted role grammar has one.

Root import: `ContextCalculus.OWL.Datatypes.FiniteDFACountTests`.
Evidence: `results/goal-audit/finite-dfa-cardinality/`.
