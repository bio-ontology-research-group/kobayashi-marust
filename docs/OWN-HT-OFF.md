# KM's own hypertableau is switched off

Since the release after 1.8.0, no `km classify` route publishes an answer
computed by KM's own hypertableau: `hypertableau::Ht` (the general, QO,
SHOQ, cardinality, nominal and feature-pack arms) and the older `Tableau`
behind it in `engine/src/tableau.rs`.

## Why

That engine answered "consistent" on inconsistent inputs. Twelve probes are
known (docs/CB-ALGORITHM-PROOF.md, sections 4.23-4.25 and 4.55); HermiT 1.4
and the CB routes answer all twelve "inconsistent":

| probe (`tools/cb_differential/`) | input |
|---|---|
| `nomneg_probes/nn10` | `Trans(r)`, `r(a,b)`, `r(b,c)`, `¬r(a,c)` |
| `nomneg_probes/nn13` | `r∘s ⊑ t`, `r(a,b)`, `s(b,c)`, `¬t(a,c)` |
| `nomneg_probes/nn19`, `nn20`, `nn22`-`nn24` | negative assertions against chain or transitive edges through anonymous elements |
| `same_probes/si1`, `si2` | `SameIndividual` with transitivity or a chain |
| `diffr_probes/dr2` | transitivity with `∀r.¬{c}` and `DifferentIndividuals(a,c)` |
| `s37_probes/k2`, `k10` | `Trans(t)`, `t(a,b)`, `t(b,c)`, `(¬C)(c)`, `(∀t.C)(a)` |

`nn21` from the same family is consistent and serves as a control. With the
1.8.0 binary, `--route ht_full` answered `CONSISTENT 1` on all twelve; the
automatic route already answered them correctly (CB). On the 592-ontology
ORE corpus the engine published one automatic answer (`ore_ont_7499`, route
`certified_card_proxy_abox`, results/benchmarks/2026-11-28-ht-engine-usage on
branch `goal/ht-usage-test`); the Konclude port gives the same answer there.

## What changed

- The `km tableau` worker declines (an error naming this document) whenever
  the Konclude port did not answer, instead of running `Ht` or `Tableau`
  (`tableau::own_ht_refusal`). Automatic routes then fall back: portfolios
  that race a hypertableau arm against CB (`production_all*`,
  `certified_card_proxy_abox`, `certified_card_nominals`, `nominal_ni_abox`)
  publish the CB or Konclude answer, and an atomic specialist that declines
  goes to its exact fallback (`routing::automatic_atomic_fallback`).
- `certified_card_proxy_abox`, the one automatic route where the engine
  published a corpus answer, now runs the Konclude port in place of its
  cardinality arm (`KM_HT_ONLY=certified` with triggered absorption). On
  `ore_ont_7499` it gives the 1.8.0 answer byte for byte in 29 s on 8 CPUs;
  without the port the CB fallback declines after 11 minutes ("did not reach
  its complete fixpoint").
- `km classify` refuses, with exit code 2 and a message, an explicit route
  that only that engine could answer (`--route` or `KM_ROUTE`): `ht_general`,
  `ht_qo`, `ht_shoq`, `ht_card`, `ht_features`, `ht_full`, `card_fn`,
  `nominal_ni_tbox`. `km routes` marks them "switched off". `ht_bridge` (the
  Konclude port alone) and the CB routes remain.
- The incremental HT adapters (`incremental_ht.rs`, used by `km incremental`
  and source sessions) decline; sessions use the bridge or CB backends. An
  explicitly requested HT incremental backend reports the decline.

## What still runs

- HT Lean certification (`KM_HT_LEAN_*`): `Ht::new_certified` runs only
  under the Lean checkers and never publishes an unchecked answer.
- The DL-safe rules worker (`KM_RULES_CONSISTENCY`, route `ht_rules`) uses
  `Tableau` with rule clauses. It is a separate route with its own Lean
  certificate (`rules-cert-check`, the rules gate) and is not switched off.
  No wrong answer of it is known.
- The code itself stays, for the certified route and for tests of the
  engine. `KM_EXPERIMENTAL_OWN_HT=1` is an experimental opt-in, off by
  default, that lets it answer again (with a warning on stderr); it exists
  for the engine's own regression and certificate tests and the differential
  tools, and its answers are not trustworthy. The library's unit tests run
  the engine in-process (test builds keep it on unless `KM_TEST_OWN_HT_OFF`
  is set). The differential scripts under `tools/cb_differential/` that
  compare against `ht_full` need `KM_EXPERIMENTAL_OWN_HT=1`.

## Tests

`engine/tests/own_ht_off.rs`: on the thirteen probes (copied to
`engine/tests/fixtures/own_ht_off/`), every route of `km routes` either
declines or publishes HermiT's verdict, `auto` publishes it, and the eight
routes above are refused.
