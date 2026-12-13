# Minimal Defect Witnesses -- Round 12 Review (Agent a34)

All witnesses in this directory were verified on Ibex against `km-dev-a22-m20` (`8cb15ab47`), `km-dev-a22-m16` (`18e34548a`), `km-dev-a19-m6` (`41fd93404`), `km-dev-a27-v7`, HermiT, JFact, Konclude, and Python `xml.parsers.expat` (NS and non-NS).

Full analysis: `/mnt/data2/leechuck/tmp/km-v210/agents/a34/REPORT.md`.

## Merge-Blocking Defects (`BLOCKER`)

| File | Command | Oracle (H / J / K / expat) | `a19-m6` | `a27-v7` | `m16` | `m20` (`8cb15ab47`) |
|---|---|---|---|---|---|---|
| `c01_univ_values_sub_el.ofn` | `km classify --iris full --realize --values <f>` | H: `CONS`, 4 `VALUE` rows (`:u` x `{:a,:b}^2`) | `CONS` (4) | `CONS` (4) | `CONS` (4) | `CONS` (**0 `VALUE` rows**); `--export-model` writes `"edges":0,"status":"ok"` |
| `c02_univ_values_equiv_alc.ofn` | `km classify --iris full --realize --values <f>` | H: `CONS`, 8 `VALUE` rows (`:u,:v` x `{:a,:b}^2`) | `CONS` (8) | `CONS` (8) | `CONS` (8) | `CONS` (**0 `VALUE` rows**) |
| `c03_univ_values_chain_inv.ofn` | `km classify --iris full --realize --values <f>` | H: `CONS`, 8 `VALUE` rows (`:u,:v` x `{:a,:b}^2`) | `CONS` (8) | `CONS` (8) | `CONS` (8) | `CONS` (**0 `VALUE` rows**) |
| `c04_univ_el_cert_incons_reg.ofn` | `km classify --iris full <f>` (strict & lenient) | H/J/K: `INCONS` | `INCONS` | `INCONS` | `INCONS` | **`RC=3`** (`positive EL ABox consistency certificate declined`) |
| `c05_univ_el_cert_cons_reg.ofn` | `km classify --iris full <f>` (strict & lenient) | H/J/K: `CONS` | `CONS` | `CONS` | `CONS` | **`RC=3`** (`positive EL ABox consistency certificate declined`) |
| `a01_owx_foreign_wrapping_owl_axiom.owx` | `km classify --iris full <f>` (strict & lenient) | H/J/K: `CONS` (`A ⊑ B`, 1 sub); expat: OK | `CONS` (1) | `CONS` (1) | `RC=3` | **`CONS` (0 subs)** -- silently drops `SubClassOf(A B)` |
| `a02_owx_foreign_rebound_owl_child.owx` | `km classify --iris full <f>` (strict & lenient) | H/J/K: `CONS` (`A ⊑ B`, 1 sub); expat: OK | `CONS` (1) | `CONS` (1) | `RC=3` | **`CONS` (0 subs)** -- silently drops `o:SubClassOf(A B)` |
| `a03_owx_foreign_unbound_attr_prefix.owx` | `km classify --iris full <f>` (strict & lenient) | expat NS: `ERR` (unbound prefix); H/J: `ERR` | `CONS` | `CONS` | `RC=3` | **`CONS`** (Round-7 `validate_foreign_attrs` regression vs `m16`) |
| `a04_owx_foreign_empty_xmlns_prefix.owx` | `km classify --iris full <f>` (strict & lenient) | expat NS: `ERR` (must not undeclare prefix); H/J: `ERR` | `CONS` | `CONS` | `RC=3` | **`CONS`** (Round-7 `validate_foreign_attrs` regression vs `m16`) |
| `b01_owx_lenient_skolem_collision.owx` | `km classify --lenient --unknown-datatypes=free --iris full <f>` | H/J/K: `CONS` | `CONS` | `CONS` | **`INCONS`** | **`INCONS`** (unsound `sanitize_anon_id` collision `é` == `_xc3__xa9_`) |
| `d01_explain_lenient_arity1_ofn.ofn` | `km explain --lenient --unknown-datatypes=free <f> subclass http://ex.org/w2#A http://ex.org/w2#B` | `classify --lenient` = `CONS` (1 sub: `A ⊑ B`) | n/a (`--lenient` added on branch) | n/a | **`RC=3`** | **`RC=3`** (`functional-syntax parse: ObjectUnionOf takes at least 2 operand(s), found 1`) |
| `d02_explain_lenient_arity1_owx.owx` | `km explain --lenient --unknown-datatypes=free <f> subclass http://ex.org/w2#A http://ex.org/w2#B` | H/J/K: `CONS`; `classify --lenient` = `CONS` (1 sub) | n/a | n/a | **`RC=3`** | **`RC=3`** (same `raw_doc` bug as real BioPortal `bp_owx/OOEVV`) |

## Older Defects (`OLDER`, Present Before Branch) and `MINOR` Notes

| File | Class | Summary | `a19-m6` / `a27-v7` | `m16` | `m20` |
|---|---|---|---|---|---|
| `o01_rdf_dup_entity_first_wins.rdf` | `OLDER` | XML 1.0 §4.2 duplicate `<!ENTITY>` last-wins in `oxrdfxml` (H/J/K/expat: `CONS`) | `INCONS` | `INCONS` | `INCONS` |
| `o02_rdf_entity_tab_in_attr.rdf` | `OLDER` | XML 1.0 §3.3.3 `&#9;` in DTD entity in RDF/XML attribute not normalized to space (H/J/K/expat: `CONS`) | `INCONS` | `INCONS` | `INCONS` |
| `o03_owx_iso8859_1_utf8_bytes.owx` | `OLDER` | `encoding="ISO-8859-1"` decoded as UTF-8 in OWX (expat decodes `Ã© == Ã©`; H/J/K OWX also ignore encoding) | `INCONS` | `INCONS` | `INCONS` |
| `o04_owx_pi_colon_target.owx` | `OLDER` | XML Namespaces 1.0 §6 colon in PI target `<?foo:bar?>` accepted (expat NS: `ERR`) | `CONS` | `CONS` | `CONS` |
| `o05_ofn_lenient_skolem_collision.ofn` | `OLDER` | `.ofn` form of `sanitize_anon_id` `_:é` == `_:_xc3__xa9_` collision (H/J/K: `CONS`) | `INCONS` | `INCONS` | `INCONS` |
| `o06_rdf_single_quoted_entity.rdf` | `OLDER` | Valid XML 1.0 single-quoted `<!ENTITY ns '...'>` refused by `oxrdfxml` (H/J/K/expat: `CONS`; hits 5 BioPortal files) | `SIG6` | `RC=3` | `RC=3` |
| `m01_ttl_ont_pun_ap_dp.ttl` | `MINOR` | Invalid OWL 2 DL (AP+DP punning on punned `<O>`): strict `RC=2` on all 4; lenient `CONS -> INCONS` in Round 7 (`ca0059f07`) | `RC2`/`CONS` | `RC2`/`CONS` | `RC2`/`INCONS` |
