# Minimal Defect Witnesses -- Round 11 Review (Agent a33)

All witnesses in this directory were verified on Ibex against `km-dev-a22-m16` (`18e34548a`), `km-dev-a22-m13` (`a8039f19e`), `km-dev-a19-m6` (`41fd93404`), `km-dev-merge2`, HermiT, JFact, Konclude, and `python3` `xml.parsers.expat`.

Full analysis: `/mnt/data2/leechuck/tmp/km-v210/agents/a33/REPORT.md`.

## Index

### Merge-Blocking Regressions vs `km-dev-a19-m6` (`41fd93404`)
| File | Command | Expected / Oracle | `a19-m6` | `m13` | `m16` |
|---|---|---|---|---|---|
| `e01_explain_punned_dt_ind.ofn` | `km explain <f> inconsistent` | 3 axioms (minimal) | 3 axioms | 3 axioms | 4 axioms (includes irrelevant `DatatypeDefinition(:X ...)`, claims `subsetMinimal: true`) |
| `e02_explain_punned_dt_op.ofn` | `km explain <f> subclass http://ex.org/w#A http://ex.org/w#B` | 2 axioms (minimal) | 2 axioms | 2 axioms | 3 axioms (includes irrelevant `DatatypeDefinition(:X ...)`, claims `subsetMinimal: true`) |
| `e03_explain_punned_dt_dp.ofn` | `km explain <f> subclass http://ex.org/w#A http://ex.org/w#B` | 2 axioms (minimal) | 2 axioms | 2 axioms | 3 axioms (includes irrelevant `DatatypeDefinition(:X ...)`, claims `subsetMinimal: true`) |
| `a01_owx_cdata_end_charref_reg.owx` | `km classify <f>` | Reject (ill-formed XML 1.0 §2.4; `expat`=ERR, H=ERR, J=ERR) | `RC3` | `CONS` | `CONS` |
| `a02_owx_unused_lt_entity_reg.owx` | `km classify <f>` | `CONS` (valid XML 1.0; `expat`=OK, H/J/K=`CONS`) | `CONS` | `CONS` | `RC3` |
| `a03_owx_quoted_gt_entity_reg.owx` | `km classify <f>` | `CONS` (valid XML 1.0; `expat`=OK, H/J/K=`CONS`) | `CONS` | `RC3` | `RC3` |
| `a04_owx_unknown_ext_elem_reg.owx` | `km classify <f>` | `CONS` (`expat`=OK, H/J/K=`CONS`; constructed OWX) | `CONS` | `CONS` | `RC3` |

### XML Budget Bypasses (Sites 1, 2, 3, 4)
| File | Attack | Observed on `m16` |
|---|---|---|
| `a05_owx_preval_bomb_2g.owx` | 10 KiB OWX, 0 body refs, 250x8 MiB = 2 GiB in `prevalidate_entities` | `CONS`, 2.20 s (vs `m13` 0.012 s) |
| `a06_rdf_preval_bomb_2g.rdf` | 10 KiB RDF/XML, 0 body refs, 250x8 MiB = 2 GiB in `prevalidate_entities` | `CONS`, 3.02 s, **2,047 MB RSS** |
| `a07_owx_preval_bomb_8g.owx` | 28 KiB OWX, 0 body refs, 1000x8 MiB = 8 GiB in `prevalidate_entities` | `CONS`, 8.78 s (vs `m13` 0.007 s; 1,254x CPU regression) |
| `a08_rdf_preval_bomb_8g.rdf` | 28 KiB RDF/XML, 0 body refs, 1000x8 MiB = 8 GiB in `prevalidate_entities` | `CONS`, 11.91 s, **8,040 MB RSS** (125x over 64 MiB cap) |
| `a09_rdf_4097_name_bypass_240m.rdf` | 100 KiB RDF/XML, 4,097-byte entity name bypasses `MAX_ENTITY_NAME_SCAN=4096` | `CONS`, 3.29 s (240 MiB expanded, 0 bytes accounted) |
| `a10_ttl_ext_4097_name_bypass_240m.ttl` | Same via `.ttl` fallback (Site 3) | `CONS` (320 MiB variant `W05e` measured 1,882 MB RSS) |
| `gen_large_xml_witnesses.py` | Generates `W05` (960 MiB / 4,827 MB RSS), `W05b` (20 MiB OWX prolog), `W05c` (4.1 MiB OWX-as-`.owl` mis-sniff -> `RC3` regression vs `m13`) | See script |

### XML 1.0 Soundness & `expat`-Divergence Defects (Area (a))
| File | Oracle (`expat` / H / J / K) | `m16` |
|---|---|---|
| `a11_rdf_cdata_crlf_unsound.rdf` | `expat`=equal, H=`CONS`, J=`CONS`, K=`CONS` (XML 1.0 §2.11 CRLF in CDATA) | **`INCONS` (UNSOUND)** |
| `a12_rdf_entity_crlf_unsound.rdf` | `expat`=equal, H=`CONS`, J=`CONS`, K=`CONS` (XML 1.0 §2.11 CRLF in entity) | **`INCONS` (UNSOUND)** |
| `a13_rdf_cdata_end_charref.rdf` | `expat`=ERR, H=ERR, J=ERR | `CONS` (ill-formed XML accepted) |
| `a14_owx_xmldecl_leading_space.owx` | `expat`=ERR, H=ERR, J=ERR | `CONS` (ill-formed XML accepted) |
| `a15_rdf_xmldecl_leading_space.rdf` | `expat`=ERR, H=ERR, J=ERR | `CONS` (ill-formed XML accepted) |
| `a16_owx_xmldecl_dup.owx` | `expat`=ERR, H=ERR, J=ERR | `CONS` (ill-formed XML accepted) |
| `a17_owx_xmldecl_bad_attr.owx` | `expat`=ERR, H=ERR, J=ERR | `CONS` (ill-formed XML accepted) |
| `a18_rdf_body_comment_dbl_hyphen.rdf` | `expat`=ERR, H=ERR, J=ERR | `CONS` (ill-formed XML accepted) |
| `a19_rdf_doctype_quoted_gt.rdf` | `expat`=OK, H=`CONS`, J=`CONS`, K=`CONS` | `RC3` (valid XML refused) |

### Lenient `nodeID` Co-Reference Gap & SWRL OWX (Area (b))
| File | Oracle (H / J / K) | `m16` strict / lenient |
|---|---|---|
| `b01_owx_nodeid_slash.owx` (`nodeID="a/b"`) | `INCONS` / `INCONS` / `INCONS` | `RC2` / **`CONS` (drops both logical axioms!)** |
| `b02_owx_nodeid_colon_hash.owx` (`nodeID="1:2#3"`) | `INCONS` / `INCONS` / `INCONS` | `RC2` / **`CONS` (drops both logical axioms!)** |
| `b03_owx_nodeid_trailing_dot.owx` (`nodeID="a."`) | `INCONS` / `INCONS` / `INCONS` | `RC2` / **`CONS` (drops both logical axioms!)** |
| `b04_owx_nodeid_bang.owx` (`nodeID="a!b"`) | `INCONS` / `INCONS` / `INCONS` | `RC2` / **`CONS` (drops both logical axioms!)** |
| `b05_owx_swrl_dataprop_namedind.owx` | H=`INCONS` | `RC3` / `RC3` (Horned-OWL `DataPropertyAtom` rejects `NamedIndividual` as arg1) |

### Built-In Properties `--properties` Timeout (Area (c))
| File | Command | Observed |
|---|---|---|
| `c01_props_topop_timeout.ofn` | `km classify --properties --lines --iris full <f>` | Times out (>15 s) on a 4-axiom ontology (`km classify` finishes in <0.02 s; HermiT finishes in <0.2 s) |

### RDF/XML & Turtle Ontology Header Soundness & Multi-Ontology Asymmetry (Area (f))
| File | Oracle (H / J) | `m16` strict / lenient |
|---|---|---|
| `f01_rdf_ont_pun_subclass.rdf` | `INCONS` / `INCONS` | `RC2` / **`CONS` (UNSOUND: logical `rdfs:subClassOf` swallowed as annotation!)** |
| `f02_ttl_ont_pun_subclass.ttl` | `INCONS` / `INCONS` | `RC2` / **`CONS` (UNSOUND: logical `rdfs:subClassOf` swallowed as annotation!)** |
| `f03_rdf_ont_pun_dataprop.rdf` | `INCONS` / `INCONS` | `RC2` / **`CONS` (UNSOUND: logical `DataPropertyAssertion` swallowed as annotation!)** |
| `f04_rdf_ont_pun_nothing.rdf` | `INCONS` / `INCONS` | `RC3` / `RC3` (`Invalid annotation found`) |
| `f05_rdf_multi_ont_o1_pun_ok.rdf` | `INCONS` / `INCONS` | `INCONS` / `INCONS` (control for `f06`) |
| `f06_rdf_multi_ont_o2_pun_refused.rdf` | `INCONS` / `INCONS` | `RC3` / `RC3` (header-order asymmetry vs `f05`) |
| `f07_rdf_multi_ont_o1_annot.rdf` | `CONS` / `CONS` | `RC2` (`meta` misclassified as `DataProperty`) |
| `f08_rdf_multi_ont_o2_annot.rdf` | `CONS` / `CONS` | `RC2` (`meta` classified as `AnnotationProperty`) |
| `f09_rdf_anon_ont_versioniri.rdf` | `CONS` / `CONS` | `RC2` (`owl:versionIRI` misclassified as `AnnotationProperty`) / `CONS` |
