80 sources, five revisions each (load, delete one axiom, add it back, delete a batch, add it back). Sessions: three repetitions; fresh runs: one repetition of the three distinct revisions (002 and 004 are byte-identical to 000 and reuse its run). Times: wall-clock seconds per revision; memory: sampled peak of the process tree.

### Coverage and agreement (all repetitions)

| configuration | revisions answered | timeout | memout | error / refused | not reached after a failure | answers differing from majority |
|---|---:|---:|---:|---:|---:|---:|
| KM 2.0.1, CLI session | 1170 | 3 | 0 | 1 | 12 | 0 |
| KM 2.0.1, Protégé plugin | 1165 | 4 | 0 | 1 | 16 | 0 |
| KM 2.0.1, fresh per revision | 234 | 3 | 0 | 1 | 0 | 0 |
| KM 1.9.0 with the nominal fix, CLI session | 1170 | 3 | 0 | 1 | 12 | 0 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 1140 | 6 | 0 | 4 | 36 | 0 |
| KM 1.9.0 with the nominal fix, fresh per revision | 234 | 3 | 0 | 1 | 0 | 0 |
| KM head, CLI session (`km incremental-source`) | 1170 | 3 | 0 | 1 | 12 | 0 |
| KM 1.7.0, CLI session | 1170 | 3 | 0 | 1 | 12 | 0 |
| KM head, Protégé plugin (OWL API, flush) | 1140 | 6 | 0 | 4 | 36 | 0 |
| KM 1.7.0, Protégé plugin | 1133 | 8 | 0 | 4 | 41 | 0 |
| KM head, fresh `km classify` per revision | 234 | 3 | 0 | 1 | 0 | 0 |
| KM 1.7.0, fresh per revision | 234 | 3 | 0 | 1 | 0 | 0 |
| Konclude 0.7.0-1138, fresh per revision | 234 | 0 | 3 | 1 | 0 | 0 |
| ELK 0.6.0 (incremental) | 1155 | 6 | 0 | 1 | 24 | 180 |
| Whelk 2.0.0 | 1131 | 11 | 0 | 1 | 43 | 141 |
| HermiT 1.4.5.519 (re-classifies) | 1055 | 23 | 0 | 4 | 104 | 0 |
| Openllet 2.6.5 | 936 | 41 | 0 | 11 | 198 | 15 |
| Openllet 2.6.5 incremental (modularity) | 723 | 41 | 0 | 81 | 341 | 18 |
| JFact 5.0.3 | 790 | 76 | 0 | 4 | 316 | 102 |
| FaCT++ 1.6.5 | 930 | 33 | 0 | 19 | 204 | 15 |

### Median time per revision kind (seconds), over answered revisions

| configuration | load | delete 1 | add 1 back | delete batch | add batch back | median memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|
| KM 2.0.1, CLI session | 0.284 | 0.070 | 0.053 | 0.087 | 0.053 | 43 |
| KM 2.0.1, Protégé plugin | 4.797 | 1.064 | 0.609 | 0.859 | 0.561 | 225 |
| KM 2.0.1, fresh per revision | 0.136 | 0.135 | 0.136 | 0.129 | 0.136 | 35 |
| KM 1.9.0 with the nominal fix, CLI session | 0.280 | 0.059 | 0.053 | 0.091 | 0.052 | 43 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 5.880 | 0.893 | 0.649 | 0.674 | 0.580 | 232 |
| KM 1.9.0 with the nominal fix, fresh per revision | 0.137 | 0.138 | 0.137 | 0.141 | 0.137 | 33 |
| KM head, CLI session (`km incremental-source`) | 0.319 | 0.065 | 0.054 | 0.095 | 0.054 | 42 |
| KM 1.7.0, CLI session | 0.305 | 0.078 | 0.057 | 0.092 | 0.056 | 42 |
| KM head, Protégé plugin (OWL API, flush) | 6.182 | 1.193 | 0.752 | 0.943 | 0.636 | 238 |
| KM 1.7.0, Protégé plugin | 6.060 | 1.027 | 0.655 | 0.875 | 0.566 | 228 |
| KM head, fresh `km classify` per revision | 0.127 | 0.140 | 0.127 | 0.124 | 0.127 | 34 |
| KM 1.7.0, fresh per revision | 0.131 | 0.124 | 0.131 | 0.147 | 0.131 | 33 |
| Konclude 0.7.0-1138, fresh per revision | 0.195 | 0.207 | 0.195 | 0.213 | 0.195 | 53 |
| ELK 0.6.0 (incremental) | 6.935 | 0.864 | 0.777 | 0.823 | 0.710 | 180 |
| Whelk 2.0.0 | 8.061 | 2.406 | 2.002 | 1.677 | 1.655 | 219 |
| HermiT 1.4.5.519 (re-classifies) | 6.639 | 2.043 | 1.907 | 1.533 | 1.421 | 180 |
| Openllet 2.6.5 | 5.650 | 1.663 | 1.196 | 1.098 | 1.008 | 185 |
| Openllet 2.6.5 incremental (modularity) | 7.588 | 1.257 | 1.308 | 1.744 | 1.131 | 191 |
| JFact 5.0.3 | 4.623 | 0.683 | 0.445 | 0.410 | 0.399 | 167 |
| FaCT++ 1.6.5 | 3.689 | 0.711 | 0.616 | 0.547 | 0.548 | 149 |

### Updates (revisions 001-004) answered by both KM head, CLI session (`km incremental-source`) and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 2.0.1, CLI session | 312 | 214.6 | 225.0 | 189 |
| KM 2.0.1, Protégé plugin | 312 | 214.6 | 2,354.5 | 312 |
| KM 2.0.1, fresh per revision | 312 | 214.6 | 376.6 | 196 |
| KM 1.9.0 with the nominal fix, CLI session | 312 | 214.6 | 212.7 | 119 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 304 | 162.5 | 1,716.4 | 303 |
| KM 1.9.0 with the nominal fix, fresh per revision | 312 | 214.6 | 348.2 | 201 |
| KM 1.7.0, CLI session | 312 | 214.6 | 217.2 | 159 |
| KM head, Protégé plugin (OWL API, flush) | 304 | 162.5 | 1,903.5 | 304 |
| KM 1.7.0, Protégé plugin | 304 | 162.5 | 1,915.6 | 304 |
| KM head, fresh `km classify` per revision | 312 | 214.6 | 386.7 | 208 |
| KM 1.7.0, fresh per revision | 312 | 214.6 | 397.7 | 224 |
| Konclude 0.7.0-1138, fresh per revision | 312 | 214.6 | 922.0 | 254 |
| ELK 0.6.0 (incremental) | 260 | 157.1 | 1,761.4 | 258 |
| Whelk 2.0.0 | 264 | 157.8 | 4,050.3 | 264 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 110.2 | 4,240.8 | 284 |
| Openllet 2.6.5 | 245 | 31.0 | 2,078.2 | 245 |
| Openllet 2.6.5 incremental (modularity) | 176 | 25.2 | 2,564.2 | 176 |
| JFact 5.0.3 | 184 | 15.4 | 1,331.5 | 184 |
| FaCT++ 1.6.5 | 244 | 37.2 | 3,359.0 | 244 |

### Updates (revisions 001-004) answered by both KM head, Protégé plugin (OWL API, flush) and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 2.0.1, CLI session | 304 | 1,903.5 | 164.3 | 0 |
| KM 2.0.1, Protégé plugin | 304 | 1,903.5 | 1,762.3 | 175 |
| KM 2.0.1, fresh per revision | 304 | 1,903.5 | 338.2 | 9 |
| KM 1.9.0 with the nominal fix, CLI session | 304 | 1,903.5 | 165.1 | 0 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 304 | 1,903.5 | 1,716.4 | 112 |
| KM 1.9.0 with the nominal fix, fresh per revision | 304 | 1,903.5 | 309.1 | 9 |
| KM head, CLI session (`km incremental-source`) | 304 | 1,903.5 | 162.5 | 0 |
| KM 1.7.0, CLI session | 304 | 1,903.5 | 166.5 | 0 |
| KM 1.7.0, Protégé plugin | 304 | 1,903.5 | 1,915.6 | 118 |
| KM head, fresh `km classify` per revision | 304 | 1,903.5 | 343.6 | 9 |
| KM 1.7.0, fresh per revision | 304 | 1,903.5 | 355.0 | 8 |
| Konclude 0.7.0-1138, fresh per revision | 304 | 1,903.5 | 729.1 | 10 |
| ELK 0.6.0 (incremental) | 260 | 1,883.5 | 1,761.4 | 157 |
| Whelk 2.0.0 | 264 | 1,887.8 | 4,050.3 | 263 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 1,650.2 | 4,240.8 | 271 |
| Openllet 2.6.5 | 241 | 408.4 | 2,076.7 | 220 |
| Openllet 2.6.5 incremental (modularity) | 172 | 331.6 | 2,562.5 | 166 |
| JFact 5.0.3 | 184 | 168.1 | 1,331.5 | 176 |
| FaCT++ 1.6.5 | 244 | 503.9 | 3,359.0 | 171 |

### Updates (revisions 001-004) answered by both KM 2.0.1, CLI session and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 2.0.1, Protégé plugin | 312 | 225.0 | 2,354.5 | 312 |
| KM 2.0.1, fresh per revision | 312 | 225.0 | 376.6 | 196 |
| KM 1.9.0 with the nominal fix, CLI session | 312 | 225.0 | 212.7 | 90 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 304 | 164.3 | 1,716.4 | 304 |
| KM 1.9.0 with the nominal fix, fresh per revision | 312 | 225.0 | 348.2 | 191 |
| KM head, CLI session (`km incremental-source`) | 312 | 225.0 | 214.6 | 123 |
| KM 1.7.0, CLI session | 312 | 225.0 | 217.2 | 133 |
| KM head, Protégé plugin (OWL API, flush) | 304 | 164.3 | 1,903.5 | 304 |
| KM 1.7.0, Protégé plugin | 304 | 164.3 | 1,915.6 | 304 |
| KM head, fresh `km classify` per revision | 312 | 225.0 | 386.7 | 204 |
| KM 1.7.0, fresh per revision | 312 | 225.0 | 397.7 | 213 |
| Konclude 0.7.0-1138, fresh per revision | 312 | 225.0 | 922.0 | 245 |
| ELK 0.6.0 (incremental) | 260 | 159.8 | 1,761.4 | 258 |
| Whelk 2.0.0 | 264 | 160.5 | 4,050.3 | 264 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 105.7 | 4,240.8 | 284 |
| Openllet 2.6.5 | 245 | 28.9 | 2,078.2 | 245 |
| Openllet 2.6.5 incremental (modularity) | 176 | 23.3 | 2,564.2 | 176 |
| JFact 5.0.3 | 184 | 14.7 | 1,331.5 | 184 |
| FaCT++ 1.6.5 | 244 | 34.1 | 3,359.0 | 244 |

### Updates (revisions 001-004) answered by both KM 2.0.1, Protégé plugin and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 2.0.1, CLI session | 312 | 2,354.5 | 225.0 | 0 |
| KM 2.0.1, fresh per revision | 312 | 2,354.5 | 376.6 | 9 |
| KM 1.9.0 with the nominal fix, CLI session | 312 | 2,354.5 | 212.7 | 0 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 304 | 1,762.3 | 1,716.4 | 84 |
| KM 1.9.0 with the nominal fix, fresh per revision | 312 | 2,354.5 | 348.2 | 7 |
| KM head, CLI session (`km incremental-source`) | 312 | 2,354.5 | 214.6 | 0 |
| KM 1.7.0, CLI session | 312 | 2,354.5 | 217.2 | 0 |
| KM head, Protégé plugin (OWL API, flush) | 304 | 1,762.3 | 1,903.5 | 129 |
| KM 1.7.0, Protégé plugin | 304 | 1,762.3 | 1,915.6 | 118 |
| KM head, fresh `km classify` per revision | 312 | 2,354.5 | 386.7 | 10 |
| KM 1.7.0, fresh per revision | 312 | 2,354.5 | 397.7 | 9 |
| Konclude 0.7.0-1138, fresh per revision | 312 | 2,354.5 | 922.0 | 8 |
| ELK 0.6.0 (incremental) | 260 | 1,741.8 | 1,761.4 | 147 |
| Whelk 2.0.0 | 264 | 1,745.7 | 4,050.3 | 263 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 1,488.4 | 4,240.8 | 266 |
| Openllet 2.6.5 | 245 | 414.1 | 2,078.2 | 220 |
| Openllet 2.6.5 incremental (modularity) | 176 | 332.3 | 2,564.2 | 164 |
| JFact 5.0.3 | 184 | 162.0 | 1,331.5 | 180 |
| FaCT++ 1.6.5 | 244 | 489.2 | 3,359.0 | 176 |

### Updates (revisions 001-004) answered by both KM 1.9.0 with the nominal fix, CLI session and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 2.0.1, CLI session | 312 | 212.7 | 225.0 | 222 |
| KM 2.0.1, Protégé plugin | 312 | 212.7 | 2,354.5 | 312 |
| KM 2.0.1, fresh per revision | 312 | 212.7 | 376.6 | 201 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 304 | 165.1 | 1,716.4 | 304 |
| KM 1.9.0 with the nominal fix, fresh per revision | 312 | 212.7 | 348.2 | 199 |
| KM head, CLI session (`km incremental-source`) | 312 | 212.7 | 214.6 | 193 |
| KM 1.7.0, CLI session | 312 | 212.7 | 217.2 | 205 |
| KM head, Protégé plugin (OWL API, flush) | 304 | 165.1 | 1,903.5 | 304 |
| KM 1.7.0, Protégé plugin | 304 | 165.1 | 1,915.6 | 304 |
| KM head, fresh `km classify` per revision | 312 | 212.7 | 386.7 | 211 |
| KM 1.7.0, fresh per revision | 312 | 212.7 | 397.7 | 232 |
| Konclude 0.7.0-1138, fresh per revision | 312 | 212.7 | 922.0 | 252 |
| ELK 0.6.0 (incremental) | 260 | 160.9 | 1,761.4 | 258 |
| Whelk 2.0.0 | 264 | 161.5 | 4,050.3 | 264 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 114.1 | 4,240.8 | 284 |
| Openllet 2.6.5 | 245 | 28.3 | 2,078.2 | 245 |
| Openllet 2.6.5 incremental (modularity) | 176 | 22.8 | 2,564.2 | 176 |
| JFact 5.0.3 | 184 | 14.3 | 1,331.5 | 184 |
| FaCT++ 1.6.5 | 244 | 33.5 | 3,359.0 | 244 |

### Updates (revisions 001-004) answered by both KM 1.9.0 with the nominal fix, Protégé plugin and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 2.0.1, CLI session | 304 | 1,716.4 | 164.3 | 0 |
| KM 2.0.1, Protégé plugin | 304 | 1,716.4 | 1,762.3 | 220 |
| KM 2.0.1, fresh per revision | 304 | 1,716.4 | 338.2 | 11 |
| KM 1.9.0 with the nominal fix, CLI session | 304 | 1,716.4 | 165.1 | 0 |
| KM 1.9.0 with the nominal fix, fresh per revision | 304 | 1,716.4 | 309.1 | 9 |
| KM head, CLI session (`km incremental-source`) | 304 | 1,716.4 | 162.5 | 1 |
| KM 1.7.0, CLI session | 304 | 1,716.4 | 166.5 | 1 |
| KM head, Protégé plugin (OWL API, flush) | 304 | 1,716.4 | 1,903.5 | 192 |
| KM 1.7.0, Protégé plugin | 304 | 1,716.4 | 1,915.6 | 177 |
| KM head, fresh `km classify` per revision | 304 | 1,716.4 | 343.6 | 8 |
| KM 1.7.0, fresh per revision | 304 | 1,716.4 | 355.0 | 11 |
| Konclude 0.7.0-1138, fresh per revision | 304 | 1,716.4 | 729.1 | 12 |
| ELK 0.6.0 (incremental) | 260 | 1,698.2 | 1,761.4 | 170 |
| Whelk 2.0.0 | 264 | 1,702.5 | 4,050.3 | 262 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 1,472.5 | 4,240.8 | 273 |
| Openllet 2.6.5 | 241 | 403.6 | 2,076.7 | 227 |
| Openllet 2.6.5 incremental (modularity) | 172 | 323.6 | 2,562.5 | 170 |
| JFact 5.0.3 | 184 | 164.4 | 1,331.5 | 184 |
| FaCT++ 1.6.5 | 244 | 472.3 | 3,359.0 | 194 |
