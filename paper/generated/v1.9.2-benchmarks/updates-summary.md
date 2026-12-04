80 sources, five revisions each (load, delete one axiom, add it back, delete a batch, add it back). Sessions: three repetitions; fresh runs: one repetition of the three distinct revisions (002 and 004 are byte-identical to 000 and reuse its run). Times: wall-clock seconds per revision; memory: sampled peak of the process tree.

### Coverage and agreement (all repetitions)

| configuration | revisions answered | timeout | memout | error / refused | not reached after a failure | answers differing from majority |
|---|---:|---:|---:|---:|---:|---:|
| KM 1.9.2, CLI session | 1170 | 3 | 0 | 1 | 12 | 0 |
| KM 1.9.2, Protégé plugin | 1135 | 7 | 0 | 4 | 40 | 0 |
| KM 1.9.2, fresh per revision | 234 | 3 | 0 | 1 | 0 | 0 |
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
| KM 1.9.2, CLI session | 0.285 | 0.062 | 0.051 | 0.079 | 0.051 | 42 |
| KM 1.9.2, Protégé plugin | 4.843 | 0.890 | 0.566 | 0.695 | 0.505 | 222 |
| KM 1.9.2, fresh per revision | 0.134 | 0.122 | 0.134 | 0.130 | 0.134 | 34 |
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
| KM 1.9.2, CLI session | 312 | 214.6 | 211.2 | 109 |
| KM 1.9.2, Protégé plugin | 304 | 162.5 | 1,703.3 | 304 |
| KM 1.9.2, fresh per revision | 312 | 214.6 | 373.5 | 211 |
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
| KM 1.9.2, CLI session | 304 | 1,903.5 | 160.0 | 0 |
| KM 1.9.2, Protégé plugin | 304 | 1,903.5 | 1,703.3 | 112 |
| KM 1.9.2, fresh per revision | 304 | 1,903.5 | 330.0 | 12 |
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

### Updates (revisions 001-004) answered by both KM 1.9.2, CLI session and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2, Protégé plugin | 304 | 160.0 | 1,703.3 | 304 |
| KM 1.9.2, fresh per revision | 312 | 211.2 | 373.5 | 219 |
| KM 1.9.0 with the nominal fix, CLI session | 312 | 211.2 | 212.7 | 186 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 304 | 160.0 | 1,716.4 | 304 |
| KM 1.9.0 with the nominal fix, fresh per revision | 312 | 211.2 | 348.2 | 207 |
| KM head, CLI session (`km incremental-source`) | 312 | 211.2 | 214.6 | 203 |
| KM 1.7.0, CLI session | 312 | 211.2 | 217.2 | 220 |
| KM head, Protégé plugin (OWL API, flush) | 304 | 160.0 | 1,903.5 | 304 |
| KM 1.7.0, Protégé plugin | 304 | 160.0 | 1,915.6 | 304 |
| KM head, fresh `km classify` per revision | 312 | 211.2 | 386.7 | 216 |
| KM 1.7.0, fresh per revision | 312 | 211.2 | 397.7 | 233 |
| Konclude 0.7.0-1138, fresh per revision | 312 | 211.2 | 922.0 | 261 |
| ELK 0.6.0 (incremental) | 260 | 155.8 | 1,761.4 | 258 |
| Whelk 2.0.0 | 264 | 156.4 | 4,050.3 | 264 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 108.4 | 4,240.8 | 284 |
| Openllet 2.6.5 | 245 | 28.8 | 2,078.2 | 245 |
| Openllet 2.6.5 incremental (modularity) | 176 | 23.1 | 2,564.2 | 176 |
| JFact 5.0.3 | 184 | 14.9 | 1,331.5 | 184 |
| FaCT++ 1.6.5 | 244 | 33.9 | 3,359.0 | 244 |

### Updates (revisions 001-004) answered by both KM 1.9.2, Protégé plugin and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2, CLI session | 304 | 1,703.3 | 160.0 | 0 |
| KM 1.9.2, fresh per revision | 304 | 1,703.3 | 330.0 | 14 |
| KM 1.9.0 with the nominal fix, CLI session | 304 | 1,703.3 | 165.1 | 0 |
| KM 1.9.0 with the nominal fix, Protégé plugin | 304 | 1,703.3 | 1,716.4 | 162 |
| KM 1.9.0 with the nominal fix, fresh per revision | 304 | 1,703.3 | 309.1 | 9 |
| KM head, CLI session (`km incremental-source`) | 304 | 1,703.3 | 162.5 | 0 |
| KM 1.7.0, CLI session | 304 | 1,703.3 | 166.5 | 0 |
| KM head, Protégé plugin (OWL API, flush) | 304 | 1,703.3 | 1,903.5 | 192 |
| KM 1.7.0, Protégé plugin | 304 | 1,703.3 | 1,915.6 | 181 |
| KM head, fresh `km classify` per revision | 304 | 1,703.3 | 343.6 | 8 |
| KM 1.7.0, fresh per revision | 304 | 1,703.3 | 355.0 | 11 |
| Konclude 0.7.0-1138, fresh per revision | 304 | 1,703.3 | 729.1 | 9 |
| ELK 0.6.0 (incremental) | 260 | 1,684.0 | 1,761.4 | 183 |
| Whelk 2.0.0 | 264 | 1,687.9 | 4,050.3 | 262 |
| HermiT 1.4.5.519 (re-classifies) | 284 | 1,452.7 | 4,240.8 | 269 |
| Openllet 2.6.5 | 241 | 388.7 | 2,076.7 | 221 |
| Openllet 2.6.5 incremental (modularity) | 172 | 317.1 | 2,562.5 | 167 |
| JFact 5.0.3 | 184 | 152.5 | 1,331.5 | 178 |
| FaCT++ 1.6.5 | 244 | 455.7 | 3,359.0 | 186 |

### Updates (revisions 001-004) answered by both KM 1.9.0 with the nominal fix, CLI session and the other configuration

Per source and revision the median over repetitions; totals over the common set.

| configuration | common revisions | total, left (s) | total, other (s) | left faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2, CLI session | 312 | 212.7 | 211.2 | 126 |
| KM 1.9.2, Protégé plugin | 304 | 165.1 | 1,703.3 | 304 |
| KM 1.9.2, fresh per revision | 312 | 212.7 | 373.5 | 213 |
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
| KM 1.9.2, CLI session | 304 | 1,716.4 | 160.0 | 0 |
| KM 1.9.2, Protégé plugin | 304 | 1,716.4 | 1,703.3 | 142 |
| KM 1.9.2, fresh per revision | 304 | 1,716.4 | 330.0 | 18 |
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
