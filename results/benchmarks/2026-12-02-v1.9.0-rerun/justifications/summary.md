406 queries from 167 sources; up to 10 justifications per query; input of every run: the STAR module of the query (2-256 logical axioms). Times: wall-clock seconds of the whole process (JVM start and ontology loading included); for the Java tools the generator call alone is also shown.

### All queries

| configuration | queries | answered | timeout | error | median time (s) | median generator time (s) | justifications returned | correct | not minimal | not entailed | queries with fewer than all (said so) | queries with fewer than all (claimed all) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.0, CLI (`km explain`) | 406 | 319 | 10 | 77 | 1.27 | - | 1021 | 1018 | 3 | 0 | 27 | 0 |
| KM 1.9.0, CLI with --max-axioms 4096 | 406 | 367 | 39 | 0 | 1.42 | - | 1109 | 1106 | 3 | 0 | 0 | 0 |
| KM 1.9.0, Protégé plugin (OWL Explanation API) | 406 | 291 | 11 | 104 | 3.35 | 1.15 | 883 | 880 | 3 | 0 | 0 | 0 |
| KM head, CLI (`km explain`) | 406 | 312 | 15 | 79 | 2.50 | - | 972 | 965 | 7 | 0 | 23 | 0 |
| KM head, CLI with --max-axioms 4096 | 406 | 360 | 44 | 2 | 2.46 | - | 1049 | 1039 | 10 | 0 | 0 | 0 |
| KM 1.7.0, CLI | 406 | 317 | 10 | 79 | 2.03 | - | 1010 | 1003 | 7 | 0 | 23 | 0 |
| KM head, Protégé plugin (OWL Explanation API) | 406 | 285 | 15 | 106 | 3.70 | 1.42 | 836 | 829 | 7 | 0 | 0 | 0 |
| KM 1.7.0, Protégé plugin | 406 | 289 | 10 | 107 | 3.44 | 1.24 | 869 | 862 | 7 | 0 | 0 | 0 |
| OWL Explanation + HermiT | 406 | 405 | 1 | 0 | 3.73 | 1.55 | 1401 | 1401 | 0 | 0 | 0 | 0 |
| OWL Explanation + Openllet | 406 | 350 | 16 | 40 | 3.06 | 1.13 | 1011 | 1011 | 0 | 0 | 0 | 0 |
| OWL Explanation + JFact | 406 | 339 | 61 | 6 | 3.16 | 1.19 | 998 | 998 | 0 | 0 | 0 | 0 |
| OWL Explanation + FaCT++ | 406 | 389 | 17 | 0 | 1.88 | 0.42 | 1273 | 1269 | 4 | 0 | 0 | 0 |
| OWL Explanation + ELK | 406 | 405 | 1 | 0 | 3.11 | 1.28 | 767 | 767 | 0 | 0 | 0 | 165 |

### Sources: fuzz-blocking

| configuration | queries | answered | timeout | error | median time (s) | median generator time (s) | justifications returned | correct | not minimal | not entailed | queries with fewer than all (said so) | queries with fewer than all (claimed all) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.0, CLI (`km explain`) | 76 | 66 | 10 | 0 | 3.40 | - | 307 | 307 | 0 | 0 | 0 | 0 |
| KM 1.9.0, CLI with --max-axioms 4096 | 76 | 66 | 10 | 0 | 3.39 | - | 307 | 307 | 0 | 0 | 0 | 0 |
| KM 1.9.0, Protégé plugin (OWL Explanation API) | 76 | 65 | 11 | 0 | 5.55 | 3.61 | 297 | 297 | 0 | 0 | 0 | 0 |
| KM head, CLI (`km explain`) | 76 | 61 | 14 | 1 | 3.96 | - | 263 | 263 | 0 | 0 | 1 | 0 |
| KM head, CLI with --max-axioms 4096 | 76 | 59 | 16 | 1 | 4.80 | - | 244 | 244 | 0 | 0 | 0 | 0 |
| KM 1.7.0, CLI | 76 | 65 | 10 | 1 | 4.95 | - | 296 | 296 | 0 | 0 | 1 | 0 |
| KM head, Protégé plugin (OWL Explanation API) | 76 | 61 | 14 | 1 | 6.24 | 3.87 | 264 | 264 | 0 | 0 | 0 | 0 |
| KM 1.7.0, Protégé plugin | 76 | 65 | 10 | 1 | 7.10 | 4.64 | 297 | 297 | 0 | 0 | 0 | 0 |
| OWL Explanation + HermiT | 76 | 76 | 0 | 0 | 3.97 | 1.62 | 392 | 392 | 0 | 0 | 0 | 0 |
| OWL Explanation + Openllet | 76 | 36 | 1 | 39 | 2.71 | 0.87 | 102 | 102 | 0 | 0 | 0 | 0 |
| OWL Explanation + JFact | 76 | 29 | 47 | 0 | 2.56 | 0.74 | 65 | 65 | 0 | 0 | 0 | 0 |
| OWL Explanation + FaCT++ | 76 | 60 | 16 | 0 | 1.70 | 0.38 | 264 | 260 | 4 | 0 | 0 | 0 |
| OWL Explanation + ELK | 76 | 76 | 0 | 0 | 2.27 | 0.65 | 8 | 8 | 0 | 0 | 0 | 75 |

### Sources: fuzz-standard

| configuration | queries | answered | timeout | error | median time (s) | median generator time (s) | justifications returned | correct | not minimal | not entailed | queries with fewer than all (said so) | queries with fewer than all (claimed all) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.0, CLI (`km explain`) | 35 | 35 | 0 | 0 | 0.84 | - | 89 | 86 | 3 | 0 | 0 | 0 |
| KM 1.9.0, CLI with --max-axioms 4096 | 35 | 35 | 0 | 0 | 0.92 | - | 89 | 86 | 3 | 0 | 0 | 0 |
| KM 1.9.0, Protégé plugin (OWL Explanation API) | 35 | 35 | 0 | 0 | 3.12 | 1.05 | 89 | 86 | 3 | 0 | 0 | 0 |
| KM head, CLI (`km explain`) | 35 | 35 | 0 | 0 | 1.36 | - | 91 | 84 | 7 | 0 | 0 | 0 |
| KM head, CLI with --max-axioms 4096 | 35 | 35 | 0 | 0 | 2.54 | - | 91 | 84 | 7 | 0 | 0 | 0 |
| KM 1.7.0, CLI | 35 | 35 | 0 | 0 | 0.73 | - | 91 | 84 | 7 | 0 | 0 | 0 |
| KM head, Protégé plugin (OWL Explanation API) | 35 | 35 | 0 | 0 | 3.26 | 1.25 | 91 | 84 | 7 | 0 | 0 | 0 |
| KM 1.7.0, Protégé plugin | 35 | 35 | 0 | 0 | 2.85 | 0.80 | 91 | 84 | 7 | 0 | 0 | 0 |
| OWL Explanation + HermiT | 35 | 35 | 0 | 0 | 2.86 | 1.00 | 88 | 88 | 0 | 0 | 0 | 0 |
| OWL Explanation + Openllet | 35 | 34 | 0 | 1 | 2.65 | 0.78 | 78 | 78 | 0 | 0 | 0 | 0 |
| OWL Explanation + JFact | 35 | 30 | 5 | 0 | 2.60 | 0.75 | 69 | 69 | 0 | 0 | 0 | 0 |
| OWL Explanation + FaCT++ | 35 | 35 | 0 | 0 | 1.66 | 0.25 | 88 | 88 | 0 | 0 | 0 | 0 |
| OWL Explanation + ELK | 35 | 35 | 0 | 0 | 2.40 | 0.67 | 2 | 2 | 0 | 0 | 0 | 34 |

### Sources: real

| configuration | queries | answered | timeout | error | median time (s) | median generator time (s) | justifications returned | correct | not minimal | not entailed | queries with fewer than all (said so) | queries with fewer than all (claimed all) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.0, CLI (`km explain`) | 136 | 101 | 0 | 35 | 0.48 | - | 324 | 324 | 0 | 0 | 9 | 0 |
| KM 1.9.0, CLI with --max-axioms 4096 | 136 | 135 | 1 | 0 | 1.04 | - | 425 | 425 | 0 | 0 | 0 | 0 |
| KM 1.9.0, Protégé plugin (OWL Explanation API) | 136 | 96 | 0 | 40 | 3.12 | 0.97 | 298 | 298 | 0 | 0 | 0 | 0 |
| KM head, CLI (`km explain`) | 136 | 101 | 0 | 35 | 1.12 | - | 326 | 326 | 0 | 0 | 8 | 0 |
| KM head, CLI with --max-axioms 4096 | 136 | 135 | 1 | 0 | 1.12 | - | 428 | 425 | 3 | 0 | 0 | 0 |
| KM 1.7.0, CLI | 136 | 101 | 0 | 35 | 1.48 | - | 326 | 326 | 0 | 0 | 8 | 0 |
| KM head, Protégé plugin (OWL Explanation API) | 136 | 94 | 0 | 42 | 3.29 | 1.12 | 285 | 285 | 0 | 0 | 0 | 0 |
| KM 1.7.0, Protégé plugin | 136 | 94 | 0 | 42 | 3.30 | 1.01 | 285 | 285 | 0 | 0 | 0 | 0 |
| OWL Explanation + HermiT | 136 | 136 | 0 | 0 | 3.54 | 1.30 | 434 | 434 | 0 | 0 | 0 | 0 |
| OWL Explanation + Openllet | 136 | 133 | 3 | 0 | 3.19 | 1.11 | 405 | 405 | 0 | 0 | 0 | 0 |
| OWL Explanation + JFact | 136 | 133 | 0 | 3 | 3.19 | 1.16 | 431 | 431 | 0 | 0 | 0 | 0 |
| OWL Explanation + FaCT++ | 136 | 136 | 0 | 0 | 1.85 | 0.37 | 434 | 434 | 0 | 0 | 0 | 0 |
| OWL Explanation + ELK | 136 | 136 | 0 | 0 | 3.53 | 1.56 | 407 | 407 | 0 | 0 | 0 | 8 |

### Sources: scaled

| configuration | queries | answered | timeout | error | median time (s) | median generator time (s) | justifications returned | correct | not minimal | not entailed | queries with fewer than all (said so) | queries with fewer than all (claimed all) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.0, CLI (`km explain`) | 159 | 117 | 0 | 42 | 1.94 | - | 301 | 301 | 0 | 0 | 18 | 0 |
| KM 1.9.0, CLI with --max-axioms 4096 | 159 | 131 | 28 | 0 | 2.60 | - | 288 | 288 | 0 | 0 | 0 | 0 |
| KM 1.9.0, Protégé plugin (OWL Explanation API) | 159 | 95 | 0 | 64 | 3.22 | 1.04 | 199 | 199 | 0 | 0 | 0 | 0 |
| KM head, CLI (`km explain`) | 159 | 115 | 1 | 43 | 3.37 | - | 292 | 292 | 0 | 0 | 14 | 0 |
| KM head, CLI with --max-axioms 4096 | 159 | 131 | 27 | 1 | 2.83 | - | 286 | 286 | 0 | 0 | 0 | 0 |
| KM 1.7.0, CLI | 159 | 116 | 0 | 43 | 2.89 | - | 297 | 297 | 0 | 0 | 14 | 0 |
| KM head, Protégé plugin (OWL Explanation API) | 159 | 95 | 1 | 63 | 3.32 | 1.20 | 196 | 196 | 0 | 0 | 0 | 0 |
| KM 1.7.0, Protégé plugin | 159 | 95 | 0 | 64 | 3.19 | 1.20 | 196 | 196 | 0 | 0 | 0 | 0 |
| OWL Explanation + HermiT | 159 | 158 | 1 | 0 | 4.13 | 2.24 | 487 | 487 | 0 | 0 | 0 | 0 |
| OWL Explanation + Openllet | 159 | 147 | 12 | 0 | 3.33 | 1.50 | 426 | 426 | 0 | 0 | 0 | 0 |
| OWL Explanation + JFact | 159 | 147 | 9 | 3 | 3.55 | 1.62 | 433 | 433 | 0 | 0 | 0 | 0 |
| OWL Explanation + FaCT++ | 159 | 158 | 1 | 0 | 1.99 | 0.59 | 487 | 487 | 0 | 0 | 0 | 0 |
| OWL Explanation + ELK | 159 | 158 | 1 | 0 | 3.61 | 1.67 | 350 | 350 | 0 | 0 | 0 | 48 |

### Time on queries answered by both, against KM head (CLI)

| configuration | common queries | total KM head (s) | total other (s) | KM head faster on |
|---|---:|---:|---:|---:|
| KM 1.9.0, CLI (`km explain`) | 312 | 5,638.2 | 3,438.0 | 54 |
| KM 1.9.0, CLI with --max-axioms 4096 | 298 | 4,882.7 | 3,367.2 | 57 |
| KM 1.9.0, Protégé plugin (OWL Explanation API) | 285 | 4,345.6 | 2,516.4 | 183 |
| KM head, CLI with --max-axioms 4096 | 296 | 4,412.5 | 5,198.4 | 146 |
| KM 1.7.0, CLI | 312 | 5,638.2 | 4,101.7 | 116 |
| KM head, Protégé plugin (OWL Explanation API) | 285 | 4,191.0 | 3,749.8 | 213 |
| KM 1.7.0, Protégé plugin | 285 | 4,191.0 | 2,747.4 | 182 |
| OWL Explanation + HermiT | 311 | 5,605.8 | 1,570.8 | 176 |
| OWL Explanation + Openllet | 277 | 3,622.1 | 1,041.8 | 160 |
| OWL Explanation + JFact | 271 | 3,593.2 | 1,045.5 | 159 |
| OWL Explanation + FaCT++ | 301 | 4,730.1 | 718.2 | 133 |
| OWL Explanation + ELK | 311 | 5,605.8 | 1,153.7 | 170 |
