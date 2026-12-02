# Results

480 inputs. Times are wall-clock seconds of the measured run, memory the peak resident memory of the process tree. Medians and totals are over the inputs the reasoner solved.

### Classification

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 1 | 0 | 0 | 0.06 | 349 | 19 | 3,703 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 1 | 0 | 0 | 2.46 | 1,923 | 150 | 4,498 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 1 | 0 | 0 | 0.08 | 381 | 19 | 3,696 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 1 | 0 | 0 | 2.73 | 2,270 | 260 | 4,896 |
| KM 1.9.0 (CLI) | 479 | 1 | 0 | 0 | 0.10 | 418 | 19 | 3,705 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 2 | 0 | 0 | 2.56 | 2,038 | 243 | 4,878 |
| KM head (CLI) | 479 | 1 | 0 | 0 | 0.07 | 340 | 20 | 3,679 |
| KM 1.7.0 (CLI) | 479 | 1 | 0 | 0 | 0.08 | 388 | 18 | 2,598 |
| KM head (Protégé plugin, OWL API) | 478 | 2 | 0 | 0 | 2.58 | 2,181 | 188 | 4,868 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 2 | 0 | 0 | 2.55 | 1,965 | 228 | 4,868 |
| Konclude 0.7.0-1138 | 472 | 8 | 0 | 0 | 0.04 | 200 | 25 | 2,191 |
| Konclude master (unreleased) | 480 | 0 | 0 | 0 | 0.05 | 192 | 64 | 2,183 |
| HermiT 1.4.5.519 | 471 | 8 | 0 | 1 | 1.74 | 1,440 | 105 | 576 |
| Openllet 2.6.5 | 356 | 29 | 0 | 95 | 1.73 | 762 | 105 | 353 |
| JFact 5.0.3 | 428 | 29 | 0 | 23 | 1.69 | 995 | 108 | 214 |
| FaCT++ 1.6.5 | 463 | 15 | 0 | 2 | 1.17 | 1,144 | 85 | 745 |
| Sequoia 0.6.1-alpha | 262 | 42 | 0 | 176 | 3.09 | 1,099 | 195 | 8,146 |
| OxidOWL 2.1.2 | 416 | 62 | 2 | 0 | 0.05 | 63 | 16 | 143 |
| RustDL 0.4.44 | 462 | 18 | 0 | 0 | 0.02 | 591 | 15 | 1,763 |
| ELK 0.6.0 | 480 | 0 | 0 | 0 | 1.70 | 1,252 | 122 | 3,926 |
| Whelk 2.0.0 | 479 | 1 | 0 | 0 | 1.86 | 1,862 | 125 | 2,180 |

### Consistency

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 1 | 0 | 0 | 0.06 | 349 | 19 | 3,703 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 1 | 0 | 0 | 2.44 | 1,843 | 146 | 4,522 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 1 | 0 | 0 | 0.08 | 381 | 19 | 3,696 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 1 | 0 | 0 | 2.68 | 2,177 | 168 | 4,900 |
| KM 1.9.0 (CLI) | 479 | 1 | 0 | 0 | 0.10 | 418 | 19 | 3,705 |
| KM 1.9.0 (Protégé plugin, OWL API) | 479 | 1 | 0 | 0 | 2.51 | 2,173 | 165 | 4,905 |
| KM head (CLI) | 479 | 1 | 0 | 0 | 0.07 | 340 | 20 | 3,679 |
| KM 1.7.0 (CLI) | 479 | 1 | 0 | 0 | 0.08 | 388 | 18 | 2,598 |
| KM head (Protégé plugin, OWL API) | 478 | 2 | 0 | 0 | 2.56 | 2,105 | 161 | 4,872 |
| KM 1.7.0 (Protégé plugin, OWL API) | 479 | 1 | 0 | 0 | 2.47 | 2,097 | 164 | 4,163 |
| Konclude 0.7.0-1138 | 480 | 0 | 0 | 0 | 0.03 | 47 | 24 | 1,370 |
| Konclude master (unreleased) | 480 | 0 | 0 | 0 | 0.04 | 47 | 59 | 964 |
| HermiT 1.4.5.519 | 480 | 0 | 0 | 0 | 1.71 | 1,008 | 101 | 235 |
| Openllet 2.6.5 | 468 | 7 | 0 | 5 | 1.69 | 950 | 105 | 247 |
| JFact 5.0.3 | 455 | 2 | 0 | 23 | 1.67 | 843 | 107 | 175 |
| FaCT++ 1.6.5 | 480 | 0 | 0 | 0 | 1.14 | 1,089 | 84 | 313 |
| Sequoia 0.6.1-alpha | 262 | 42 | 0 | 176 | 2.93 | 1,024 | 189 | 7,813 |
| OxidOWL 2.1.2 | 443 | 36 | 1 | 0 | 0.02 | 297 | 15 | 416 |
| RustDL 0.4.44 | 477 | 3 | 0 | 0 | 0.02 | 398 | 13 | 1,907 |
| ELK 0.6.0 | 480 | 0 | 0 | 0 | 1.68 | 959 | 117 | 216 |
| Whelk 2.0.0 | 480 | 0 | 0 | 0 | 1.87 | 1,470 | 124 | 2,857 |

### Classification, KM 1.9.1 (CLI) against each reasoner

Inputs solved by both KM 1.9.1 (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 349 | 1,923 | 479 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 349 | 381 | 320 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 349 | 2,270 | 479 |
| KM 1.9.0 (CLI) | 479 | 349 | 418 | 305 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 240 | 2,038 | 478 |
| KM head (CLI) | 479 | 349 | 340 | 316 |
| KM 1.7.0 (CLI) | 479 | 349 | 388 | 274 |
| KM head (Protégé plugin, OWL API) | 478 | 240 | 2,181 | 478 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 240 | 1,965 | 478 |
| Konclude 0.7.0-1138 | 471 | 349 | 198 | 213 |
| Konclude master (unreleased) | 479 | 349 | 191 | 246 |
| HermiT 1.4.5.519 | 470 | 217 | 1,310 | 469 |
| Openllet 2.6.5 | 356 | 47 | 762 | 356 |
| JFact 5.0.3 | 428 | 63 | 995 | 428 |
| FaCT++ 1.6.5 | 462 | 173 | 1,083 | 462 |
| Sequoia 0.6.1-alpha | 262 | 58 | 1,099 | 262 |
| OxidOWL 2.1.2 | 416 | 60 | 63 | 221 |
| RustDL 0.4.44 | 461 | 74 | 385 | 67 |
| ELK 0.6.0 | 479 | 349 | 1,239 | 474 |
| Whelk 2.0.0 | 478 | 345 | 1,831 | 475 |

### Classification, KM 1.9.1 (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM 1.9.1 (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 1,923 | 349 | 0 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 1,923 | 381 | 0 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 1,923 | 2,270 | 357 |
| KM 1.9.0 (CLI) | 479 | 1,923 | 418 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 1,747 | 2,038 | 327 |
| KM head (CLI) | 479 | 1,923 | 340 | 0 |
| KM 1.7.0 (CLI) | 479 | 1,923 | 388 | 0 |
| KM head (Protégé plugin, OWL API) | 478 | 1,747 | 2,181 | 329 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 1,747 | 1,965 | 292 |
| Konclude 0.7.0-1138 | 471 | 1,904 | 198 | 1 |
| Konclude master (unreleased) | 479 | 1,923 | 191 | 0 |
| HermiT 1.4.5.519 | 470 | 1,520 | 1,310 | 60 |
| Openllet 2.6.5 | 356 | 917 | 762 | 32 |
| JFact 5.0.3 | 428 | 1,087 | 995 | 22 |
| FaCT++ 1.6.5 | 462 | 1,498 | 1,083 | 12 |
| Sequoia 0.6.1-alpha | 262 | 732 | 1,099 | 225 |
| OxidOWL 2.1.2 | 416 | 1,034 | 63 | 1 |
| RustDL 0.4.44 | 461 | 1,213 | 385 | 8 |
| ELK 0.6.0 | 479 | 1,923 | 1,239 | 53 |
| Whelk 2.0.0 | 478 | 1,882 | 1,831 | 109 |

### Classification, KM 1.9.0 with the nominal fix (CLI) against each reasoner

Inputs solved by both KM 1.9.0 with the nominal fix (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 381 | 349 | 159 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 381 | 1,923 | 479 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 381 | 2,270 | 479 |
| KM 1.9.0 (CLI) | 479 | 381 | 418 | 237 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 289 | 2,038 | 477 |
| KM head (CLI) | 479 | 381 | 340 | 230 |
| KM 1.7.0 (CLI) | 479 | 381 | 388 | 203 |
| KM head (Protégé plugin, OWL API) | 478 | 289 | 2,181 | 477 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 289 | 1,965 | 477 |
| Konclude 0.7.0-1138 | 471 | 380 | 198 | 182 |
| Konclude master (unreleased) | 479 | 381 | 191 | 222 |
| HermiT 1.4.5.519 | 470 | 210 | 1,310 | 469 |
| Openllet 2.6.5 | 356 | 51 | 762 | 356 |
| JFact 5.0.3 | 428 | 68 | 995 | 428 |
| FaCT++ 1.6.5 | 462 | 207 | 1,083 | 462 |
| Sequoia 0.6.1-alpha | 262 | 60 | 1,099 | 262 |
| OxidOWL 2.1.2 | 416 | 63 | 63 | 192 |
| RustDL 0.4.44 | 461 | 80 | 385 | 50 |
| ELK 0.6.0 | 479 | 381 | 1,239 | 474 |
| Whelk 2.0.0 | 478 | 376 | 1,831 | 475 |

### Classification, KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 2,270 | 349 | 0 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 2,270 | 1,923 | 122 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 2,270 | 381 | 0 |
| KM 1.9.0 (CLI) | 479 | 2,270 | 418 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 2,100 | 2,038 | 123 |
| KM head (CLI) | 479 | 2,270 | 340 | 0 |
| KM 1.7.0 (CLI) | 479 | 2,270 | 388 | 0 |
| KM head (Protégé plugin, OWL API) | 478 | 2,100 | 2,181 | 164 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 2,100 | 1,965 | 148 |
| Konclude 0.7.0-1138 | 471 | 2,249 | 198 | 0 |
| Konclude master (unreleased) | 479 | 2,270 | 191 | 0 |
| HermiT 1.4.5.519 | 470 | 1,866 | 1,310 | 36 |
| Openllet 2.6.5 | 356 | 1,218 | 762 | 11 |
| JFact 5.0.3 | 428 | 1,271 | 995 | 11 |
| FaCT++ 1.6.5 | 462 | 1,817 | 1,083 | 8 |
| Sequoia 0.6.1-alpha | 262 | 869 | 1,099 | 235 |
| OxidOWL 2.1.2 | 416 | 1,169 | 63 | 1 |
| RustDL 0.4.44 | 461 | 1,522 | 385 | 7 |
| ELK 0.6.0 | 479 | 2,270 | 1,239 | 4 |
| Whelk 2.0.0 | 478 | 2,217 | 1,831 | 41 |

### Classification, KM 1.9.0 (CLI) against each reasoner

Inputs solved by both KM 1.9.0 (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 418 | 349 | 174 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 418 | 1,923 | 479 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 418 | 381 | 242 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 418 | 2,270 | 479 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 300 | 2,038 | 477 |
| KM head (CLI) | 479 | 418 | 340 | 223 |
| KM 1.7.0 (CLI) | 479 | 418 | 388 | 195 |
| KM head (Protégé plugin, OWL API) | 478 | 300 | 2,181 | 478 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 300 | 1,965 | 477 |
| Konclude 0.7.0-1138 | 471 | 418 | 198 | 191 |
| Konclude master (unreleased) | 479 | 418 | 191 | 214 |
| HermiT 1.4.5.519 | 470 | 242 | 1,310 | 469 |
| Openllet 2.6.5 | 356 | 51 | 762 | 356 |
| JFact 5.0.3 | 428 | 70 | 995 | 428 |
| FaCT++ 1.6.5 | 462 | 214 | 1,083 | 462 |
| Sequoia 0.6.1-alpha | 262 | 62 | 1,099 | 262 |
| OxidOWL 2.1.2 | 416 | 65 | 63 | 180 |
| RustDL 0.4.44 | 461 | 81 | 385 | 69 |
| ELK 0.6.0 | 479 | 418 | 1,239 | 474 |
| Whelk 2.0.0 | 478 | 413 | 1,831 | 474 |

### Classification, KM 1.9.0 (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM 1.9.0 (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 478 | 2,038 | 240 | 0 |
| KM 1.9.1 (Protégé plugin, OWL API) | 478 | 2,038 | 1,747 | 151 |
| KM 1.9.0 with the nominal fix (CLI) | 478 | 2,038 | 289 | 1 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 478 | 2,038 | 2,100 | 355 |
| KM 1.9.0 (CLI) | 478 | 2,038 | 300 | 1 |
| KM head (CLI) | 478 | 2,038 | 253 | 0 |
| KM 1.7.0 (CLI) | 478 | 2,038 | 270 | 0 |
| KM head (Protégé plugin, OWL API) | 478 | 2,038 | 2,181 | 221 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 2,038 | 1,965 | 219 |
| Konclude 0.7.0-1138 | 470 | 2,012 | 176 | 0 |
| Konclude master (unreleased) | 478 | 2,038 | 171 | 0 |
| HermiT 1.4.5.519 | 469 | 1,665 | 1,251 | 42 |
| Openllet 2.6.5 | 356 | 1,205 | 762 | 14 |
| JFact 5.0.3 | 428 | 1,236 | 995 | 12 |
| FaCT++ 1.6.5 | 462 | 1,775 | 1,083 | 10 |
| Sequoia 0.6.1-alpha | 262 | 812 | 1,099 | 240 |
| OxidOWL 2.1.2 | 416 | 1,152 | 63 | 1 |
| RustDL 0.4.44 | 461 | 1,488 | 385 | 8 |
| ELK 0.6.0 | 478 | 2,038 | 1,226 | 17 |
| Whelk 2.0.0 | 477 | 1,993 | 1,798 | 62 |

### Classification, KM head (CLI) against each reasoner

Inputs solved by both KM head (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 340 | 349 | 163 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 340 | 1,923 | 479 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 340 | 381 | 249 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 340 | 2,270 | 479 |
| KM 1.9.0 (CLI) | 479 | 340 | 418 | 256 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 253 | 2,038 | 478 |
| KM 1.7.0 (CLI) | 479 | 340 | 388 | 224 |
| KM head (Protégé plugin, OWL API) | 478 | 253 | 2,181 | 478 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 253 | 1,965 | 478 |
| Konclude 0.7.0-1138 | 471 | 339 | 198 | 194 |
| Konclude master (unreleased) | 479 | 340 | 191 | 226 |
| HermiT 1.4.5.519 | 470 | 198 | 1,310 | 469 |
| Openllet 2.6.5 | 356 | 49 | 762 | 356 |
| JFact 5.0.3 | 428 | 66 | 995 | 428 |
| FaCT++ 1.6.5 | 462 | 183 | 1,083 | 462 |
| Sequoia 0.6.1-alpha | 262 | 60 | 1,099 | 262 |
| OxidOWL 2.1.2 | 416 | 63 | 63 | 202 |
| RustDL 0.4.44 | 461 | 78 | 385 | 59 |
| ELK 0.6.0 | 479 | 340 | 1,239 | 474 |
| Whelk 2.0.0 | 478 | 335 | 1,831 | 475 |

### Classification, KM head (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM head (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 478 | 2,181 | 240 | 0 |
| KM 1.9.1 (Protégé plugin, OWL API) | 478 | 2,181 | 1,747 | 149 |
| KM 1.9.0 with the nominal fix (CLI) | 478 | 2,181 | 289 | 1 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 478 | 2,181 | 2,100 | 314 |
| KM 1.9.0 (CLI) | 478 | 2,181 | 300 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 2,181 | 2,038 | 257 |
| KM head (CLI) | 478 | 2,181 | 253 | 0 |
| KM 1.7.0 (CLI) | 478 | 2,181 | 270 | 0 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 2,181 | 1,965 | 230 |
| Konclude 0.7.0-1138 | 470 | 2,163 | 176 | 0 |
| Konclude master (unreleased) | 478 | 2,181 | 171 | 0 |
| HermiT 1.4.5.519 | 469 | 1,737 | 1,251 | 62 |
| Openllet 2.6.5 | 356 | 1,228 | 762 | 11 |
| JFact 5.0.3 | 428 | 1,306 | 995 | 11 |
| FaCT++ 1.6.5 | 462 | 1,888 | 1,083 | 9 |
| Sequoia 0.6.1-alpha | 262 | 845 | 1,099 | 219 |
| OxidOWL 2.1.2 | 416 | 1,206 | 63 | 1 |
| RustDL 0.4.44 | 461 | 1,544 | 385 | 8 |
| ELK 0.6.0 | 478 | 2,181 | 1,226 | 12 |
| Whelk 2.0.0 | 477 | 2,133 | 1,798 | 83 |

### Classification answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority |
|---|---:|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 38 | 435 | 0 | 6 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 38 | 435 | 0 | 6 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 38 | 435 | 0 | 6 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 38 | 435 | 0 | 6 |
| KM 1.9.0 (CLI) | 479 | 38 | 435 | 0 | 6 |
| KM 1.9.0 (Protégé plugin, OWL API) | 478 | 38 | 434 | 0 | 6 |
| KM head (CLI) | 479 | 38 | 434 | 1 | 6 |
| KM 1.7.0 (CLI) | 479 | 38 | 434 | 1 | 6 |
| KM head (Protégé plugin, OWL API) | 478 | 38 | 433 | 1 | 6 |
| KM 1.7.0 (Protégé plugin, OWL API) | 478 | 38 | 433 | 1 | 6 |
| Konclude 0.7.0-1138 | 472 | 38 | 413 | 13 | 8 |
| Konclude master (unreleased) | 480 | 38 | 431 | 5 | 6 |
| HermiT 1.4.5.519 | 471 | 36 | 430 | 2 | 3 |
| Openllet 2.6.5 | 356 | 33 | 318 | 5 | 0 |
| JFact 5.0.3 | 428 | 28 | 354 | 46 | 0 |
| FaCT++ 1.6.5 | 463 | 33 | 422 | 4 | 4 |
| Sequoia 0.6.1-alpha | 262 | 14 | 201 | 47 | 0 |
| OxidOWL 2.1.2 | 416 | 25 | 47 | 342 | 2 |
| RustDL 0.4.44 | 462 | 36 | 391 | 34 | 1 |
| ELK 0.6.0 | 480 | 38 | 27 | 409 | 6 |
| Whelk 2.0.0 | 479 | 37 | 51 | 385 | 6 |

### Consistency answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority |
|---|---:|---:|---:|---:|---:|
| KM 1.9.1 (CLI) | 479 | 383 | 96 | 0 | 0 |
| KM 1.9.1 (Protégé plugin, OWL API) | 479 | 383 | 96 | 0 | 0 |
| KM 1.9.0 with the nominal fix (CLI) | 479 | 383 | 96 | 0 | 0 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 479 | 383 | 96 | 0 | 0 |
| KM 1.9.0 (CLI) | 479 | 383 | 96 | 0 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 479 | 383 | 96 | 0 | 0 |
| KM head (CLI) | 479 | 383 | 96 | 0 | 0 |
| KM 1.7.0 (CLI) | 479 | 383 | 96 | 0 | 0 |
| KM head (Protégé plugin, OWL API) | 478 | 382 | 96 | 0 | 0 |
| KM 1.7.0 (Protégé plugin, OWL API) | 479 | 383 | 96 | 0 | 0 |
| Konclude 0.7.0-1138 | 480 | 384 | 96 | 0 | 0 |
| Konclude master (unreleased) | 480 | 384 | 96 | 0 | 0 |
| HermiT 1.4.5.519 | 480 | 384 | 96 | 0 | 0 |
| Openllet 2.6.5 | 468 | 377 | 91 | 0 | 0 |
| JFact 5.0.3 | 455 | 363 | 91 | 1 | 0 |
| FaCT++ 1.6.5 | 480 | 384 | 95 | 1 | 0 |
| Sequoia 0.6.1-alpha | 262 | 258 | 4 | 0 | 0 |
| OxidOWL 2.1.2 | 443 | 349 | 47 | 47 | 0 |
| RustDL 0.4.44 | 477 | 381 | 95 | 1 | 0 |
| ELK 0.6.0 | 480 | 384 | 7 | 89 | 0 |
| Whelk 2.0.0 | 480 | 384 | 30 | 66 | 0 |

### ELK and Whelk inside and outside OWL 2 EL

| reasoner | inputs | solved | differs from majority |
|---|---|---:|---:|
| ELK 0.6.0 | in OWL 2 EL (16) | 16 | 0 |
| ELK 0.6.0 | outside OWL 2 EL (464) | 464 | 409 |
| Whelk 2.0.0 | in OWL 2 EL (16) | 15 | 0 |
| Whelk 2.0.0 | outside OWL 2 EL (464) | 464 | 385 |
### Classification by family, expressivity and size

Each cell: inputs solved / inputs, median time of the solved ones in seconds, and (in brackets) solved answers that differ from the majority. ELK and Whelk are complete only for the el level.

| family | level | classes | inputs | KM 1.9.1 (CLI) | KM 1.9.1 (Protégé plugin, OWL API) | KM 1.9.0 with the nominal fix (CLI) | KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | KM 1.9.0 (CLI) | KM 1.9.0 (Protégé plugin, OWL API) | KM head (CLI) | KM 1.7.0 (CLI) | KM head (Protégé plugin, OWL API) | KM 1.7.0 (Protégé plugin, OWL API) | Konclude 0.7.0-1138 | Konclude master (unreleased) | HermiT 1.4.5.519 | Openllet 2.6.5 | JFact 5.0.3 | FaCT++ 1.6.5 | Sequoia 0.6.1-alpha | OxidOWL 2.1.2 | RustDL 0.4.44 | ELK 0.6.0 | Whelk 2.0.0 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| scaled | el | 25 | 4 | 4, 0.02 | 4, 2.12 | 4, 0.02 | 4, 4.08 | 4, 0.02 | 4, 2.30 | 4, 0.02 | 4, 0.02 | 4, 2.08 | 4, 2.42 | 4, 0.04 | 4, 0.05 | 4, 1.72 | 4, 1.64 | 4, 1.58 (1) | 4, 1.12 | 4, 3.01 | 2, 0.17 (2) | 4, 0.01 | 4, 1.69 | 4, 2.19 |
| scaled | el | 250 | 4 | 4, 0.02 | 4, 2.43 | 4, 0.03 | 4, 4.24 | 4, 0.02 | 4, 2.49 | 4, 0.03 | 4, 0.02 | 4, 2.45 | 4, 2.72 | 4, 0.04 | 4, 0.05 | 4, 2.36 | 4, 2.22 | 4, 2.23 | 4, 1.32 | 4, 3.37 | 4, 0.17 (4) | 4, 0.02 | 4, 2.13 | 4, 2.94 |
| scaled | el | 2500 | 4 | 4, 0.07 | 4, 3.88 | 4, 0.08 | 4, 5.40 | 4, 0.08 | 4, 4.21 | 4, 0.08 | 4, 0.07 | 4, 4.13 | 4, 4.54 | 4, 0.14 | 4, 0.15 | 4, 7.91 | 3, 12.89 | 3, 20.55 (2) | 3, 2.95 | 4, 6.21 | 1, 26.37 (1) | 4, 0.25 | 4, 4.32 | 4, 9.64 |
| scaled | el | 25000 | 4 | 4, 1.34 | 4, 17.79 | 4, 1.39 | 4, 22.62 | 4, 1.58 | 4, 19.91 | 4, 1.50 | 4, 1.52 | 4, 19.72 | 4, 21.79 | 4, 1.92 | 4, 1.91 | 2, 49.39 | 0, - | 0, - | 2, 55.01 | 3, 24.05 | 0, - | 2, 8.38 | 4, 28.36 | 3, 51.98 |
| scaled | horn | 25 | 4 | 4, 0.04 | 4, 2.19 | 4, 0.07 | 4, 14.13 | 4, 0.04 | 4, 2.30 | 4, 0.03 | 4, 0.03 | 4, 2.20 | 4, 2.14 | 4, 0.03 | 4, 0.05 | 4, 1.48 | 4, 2.08 | 4, 1.61 (1) | 4, 1.09 | 4, 3.21 (2) | 3, 0.05 (3) | 4, 0.02 | 4, 1.74 (4) | 4, 1.91 (4) |
| scaled | horn | 250 | 4 | 4, 0.29 | 4, 2.76 | 4, 0.39 | 4, 4.79 | 4, 0.33 | 4, 2.78 | 4, 0.30 | 4, 0.16 | 4, 2.76 | 4, 2.68 | 4, 0.04 | 4, 0.06 | 4, 2.12 | 1, 4.80 | 4, 2.34 | 4, 1.29 | 4, 3.71 | 2, 0.56 (2) | 4, 0.08 | 4, 2.26 (4) | 4, 2.88 (3) |
| scaled | horn | 2500 | 4 | 4, 0.53 | 4, 4.43 | 4, 0.63 | 4, 6.64 | 4, 0.58 | 4, 4.50 | 4, 0.56 | 4, 0.55 | 4, 4.52 | 4, 4.63 | 4, 0.18 | 4, 0.21 | 4, 9.18 | 0, - | 1, 101.65 | 3, 6.17 | 4, 10.81 | 0, - | 4, 12.93 (1) | 4, 4.38 (4) | 4, 7.67 (4) |
| scaled | horn | 25000 | 4 | 4, 9.81 | 4, 21.60 | 4, 11.24 | 4, 27.09 | 4, 11.13 | 4, 20.46 | 4, 9.95 | 4, 9.83 | 4, 21.23 | 4, 21.36 | 4, 3.73 | 4, 4.08 | 1, 53.42 | 0, - | 0, - | 2, 41.88 | 0, - | 0, - | 0, - | 4, 15.47 (2) | 4, 30.52 (2) |
| scaled | alchi | 25 | 4 | 4, 0.03 | 4, 2.19 | 4, 0.09 | 4, 2.51 | 4, 0.02 | 4, 2.31 | 4, 0.02 | 4, 0.03 | 4, 2.57 | 4, 2.12 | 4, 0.04 | 4, 0.04 | 4, 1.85 | 4, 2.31 (1) | 4, 1.62 | 4, 1.17 | 4, 2.98 | 2, 0.04 (2) | 4, 0.02 | 4, 1.63 (3) | 4, 1.92 (3) |
| scaled | alchi | 250 | 4 | 4, 0.28 | 4, 2.84 | 4, 0.40 | 4, 3.25 | 4, 0.29 | 4, 2.85 | 4, 0.26 (1) | 4, 0.27 (1) | 4, 3.35 (1) | 4, 3.08 (1) | 4, 0.06 | 4, 0.06 | 4, 2.72 | 1, 3.00 | 4, 2.66 (1) | 4, 1.39 | 4, 3.48 (1) | 3, 0.72 (3) | 4, 0.10 | 4, 2.12 (4) | 4, 2.64 (4) |
| scaled | alchi | 2500 | 4 | 4, 0.57 | 4, 5.31 | 4, 0.70 | 4, 5.29 | 4, 0.70 | 4, 5.17 | 4, 0.60 | 4, 0.69 | 4, 6.07 | 4, 5.34 | 4, 0.64 | 4, 0.51 | 3, 8.29 | 1, 8.17 | 3, 9.59 | 4, 2.80 | 3, 8.21 | 0, - | 3, 8.32 | 4, 3.72 (4) | 4, 6.34 (4) |
| scaled | alchi | 25000 | 4 | 4, 26.79 | 4, 74.37 | 4, 33.65 | 4, 66.90 | 4, 36.92 | 4, 64.36 | 4, 28.35 | 4, 34.23 | 4, 85.23 | 4, 63.77 | 4, 16.00 | 4, 12.01 | 1, 72.20 | 0, - | 0, - | 2, 59.13 | 0, - | 0, - | 0, - | 4, 12.76 (2) | 4, 32.59 (2) |
| scaled | shiq | 25 | 4 | 4, 0.03 | 4, 2.15 | 4, 0.03 | 4, 2.51 | 4, 0.03 | 4, 2.64 | 4, 0.03 | 4, 0.03 | 4, 2.62 | 4, 2.53 | 4, 0.11 | 4, 0.04 | 4, 1.55 | 4, 2.17 | 4, 1.76 (1) | 4, 1.10 | 4, 2.82 | 4, 0.05 (4) | 4, 0.02 | 4, 1.65 (3) | 4, 1.83 (3) |
| scaled | shiq | 250 | 4 | 4, 0.04 | 4, 2.54 | 4, 0.05 | 4, 2.97 | 4, 0.05 | 4, 3.12 | 4, 0.04 | 4, 0.05 | 4, 3.09 | 4, 3.06 | 4, 0.12 | 4, 0.04 | 4, 2.17 | 3, 3.04 | 4, 2.49 (1) | 4, 1.29 | 4, 3.36 | 3, 0.63 (3) | 4, 0.04 | 4, 2.08 (4) | 4, 2.54 (4) |
| scaled | shiq | 2500 | 4 | 4, 0.23 | 4, 4.41 | 4, 0.21 | 4, 4.91 | 4, 0.25 | 4, 5.59 | 4, 0.23 | 4, 0.24 | 4, 5.26 | 4, 5.12 | 4, 0.32 | 4, 0.20 | 4, 5.89 | 1, 5.42 | 3, 9.46 (1) | 3, 2.36 | 4, 8.58 | 0, - | 1, 0.56 | 4, 3.84 (4) | 4, 6.70 (4) |
| scaled | shiq | 25000 | 4 | 3, 3.92 | 3, 17.74 | 3, 3.41 | 3, 18.46 | 3, 4.46 | 2, 19.33 | 3, 3.73 | 3, 4.27 | 2, 19.50 | 2, 19.47 | 4, 2.40 (1) | 4, 1.62 | 4, 41.54 | 0, - | 0, - | 3, 31.82 | 0, - | 0, - | 1, 205.89 | 4, 13.21 (4) | 4, 31.91 (4) |
| scaled | sroiq | 25 | 4 | 4, 0.03 | 4, 2.17 | 4, 0.14 | 4, 2.88 | 4, 0.03 | 4, 2.96 | 4, 0.03 | 4, 0.04 | 4, 2.54 | 4, 2.50 | 4, 0.05 (1) | 4, 0.04 | 4, 1.53 (1) | 4, 2.15 (1) | 4, 1.68 (2) | 4, 1.07 (2) | 0, - | 4, 0.05 (1) | 4, 0.02 (1) | 4, 2.22 (3) | 4, 1.86 (3) |
| scaled | sroiq | 250 | 4 | 4, 0.06 | 4, 2.63 | 4, 0.18 | 4, 3.12 | 4, 0.06 | 4, 3.26 | 4, 0.06 | 4, 0.06 | 4, 2.86 | 4, 2.83 | 4, 0.05 (1) | 4, 0.05 | 4, 2.66 (1) | 3, 3.43 (1) | 3, 2.47 (1) | 4, 1.28 (1) | 0, - | 3, 1.17 (2) | 4, 0.22 (1) | 4, 2.89 (3) | 4, 2.53 (3) |
| scaled | sroiq | 2500 | 4 | 4, 0.15 | 4, 3.57 | 4, 0.41 | 4, 9.66 | 4, 0.14 | 4, 10.72 | 4, 0.14 | 4, 0.17 | 4, 10.02 | 4, 9.81 | 4, 0.22 | 4, 0.19 | 4, 2.88 | 4, 3.29 | 2, 5.62 | 4, 1.91 | 0, - | 0, - | 4, 0.21 | 4, 4.87 (3) | 4, 5.51 (2) |
| scaled | sroiq | 25000 | 4 | 4, 1.27 | 4, 9.58 | 4, 1.48 | 4, 41.56 | 4, 1.22 | 4, 44.99 | 4, 1.20 | 4, 1.46 | 4, 42.23 | 4, 41.12 | 4, 2.45 | 4, 1.98 | 4, 8.83 | 4, 10.53 | 0, - | 4, 28.29 | 0, - | 0, - | 3, 7.00 | 4, 10.08 (1) | 4, 27.51 (1) |
| fuzz-standard | template |  | 200 | 200, 0.03 | 200, 2.53 | 200, 0.04 | 200, 2.61 | 200, 0.04 | 200, 2.43 | 200, 0.04 | 200, 0.04 | 200, 2.52 | 200, 2.43 | 199, 0.05 | 200, 0.05 (1) | 200, 1.83 | 186, 1.64 | 191, 1.63 (12) | 196, 1.19 (1) | 67, 3.02 (8) | 198, 0.04 (132) | 200, 0.02 (12) | 200, 1.67 (170) | 200, 1.88 (148) |
| fuzz-blocking | template |  | 200 | 200, 0.30 | 200, 2.34 | 200, 0.31 | 200, 2.74 | 200, 0.31 | 200, 2.58 | 200, 0.31 | 200, 0.19 | 200, 2.55 | 200, 2.58 | 193, 0.03 (10) | 200, 0.05 (4) | 200, 1.62 | 125, 1.77 (2) | 186, 1.75 (23) | 197, 1.12 | 145, 3.06 (36) | 187, 0.06 (183) | 200, 0.02 (19) | 200, 1.68 (187) | 200, 1.78 (187) |
