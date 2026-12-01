# Classification by input subset (reference: km-head)

Per subset: how many inputs each reasoner solved (answers in the minority not counted) against how many KM solved, and on the inputs both solved the median per-input time ratio (reasoner time / KM time; above 1 means KM is faster) and the number of inputs where the reasoner was faster. Subsets from the OWL API profile check and from `km features`; 1707 of 1708 inputs have features.

## OWL 2 profile

### in OWL 2 EL (761 inputs; KM solved 760)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 760 | 0 | 0 | 0.95 | 425 of 760 |
| KM 1.7.0 | 760 | 0 | 0 | 0.94 | 467 of 760 |
| Konclude 0.7.0-1138 | 760 | 0 | 0 | 2.07 | 132 of 760 |
| Konclude master | 760 | 0 | 0 | 2.21 | 91 of 760 |
| HermiT | 732 | 0 | 28 | 65.46 | 0 of 732 |
| Openllet | 688 | 0 | 72 | 72.90 | 0 of 688 |
| JFact | 548 | 0 | 212 | 91.43 | 0 of 548 |
| FaCT++ | 656 | 0 | 104 | 50.27 | 1 of 656 |
| Sequoia | 489 | 0 | 271 | 87.69 | 0 of 489 |
| OxidOWL | 325 | 0 | 435 | 3.20 | 44 of 325 |
| RustDL | 758 | 0 | 2 | 2.07 | 196 of 758 |
| ELK | 761 | 1 | 0 | 52.25 | 0 of 760 |
| Whelk | 703 | 0 | 57 | 71.10 | 0 of 703 |

### outside OWL 2 EL (947 inputs; KM solved 935)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 936 | 1 | 0 | 0.99 | 494 of 935 |
| KM 1.7.0 | 936 | 1 | 0 | 0.97 | 535 of 935 |
| Konclude 0.7.0-1138 | 932 | 4 | 7 | 0.91 | 522 of 928 |
| Konclude master | 936 | 5 | 4 | 1.01 | 458 of 931 |
| HermiT | 825 | 1 | 111 | 31.23 | 3 of 824 |
| Openllet | 732 | 2 | 205 | 33.40 | 1 of 730 |
| JFact | 573 | 1 | 363 | 44.16 | 1 of 572 |
| FaCT++ | 697 | 2 | 240 | 23.18 | 4 of 695 |
| Sequoia | 142 | 0 | 793 | 25.81 | 0 of 142 |
| OxidOWL | 266 | 1 | 670 | 2.38 | 91 of 265 |
| RustDL | 775 | 2 | 162 | 1.84 | 276 of 773 |
| ELK | 687 | 10 | 258 | 20.41 | 12 of 677 |
| Whelk | 717 | 9 | 227 | 30.82 | 6 of 708 |

## size (logical axioms)

### 1,000 - 9,999 (417 inputs; KM solved 416)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 416 | 0 | 0 | 0.98 | 226 of 416 |
| KM 1.7.0 | 416 | 0 | 0 | 0.95 | 249 of 416 |
| Konclude 0.7.0-1138 | 416 | 1 | 1 | 1.28 | 181 of 415 |
| Konclude master | 417 | 1 | 0 | 1.39 | 169 of 416 |
| HermiT | 405 | 0 | 11 | 62.69 | 0 of 405 |
| Openllet | 387 | 0 | 29 | 62.47 | 0 of 387 |
| JFact | 319 | 0 | 97 | 89.93 | 0 of 319 |
| FaCT++ | 386 | 0 | 30 | 32.93 | 1 of 386 |
| Sequoia | 163 | 0 | 253 | 107.00 | 0 of 163 |
| OxidOWL | 194 | 0 | 222 | 7.97 | 12 of 194 |
| RustDL | 390 | 0 | 26 | 1.93 | 57 of 390 |
| ELK | 322 | 1 | 95 | 51.56 | 1 of 321 |
| Whelk | 329 | 1 | 88 | 63.88 | 1 of 328 |

### 10,000 - 99,999 (441 inputs; KM solved 435)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 435 | 0 | 0 | 0.99 | 231 of 435 |
| KM 1.7.0 | 435 | 0 | 0 | 0.98 | 242 of 435 |
| Konclude 0.7.0-1138 | 434 | 2 | 3 | 2.34 | 102 of 432 |
| Konclude master | 435 | 2 | 2 | 2.18 | 101 of 433 |
| HermiT | 393 | 1 | 43 | 39.69 | 3 of 392 |
| Openllet | 351 | 1 | 85 | 49.41 | 0 of 350 |
| JFact | 254 | 0 | 181 | 116.52 | 0 of 254 |
| FaCT++ | 334 | 1 | 102 | 39.44 | 1 of 333 |
| Sequoia | 204 | 0 | 231 | 52.01 | 0 of 204 |
| OxidOWL | 69 | 0 | 366 | 47.07 | 5 of 69 |
| RustDL | 382 | 0 | 53 | 4.07 | 10 of 382 |
| ELK | 392 | 5 | 48 | 29.75 | 4 of 387 |
| Whelk | 392 | 6 | 49 | 41.21 | 4 of 386 |

### < 1,000 axioms (581 inputs; KM solved 580)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 581 | 1 | 0 | 0.93 | 331 of 580 |
| KM 1.7.0 | 581 | 1 | 0 | 0.85 | 392 of 580 |
| Konclude 0.7.0-1138 | 579 | 1 | 2 | 0.89 | 339 of 578 |
| Konclude master | 580 | 1 | 1 | 1.10 | 244 of 579 |
| HermiT | 572 | 0 | 8 | 47.95 | 0 of 572 |
| Openllet | 573 | 1 | 8 | 50.15 | 1 of 572 |
| JFact | 535 | 1 | 46 | 50.74 | 1 of 534 |
| FaCT++ | 559 | 1 | 22 | 31.55 | 3 of 558 |
| Sequoia | 184 | 0 | 396 | 122.13 | 0 of 184 |
| OxidOWL | 325 | 1 | 256 | 1.51 | 118 of 324 |
| RustDL | 545 | 1 | 36 | 0.63 | 402 of 544 |
| ELK | 476 | 1 | 105 | 50.72 | 1 of 475 |
| Whelk | 472 | 1 | 109 | 61.48 | 1 of 471 |

### >= 100,000 (269 inputs; KM solved 264)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 264 | 0 | 0 | 1.00 | 131 of 264 |
| KM 1.7.0 | 264 | 0 | 0 | 1.01 | 119 of 264 |
| Konclude 0.7.0-1138 | 263 | 0 | 1 | 3.07 | 32 of 263 |
| Konclude master | 264 | 1 | 1 | 2.97 | 35 of 263 |
| HermiT | 187 | 0 | 77 | 17.80 | 0 of 187 |
| Openllet | 109 | 0 | 155 | 19.52 | 0 of 109 |
| JFact | 13 | 0 | 251 | 48.43 | 0 of 13 |
| FaCT++ | 74 | 0 | 190 | 30.80 | 0 of 74 |
| Sequoia | 80 | 0 | 184 | 15.50 | 0 of 80 |
| OxidOWL | 3 | 0 | 261 | 1.52 | 0 of 3 |
| RustDL | 216 | 1 | 49 | 5.35 | 3 of 215 |
| ELK | 258 | 4 | 10 | 10.63 | 6 of 254 |
| Whelk | 227 | 1 | 38 | 16.46 | 0 of 226 |

## nominals

### no nominals (1384 inputs; KM solved 1376)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 1377 | 1 | 0 | 0.97 | 754 of 1376 |
| KM 1.7.0 | 1377 | 1 | 0 | 0.96 | 824 of 1376 |
| Konclude 0.7.0-1138 | 1375 | 3 | 4 | 1.76 | 405 of 1372 |
| Konclude master | 1377 | 4 | 3 | 1.84 | 329 of 1373 |
| HermiT | 1290 | 1 | 87 | 45.47 | 3 of 1289 |
| Openllet | 1158 | 2 | 220 | 53.21 | 0 of 1156 |
| JFact | 926 | 1 | 451 | 78.95 | 0 of 925 |
| FaCT++ | 1098 | 2 | 280 | 38.62 | 3 of 1096 |
| Sequoia | 631 | 0 | 745 | 74.30 | 0 of 631 |
| OxidOWL | 540 | 1 | 837 | 2.52 | 127 of 539 |
| RustDL | 1263 | 1 | 114 | 2.11 | 372 of 1262 |
| ELK | 1280 | 6 | 102 | 41.13 | 8 of 1274 |
| Whelk | 1245 | 7 | 138 | 54.06 | 4 of 1238 |

### with nominals (323 inputs; KM solved 318)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 318 | 0 | 0 | 0.99 | 165 of 318 |
| KM 1.7.0 | 318 | 0 | 0 | 0.98 | 178 of 318 |
| Konclude 0.7.0-1138 | 316 | 1 | 3 | 0.75 | 249 of 315 |
| Konclude master | 318 | 1 | 1 | 0.80 | 219 of 317 |
| HermiT | 267 | 0 | 51 | 41.11 | 0 of 267 |
| Openllet | 262 | 0 | 56 | 33.14 | 1 of 262 |
| JFact | 195 | 0 | 123 | 31.94 | 1 of 195 |
| FaCT++ | 255 | 0 | 63 | 12.87 | 2 of 255 |
| Sequoia | 0 | 0 | 318 |  | 0 of 0 |
| OxidOWL | 51 | 0 | 267 | 5.98 | 8 of 51 |
| RustDL | 270 | 1 | 49 | 1.40 | 100 of 269 |
| ELK | 167 | 5 | 156 | 12.91 | 3 of 162 |
| Whelk | 174 | 2 | 146 | 22.99 | 2 of 172 |

## number restrictions

### none (1201 inputs; KM solved 1199)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 1199 | 0 | 0 | 0.97 | 657 of 1199 |
| KM 1.7.0 | 1199 | 0 | 0 | 0.95 | 717 of 1199 |
| Konclude 0.7.0-1138 | 1200 | 1 | 0 | 1.94 | 279 of 1199 |
| Konclude master | 1200 | 1 | 0 | 2.04 | 219 of 1199 |
| HermiT | 1138 | 1 | 62 | 51.52 | 0 of 1137 |
| Openllet | 1025 | 1 | 175 | 60.30 | 0 of 1024 |
| JFact | 794 | 0 | 405 | 90.42 | 0 of 794 |
| FaCT++ | 981 | 1 | 219 | 40.76 | 1 of 980 |
| Sequoia | 604 | 0 | 595 | 76.77 | 0 of 604 |
| OxidOWL | 464 | 0 | 735 | 3.18 | 93 of 464 |
| RustDL | 1140 | 0 | 59 | 2.16 | 283 of 1140 |
| ELK | 1164 | 1 | 36 | 42.60 | 5 of 1163 |
| Whelk | 1109 | 1 | 91 | 56.30 | 0 of 1108 |

### with number restrictions or functional roles (506 inputs; KM solved 495)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 496 | 1 | 0 | 0.99 | 262 of 495 |
| KM 1.7.0 | 496 | 1 | 0 | 0.97 | 285 of 495 |
| Konclude 0.7.0-1138 | 491 | 3 | 7 | 0.74 | 375 of 488 |
| Konclude master | 495 | 4 | 4 | 0.79 | 329 of 491 |
| HermiT | 419 | 0 | 76 | 32.49 | 3 of 419 |
| Openllet | 395 | 1 | 101 | 29.01 | 1 of 394 |
| JFact | 327 | 1 | 169 | 31.90 | 1 of 326 |
| FaCT++ | 372 | 1 | 124 | 15.07 | 4 of 371 |
| Sequoia | 27 | 0 | 468 | 28.55 | 0 of 27 |
| OxidOWL | 127 | 1 | 369 | 2.24 | 42 of 126 |
| RustDL | 393 | 2 | 104 | 1.05 | 189 of 391 |
| ELK | 283 | 10 | 222 | 14.06 | 6 of 273 |
| Whelk | 310 | 8 | 193 | 25.75 | 6 of 302 |

## datatypes

### no datatypes (1473 inputs; KM solved 1460)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 1461 | 1 | 0 | 0.97 | 800 of 1460 |
| KM 1.7.0 | 1461 | 1 | 0 | 0.96 | 854 of 1460 |
| Konclude 0.7.0-1138 | 1461 | 4 | 3 | 1.65 | 465 of 1457 |
| Konclude master | 1463 | 5 | 2 | 1.78 | 369 of 1458 |
| HermiT | 1348 | 1 | 113 | 47.28 | 2 of 1347 |
| Openllet | 1207 | 2 | 255 | 53.57 | 0 of 1205 |
| JFact | 953 | 1 | 508 | 78.78 | 0 of 952 |
| FaCT++ | 1166 | 2 | 296 | 36.71 | 1 of 1164 |
| Sequoia | 631 | 0 | 829 | 74.30 | 0 of 631 |
| OxidOWL | 521 | 1 | 940 | 2.86 | 120 of 520 |
| RustDL | 1349 | 2 | 113 | 2.09 | 377 of 1347 |
| ELK | 1340 | 11 | 131 | 39.02 | 9 of 1329 |
| Whelk | 1288 | 9 | 181 | 51.82 | 4 of 1279 |

### with datatypes (234 inputs; KM solved 234)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 234 | 0 | 0 | 1.00 | 119 of 234 |
| KM 1.7.0 | 234 | 0 | 0 | 0.95 | 148 of 234 |
| Konclude 0.7.0-1138 | 230 | 0 | 4 | 0.65 | 189 of 230 |
| Konclude master | 232 | 0 | 2 | 0.72 | 179 of 232 |
| HermiT | 209 | 0 | 25 | 31.94 | 1 of 209 |
| Openllet | 213 | 0 | 21 | 27.38 | 1 of 213 |
| JFact | 168 | 0 | 66 | 30.16 | 1 of 168 |
| FaCT++ | 187 | 0 | 47 | 14.11 | 4 of 187 |
| Sequoia | 0 | 0 | 234 |  | 0 of 0 |
| OxidOWL | 70 | 0 | 164 | 2.53 | 15 of 70 |
| RustDL | 184 | 0 | 50 | 0.95 | 95 of 184 |
| ELK | 107 | 0 | 127 | 22.34 | 2 of 107 |
| Whelk | 131 | 0 | 103 | 35.75 | 2 of 131 |

## inverse roles

### no inverse roles (1157 inputs; KM solved 1154)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 1155 | 1 | 0 | 0.97 | 630 of 1154 |
| KM 1.7.0 | 1155 | 1 | 0 | 0.95 | 694 of 1154 |
| Konclude 0.7.0-1138 | 1156 | 2 | 0 | 1.93 | 279 of 1154 |
| Konclude master | 1155 | 2 | 1 | 2.03 | 219 of 1153 |
| HermiT | 1102 | 1 | 53 | 51.22 | 1 of 1101 |
| Openllet | 1012 | 2 | 144 | 59.59 | 0 of 1010 |
| JFact | 776 | 1 | 379 | 89.82 | 0 of 775 |
| FaCT++ | 936 | 2 | 220 | 41.66 | 4 of 934 |
| Sequoia | 577 | 0 | 577 | 77.16 | 0 of 577 |
| OxidOWL | 445 | 1 | 710 | 3.76 | 63 of 444 |
| RustDL | 1097 | 1 | 58 | 2.18 | 262 of 1096 |
| ELK | 1094 | 2 | 62 | 42.50 | 4 of 1092 |
| Whelk | 1044 | 2 | 112 | 56.51 | 0 of 1042 |

### with inverse roles (550 inputs; KM solved 540)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 540 | 0 | 0 | 0.99 | 289 of 540 |
| KM 1.7.0 | 540 | 0 | 0 | 0.97 | 308 of 540 |
| Konclude 0.7.0-1138 | 535 | 2 | 7 | 0.77 | 375 of 533 |
| Konclude master | 540 | 3 | 3 | 0.87 | 329 of 537 |
| HermiT | 455 | 0 | 85 | 35.55 | 2 of 455 |
| Openllet | 408 | 0 | 132 | 32.94 | 1 of 408 |
| JFact | 345 | 0 | 195 | 37.94 | 1 of 345 |
| FaCT++ | 417 | 0 | 123 | 16.78 | 1 of 417 |
| Sequoia | 54 | 0 | 486 | 38.66 | 0 of 54 |
| OxidOWL | 146 | 0 | 394 | 1.08 | 72 of 146 |
| RustDL | 436 | 1 | 105 | 1.05 | 210 of 435 |
| ELK | 353 | 9 | 196 | 16.95 | 7 of 344 |
| Whelk | 375 | 7 | 172 | 30.50 | 6 of 368 |

## disjunction

### Horn (no disjunction) (1170 inputs; KM solved 1169)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 1169 | 0 | 0 | 0.97 | 640 of 1169 |
| KM 1.7.0 | 1169 | 0 | 0 | 0.96 | 685 of 1169 |
| Konclude 0.7.0-1138 | 1169 | 0 | 0 | 2.00 | 242 of 1169 |
| Konclude master | 1169 | 0 | 0 | 2.08 | 189 of 1169 |
| HermiT | 1112 | 0 | 57 | 52.45 | 0 of 1112 |
| Openllet | 1005 | 0 | 164 | 61.47 | 0 of 1005 |
| JFact | 781 | 0 | 388 | 90.81 | 0 of 781 |
| FaCT++ | 957 | 0 | 212 | 42.69 | 1 of 957 |
| Sequoia | 594 | 0 | 575 | 77.65 | 0 of 594 |
| OxidOWL | 456 | 0 | 713 | 3.18 | 80 of 456 |
| RustDL | 1126 | 0 | 43 | 2.16 | 278 of 1126 |
| ELK | 1152 | 1 | 18 | 42.83 | 0 of 1151 |
| Whelk | 1083 | 0 | 86 | 56.69 | 0 of 1083 |

### with disjunctive clauses (537 inputs; KM solved 525)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 526 | 1 | 0 | 0.99 | 279 of 525 |
| KM 1.7.0 | 526 | 1 | 0 | 0.97 | 317 of 525 |
| Konclude 0.7.0-1138 | 522 | 4 | 7 | 0.73 | 412 of 518 |
| Konclude master | 526 | 5 | 4 | 0.80 | 359 of 521 |
| HermiT | 445 | 1 | 81 | 31.79 | 3 of 444 |
| Openllet | 415 | 2 | 112 | 29.60 | 1 of 413 |
| JFact | 340 | 1 | 186 | 32.07 | 1 of 339 |
| FaCT++ | 396 | 2 | 131 | 15.05 | 4 of 394 |
| Sequoia | 37 | 0 | 488 | 28.88 | 0 of 37 |
| OxidOWL | 135 | 1 | 391 | 1.58 | 55 of 134 |
| RustDL | 407 | 2 | 120 | 1.06 | 194 of 405 |
| ELK | 295 | 10 | 240 | 16.90 | 11 of 285 |
| Whelk | 336 | 9 | 198 | 26.10 | 6 of 327 |

## role chains / transitivity

### none (1377 inputs; KM solved 1372)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 1373 | 1 | 0 | 0.97 | 760 of 1372 |
| KM 1.7.0 | 1373 | 1 | 0 | 0.95 | 845 of 1372 |
| Konclude 0.7.0-1138 | 1369 | 3 | 6 | 1.42 | 533 of 1366 |
| Konclude master | 1372 | 3 | 3 | 1.56 | 440 of 1369 |
| HermiT | 1288 | 1 | 85 | 46.69 | 2 of 1287 |
| Openllet | 1215 | 2 | 159 | 48.82 | 0 of 1213 |
| JFact | 1021 | 1 | 352 | 64.53 | 0 of 1020 |
| FaCT++ | 1173 | 2 | 201 | 33.41 | 4 of 1171 |
| Sequoia | 553 | 0 | 819 | 78.13 | 0 of 553 |
| OxidOWL | 556 | 1 | 817 | 2.56 | 132 of 555 |
| RustDL | 1263 | 1 | 110 | 1.75 | 432 of 1262 |
| ELK | 1152 | 4 | 224 | 42.45 | 4 of 1148 |
| Whelk | 1159 | 5 | 218 | 54.37 | 1 of 1154 |

### with chains or transitive roles (330 inputs; KM solved 322)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 322 | 0 | 0 | 1.00 | 159 of 322 |
| KM 1.7.0 | 322 | 0 | 0 | 1.00 | 157 of 322 |
| Konclude 0.7.0-1138 | 322 | 1 | 1 | 1.35 | 121 of 321 |
| Konclude master | 323 | 2 | 1 | 1.41 | 108 of 321 |
| HermiT | 269 | 0 | 53 | 37.97 | 1 of 269 |
| Openllet | 205 | 0 | 117 | 51.12 | 1 of 205 |
| JFact | 100 | 0 | 222 | 93.44 | 1 of 100 |
| FaCT++ | 180 | 0 | 142 | 29.17 | 1 of 180 |
| Sequoia | 78 | 0 | 244 | 48.01 | 0 of 78 |
| OxidOWL | 35 | 0 | 287 | 21.00 | 3 of 35 |
| RustDL | 270 | 1 | 53 | 2.59 | 40 of 269 |
| ELK | 295 | 7 | 34 | 13.77 | 7 of 288 |
| Whelk | 260 | 4 | 66 | 22.11 | 5 of 256 |

## ABox

### ABox 1 - 999 assertions (491 inputs; KM solved 485)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 486 | 1 | 0 | 0.95 | 271 of 485 |
| KM 1.7.0 | 486 | 1 | 0 | 0.91 | 307 of 485 |
| Konclude 0.7.0-1138 | 485 | 3 | 3 | 0.80 | 340 of 482 |
| Konclude master | 488 | 4 | 1 | 0.95 | 260 of 484 |
| HermiT | 457 | 0 | 28 | 43.44 | 1 of 457 |
| Openllet | 443 | 1 | 43 | 41.78 | 1 of 442 |
| JFact | 408 | 1 | 78 | 43.68 | 1 of 407 |
| FaCT++ | 427 | 1 | 59 | 24.78 | 1 of 426 |
| Sequoia | 0 | 0 | 485 |  | 0 of 0 |
| OxidOWL | 206 | 1 | 280 | 2.06 | 75 of 205 |
| RustDL | 436 | 1 | 50 | 0.73 | 261 of 435 |
| ELK | 351 | 6 | 140 | 40.46 | 3 of 345 |
| Whelk | 366 | 6 | 125 | 49.52 | 4 of 360 |

### ABox >= 1,000 assertions (457 inputs; KM solved 452)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 452 | 0 | 0 | 1.00 | 229 of 452 |
| KM 1.7.0 | 452 | 0 | 0 | 0.99 | 249 of 452 |
| Konclude 0.7.0-1138 | 450 | 0 | 2 | 2.00 | 119 of 450 |
| Konclude master | 451 | 0 | 1 | 2.00 | 118 of 451 |
| HermiT | 398 | 0 | 54 | 29.43 | 2 of 398 |
| Openllet | 352 | 0 | 100 | 35.48 | 0 of 352 |
| JFact | 199 | 0 | 253 | 111.43 | 0 of 199 |
| FaCT++ | 308 | 0 | 144 | 27.32 | 2 of 308 |
| Sequoia | 0 | 0 | 452 |  | 0 of 0 |
| OxidOWL | 112 | 0 | 340 | 14.38 | 10 of 112 |
| RustDL | 407 | 1 | 46 | 2.91 | 25 of 406 |
| ELK | 408 | 4 | 48 | 16.64 | 0 of 404 |
| Whelk | 365 | 1 | 88 | 27.08 | 1 of 364 |

### no ABox (759 inputs; KM solved 757)

| reasoner | solved | solved, KM did not | KM solved, it did not | median time ratio | faster than KM on |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 757 | 0 | 0 | 0.97 | 419 of 757 |
| KM 1.7.0 | 757 | 0 | 0 | 0.96 | 446 of 757 |
| Konclude 0.7.0-1138 | 756 | 1 | 2 | 1.88 | 195 of 755 |
| Konclude master | 756 | 1 | 2 | 2.02 | 170 of 755 |
| HermiT | 702 | 1 | 56 | 62.13 | 0 of 701 |
| Openllet | 625 | 1 | 133 | 67.29 | 0 of 624 |
| JFact | 514 | 0 | 243 | 89.88 | 0 of 514 |
| FaCT++ | 618 | 1 | 140 | 51.26 | 2 of 617 |
| Sequoia | 631 | 0 | 126 | 74.30 | 0 of 631 |
| OxidOWL | 273 | 0 | 484 | 2.62 | 50 of 273 |
| RustDL | 690 | 0 | 67 | 2.23 | 186 of 690 |
| ELK | 688 | 1 | 70 | 52.52 | 8 of 687 |
| Whelk | 688 | 2 | 71 | 65.03 | 1 of 686 |

## Where a reasoner beats KM

Subsets where the reasoner was faster than KM on more than half of at least 10 inputs both solved (the inputs KM did not solve are listed in README.md).

| subset | reasoner | solved, KM did not | faster on | median time ratio |
|---|---|---:|---:|---:|
| OWL 2 profile: in OWL 2 EL | KM 1.8.0 | 0 | 425 of 760 | 0.95 |
| OWL 2 profile: in OWL 2 EL | KM 1.7.0 | 0 | 467 of 760 | 0.94 |
| OWL 2 profile: outside OWL 2 EL | KM 1.8.0 | 1 | 494 of 935 | 0.99 |
| OWL 2 profile: outside OWL 2 EL | KM 1.7.0 | 1 | 535 of 935 | 0.97 |
| OWL 2 profile: outside OWL 2 EL | Konclude 0.7.0-1138 | 4 | 522 of 928 | 0.91 |
| size (logical axioms): 1,000 - 9,999 | KM 1.8.0 | 0 | 226 of 416 | 0.98 |
| size (logical axioms): 1,000 - 9,999 | KM 1.7.0 | 0 | 249 of 416 | 0.95 |
| size (logical axioms): 10,000 - 99,999 | KM 1.8.0 | 0 | 231 of 435 | 0.99 |
| size (logical axioms): 10,000 - 99,999 | KM 1.7.0 | 0 | 242 of 435 | 0.98 |
| size (logical axioms): < 1,000 axioms | KM 1.8.0 | 1 | 331 of 580 | 0.93 |
| size (logical axioms): < 1,000 axioms | KM 1.7.0 | 1 | 392 of 580 | 0.85 |
| size (logical axioms): < 1,000 axioms | Konclude 0.7.0-1138 | 1 | 339 of 578 | 0.89 |
| size (logical axioms): < 1,000 axioms | RustDL | 1 | 402 of 544 | 0.63 |
| nominals: no nominals | KM 1.8.0 | 1 | 754 of 1376 | 0.97 |
| nominals: no nominals | KM 1.7.0 | 1 | 824 of 1376 | 0.96 |
| nominals: with nominals | KM 1.8.0 | 0 | 165 of 318 | 0.99 |
| nominals: with nominals | KM 1.7.0 | 0 | 178 of 318 | 0.98 |
| nominals: with nominals | Konclude 0.7.0-1138 | 1 | 249 of 315 | 0.75 |
| nominals: with nominals | Konclude master | 1 | 219 of 317 | 0.80 |
| number restrictions: none | KM 1.8.0 | 0 | 657 of 1199 | 0.97 |
| number restrictions: none | KM 1.7.0 | 0 | 717 of 1199 | 0.95 |
| number restrictions: with number restrictions or functional roles | KM 1.8.0 | 1 | 262 of 495 | 0.99 |
| number restrictions: with number restrictions or functional roles | KM 1.7.0 | 1 | 285 of 495 | 0.97 |
| number restrictions: with number restrictions or functional roles | Konclude 0.7.0-1138 | 3 | 375 of 488 | 0.74 |
| number restrictions: with number restrictions or functional roles | Konclude master | 4 | 329 of 491 | 0.79 |
| datatypes: no datatypes | KM 1.8.0 | 1 | 800 of 1460 | 0.97 |
| datatypes: no datatypes | KM 1.7.0 | 1 | 854 of 1460 | 0.96 |
| datatypes: with datatypes | KM 1.8.0 | 0 | 119 of 234 | 1.00 |
| datatypes: with datatypes | KM 1.7.0 | 0 | 148 of 234 | 0.95 |
| datatypes: with datatypes | Konclude 0.7.0-1138 | 0 | 189 of 230 | 0.65 |
| datatypes: with datatypes | Konclude master | 0 | 179 of 232 | 0.72 |
| datatypes: with datatypes | RustDL | 0 | 95 of 184 | 0.95 |
| inverse roles: no inverse roles | KM 1.8.0 | 1 | 630 of 1154 | 0.97 |
| inverse roles: no inverse roles | KM 1.7.0 | 1 | 694 of 1154 | 0.95 |
| inverse roles: with inverse roles | KM 1.8.0 | 0 | 289 of 540 | 0.99 |
| inverse roles: with inverse roles | KM 1.7.0 | 0 | 308 of 540 | 0.97 |
| inverse roles: with inverse roles | Konclude 0.7.0-1138 | 2 | 375 of 533 | 0.77 |
| inverse roles: with inverse roles | Konclude master | 3 | 329 of 537 | 0.87 |
| disjunction: Horn (no disjunction) | KM 1.8.0 | 0 | 640 of 1169 | 0.97 |
| disjunction: Horn (no disjunction) | KM 1.7.0 | 0 | 685 of 1169 | 0.96 |
| disjunction: with disjunctive clauses | KM 1.8.0 | 1 | 279 of 525 | 0.99 |
| disjunction: with disjunctive clauses | KM 1.7.0 | 1 | 317 of 525 | 0.97 |
| disjunction: with disjunctive clauses | Konclude 0.7.0-1138 | 4 | 412 of 518 | 0.73 |
| disjunction: with disjunctive clauses | Konclude master | 5 | 359 of 521 | 0.80 |
| role chains / transitivity: none | KM 1.8.0 | 1 | 760 of 1372 | 0.97 |
| role chains / transitivity: none | KM 1.7.0 | 1 | 845 of 1372 | 0.95 |
| ABox: ABox 1 - 999 assertions | KM 1.8.0 | 1 | 271 of 485 | 0.95 |
| ABox: ABox 1 - 999 assertions | KM 1.7.0 | 1 | 307 of 485 | 0.91 |
| ABox: ABox 1 - 999 assertions | Konclude 0.7.0-1138 | 3 | 340 of 482 | 0.80 |
| ABox: ABox 1 - 999 assertions | Konclude master | 4 | 260 of 484 | 0.95 |
| ABox: ABox 1 - 999 assertions | RustDL | 1 | 261 of 435 | 0.73 |
| ABox: ABox >= 1,000 assertions | KM 1.8.0 | 0 | 229 of 452 | 1.00 |
| ABox: ABox >= 1,000 assertions | KM 1.7.0 | 0 | 249 of 452 | 0.99 |
| ABox: no ABox | KM 1.8.0 | 0 | 419 of 757 | 0.97 |
| ABox: no ABox | KM 1.7.0 | 0 | 446 of 757 | 0.96 |
