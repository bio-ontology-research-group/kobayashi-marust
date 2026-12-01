# Results

585 inputs. Times are wall-clock seconds of the measured run, memory the peak resident memory of the process tree. Medians and totals are over the inputs the reasoner solved.

### Classification

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 578 | 6 | 0 | 1 | 0.14 | 917 | 34 | 10,813 |
| KM 1.8.0 | 579 | 6 | 0 | 0 | 0.13 | 926 | 33 | 11,813 |
| KM 1.7.0 | 579 | 6 | 0 | 0 | 0.13 | 946 | 33 | 10,799 |
| Konclude 0.7.0-1138 | 578 | 5 | 2 | 0 | 0.17 | 1,197 | 49 | 10,001 |
| Konclude master (unreleased) | 579 | 3 | 3 | 0 | 0.18 | 1,342 | 77 | 7,476 |
| HermiT 1.4.5.519 | 525 | 52 | 0 | 8 | 4.01 | 7,025 | 168 | 2,589 |
| Openllet 2.6.5 | 491 | 90 | 0 | 4 | 3.85 | 6,958 | 170 | 2,461 |
| JFact 5.0.3 | 437 | 131 | 0 | 17 | 3.68 | 6,826 | 162 | 988 |
| FaCT++ (d7f37735) | 472 | 86 | 0 | 27 | 2.03 | 3,881 | 114 | 926 |
| Sequoia 0.6.1-alpha | 138 | 17 | 0 | 430 | 4.91 | 1,577 | 205 | 8,991 |
| OxidOWL 2.1.2 | 330 | 250 | 3 | 2 | 0.33 | 3,764 | 23 | 540 |
| RustDL 0.4.44 | 513 | 49 | 2 | 21 | 0.22 | 2,207 | 60 | 17,740 |
| ELK 0.6.0 | 585 | 0 | 0 | 0 | 3.49 | 4,716 | 162 | 3,192 |
| Whelk 2.0.0 | 570 | 15 | 0 | 0 | 4.89 | 8,337 | 204 | 7,178 |

### Consistency

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 578 | 6 | 0 | 1 | 0.14 | 917 | 34 | 10,813 |
| KM 1.8.0 | 579 | 6 | 0 | 0 | 0.13 | 926 | 33 | 11,813 |
| KM 1.7.0 | 579 | 6 | 0 | 0 | 0.13 | 946 | 33 | 10,799 |
| Konclude 0.7.0-1138 | 582 | 2 | 1 | 0 | 0.09 | 692 | 32 | 4,668 |
| Konclude master (unreleased) | 582 | 2 | 1 | 0 | 0.09 | 671 | 63 | 4,694 |
| HermiT 1.4.5.519 | 570 | 7 | 0 | 8 | 2.80 | 4,237 | 149 | 7,826 |
| Openllet 2.6.5 | 560 | 25 | 0 | 0 | 2.75 | 4,424 | 151 | 13,092 |
| JFact 5.0.3 | 515 | 54 | 0 | 16 | 2.98 | 5,002 | 148 | 2,556 |
| FaCT++ (d7f37735) | 538 | 20 | 0 | 27 | 1.99 | 3,582 | 118 | 2,648 |
| Sequoia 0.6.1-alpha | 138 | 17 | 0 | 430 | 4.57 | 1,373 | 201 | 8,120 |
| OxidOWL 2.1.2 | 372 | 208 | 3 | 2 | 0.50 | 7,232 | 27 | 2,852 |
| RustDL 0.4.44 | 550 | 9 | 2 | 24 | 0.16 | 1,672 | 60 | 12,473 |
| ELK 0.6.0 | 585 | 0 | 0 | 0 | 2.79 | 3,200 | 150 | 1,521 |
| Whelk 2.0.0 | 572 | 13 | 0 | 0 | 4.14 | 7,044 | 199 | 7,208 |

### Classification, KM release-merge head against each reasoner

Inputs solved by both KM release-merge head and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, KM (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.8.0 | 578 | 917 | 926 | 273 |
| KM 1.7.0 | 578 | 917 | 946 | 240 |
| Konclude 0.7.0-1138 | 577 | 914 | 1,197 | 293 |
| Konclude master (unreleased) | 577 | 914 | 1,166 | 336 |
| HermiT 1.4.5.519 | 525 | 373 | 7,025 | 524 |
| Openllet 2.6.5 | 490 | 196 | 6,954 | 490 |
| JFact 5.0.3 | 436 | 131 | 6,824 | 436 |
| FaCT++ (d7f37735) | 471 | 193 | 3,880 | 469 |
| Sequoia 0.6.1-alpha | 138 | 73 | 1,577 | 138 |
| OxidOWL 2.1.2 | 329 | 53 | 3,763 | 250 |
| RustDL 0.4.44 | 511 | 381 | 2,121 | 333 |
| ELK 0.6.0 | 578 | 917 | 4,434 | 573 |
| Whelk 2.0.0 | 566 | 815 | 8,224 | 564 |

### Classification, KM 1.8.0 against each reasoner

Inputs solved by both KM 1.8.0 and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, KM (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM release-merge head | 578 | 926 | 917 | 305 |
| KM 1.7.0 | 579 | 926 | 946 | 234 |
| Konclude 0.7.0-1138 | 578 | 924 | 1,197 | 318 |
| Konclude master (unreleased) | 578 | 924 | 1,166 | 350 |
| HermiT 1.4.5.519 | 525 | 348 | 7,025 | 524 |
| Openllet 2.6.5 | 491 | 194 | 6,958 | 491 |
| JFact 5.0.3 | 437 | 127 | 6,826 | 437 |
| FaCT++ (d7f37735) | 472 | 190 | 3,881 | 471 |
| Sequoia 0.6.1-alpha | 138 | 78 | 1,577 | 138 |
| OxidOWL 2.1.2 | 330 | 53 | 3,764 | 258 |
| RustDL 0.4.44 | 512 | 391 | 2,121 | 340 |
| ELK 0.6.0 | 579 | 926 | 4,437 | 569 |
| Whelk 2.0.0 | 567 | 818 | 8,226 | 565 |

### Classification answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority: shared | no majority: alone |
|---|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 578 | 351 | 216 | 0 | 11 | 0 |
| KM 1.8.0 | 579 | 352 | 216 | 0 | 11 | 0 |
| KM 1.7.0 | 579 | 352 | 216 | 0 | 11 | 0 |
| Konclude 0.7.0-1138 | 578 | 352 | 197 | 3 | 25 | 1 |
| Konclude master (unreleased) | 579 | 352 | 215 | 1 | 10 | 1 |
| HermiT 1.4.5.519 | 525 | 327 | 185 | 0 | 13 | 0 |
| Openllet 2.6.5 | 491 | 304 | 176 | 4 | 7 | 0 |
| JFact 5.0.3 | 437 | 255 | 133 | 49 | 0 | 0 |
| FaCT++ (d7f37735) | 472 | 279 | 180 | 10 | 3 | 0 |
| Sequoia 0.6.1-alpha | 138 | 113 | 25 | 0 | 0 | 0 |
| OxidOWL 2.1.2 | 330 | 183 | 12 | 135 | 0 | 0 |
| RustDL 0.4.44 | 513 | 326 | 183 | 2 | 2 | 0 |
| ELK 0.6.0 | 585 | 356 | 100 | 116 | 1 | 12 |
| Whelk 2.0.0 | 570 | 347 | 98 | 112 | 3 | 10 |

### Consistency answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority: shared | no majority: alone |
|---|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 578 | 509 | 67 | 0 | 2 | 0 |
| KM 1.8.0 | 579 | 510 | 67 | 0 | 2 | 0 |
| KM 1.7.0 | 579 | 510 | 67 | 0 | 2 | 0 |
| Konclude 0.7.0-1138 | 582 | 514 | 63 | 2 | 3 | 0 |
| Konclude master (unreleased) | 582 | 514 | 67 | 0 | 1 | 0 |
| HermiT 1.4.5.519 | 570 | 506 | 62 | 0 | 2 | 0 |
| Openllet 2.6.5 | 560 | 494 | 61 | 1 | 4 | 0 |
| JFact 5.0.3 | 515 | 452 | 46 | 17 | 0 | 0 |
| FaCT++ (d7f37735) | 538 | 474 | 55 | 9 | 0 | 0 |
| Sequoia 0.6.1-alpha | 138 | 135 | 3 | 0 | 0 | 0 |
| OxidOWL 2.1.2 | 372 | 314 | 13 | 45 | 0 | 0 |
| RustDL 0.4.44 | 550 | 492 | 54 | 1 | 3 | 0 |
| ELK 0.6.0 | 585 | 516 | 49 | 18 | 1 | 1 |
| Whelk 2.0.0 | 572 | 508 | 40 | 22 | 1 | 1 |

### ELK and Whelk inside and outside OWL 2 EL

| reasoner | inputs | solved | differs from majority |
|---|---|---:|---:|
| ELK 0.6.0 | in OWL 2 EL (184) | 184 | 0 |
| ELK 0.6.0 | outside OWL 2 EL (401) | 401 | 116 |
| Whelk 2.0.0 | in OWL 2 EL (184) | 182 | 19 |
| Whelk 2.0.0 | outside OWL 2 EL (401) | 388 | 93 |
