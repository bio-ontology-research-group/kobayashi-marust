# Results

1708 inputs. Times are wall-clock seconds of the measured run, memory the peak resident memory of the process tree. Medians and totals are over the inputs the reasoner solved.

### Classification

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 1695 | 12 | 0 | 1 | 0.13 | 2,640 | 31 | 10,813 |
| KM 1.8.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,454 | 31 | 11,813 |
| KM 1.7.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,509 | 31 | 10,799 |
| Konclude 0.7.0-1138 | 1697 | 6 | 5 | 0 | 0.18 | 4,360 | 49 | 11,118 |
| Konclude master (unreleased) | 1697 | 4 | 7 | 0 | 0.18 | 4,604 | 76 | 14,812 |
| HermiT 1.4.5.519 | 1557 | 135 | 0 | 16 | 4.15 | 21,917 | 169 | 2,949 |
| Openllet 2.6.5 | 1430 | 256 | 0 | 22 | 3.81 | 18,703 | 173 | 16,026 |
| JFact 5.0.3 | 1256 | 416 | 0 | 36 | 3.66 | 18,553 | 164 | 7,325 |
| FaCT++ (d7f37735) | 1376 | 252 | 1 | 79 | 2.13 | 14,538 | 122 | 7,227 |
| Sequoia 0.6.1-alpha | 632 | 44 | 0 | 1032 | 5.40 | 8,760 | 247 | 16,050 |
| OxidOWL 2.1.2 | 939 | 761 | 5 | 3 | 0.28 | 8,516 | 23 | 6,312 |
| RustDL 0.4.44 | 1537 | 113 | 9 | 49 | 0.24 | 7,253 | 62 | 17,740 |
| ELK 0.6.0 | 1705 | 3 | 0 | 0 | 3.65 | 15,303 | 166 | 6,889 |
| Whelk 2.0.0 | 1666 | 42 | 0 | 0 | 5.01 | 24,658 | 204 | 7,178 |

### Consistency

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 1695 | 12 | 0 | 1 | 0.13 | 2,640 | 31 | 10,813 |
| KM 1.8.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,454 | 31 | 11,813 |
| KM 1.7.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,509 | 31 | 10,799 |
| Konclude 0.7.0-1138 | 1703 | 2 | 3 | 0 | 0.09 | 2,146 | 31 | 5,627 |
| Konclude master (unreleased) | 1703 | 2 | 3 | 0 | 0.09 | 2,096 | 63 | 5,600 |
| HermiT 1.4.5.519 | 1670 | 22 | 0 | 16 | 2.83 | 13,139 | 150 | 7,826 |
| Openllet 2.6.5 | 1646 | 60 | 0 | 2 | 2.79 | 14,185 | 152 | 16,008 |
| JFact 5.0.3 | 1514 | 159 | 0 | 35 | 3.06 | 17,886 | 150 | 5,055 |
| FaCT++ (d7f37735) | 1564 | 66 | 0 | 78 | 2.07 | 12,187 | 126 | 5,627 |
| Sequoia 0.6.1-alpha | 633 | 43 | 0 | 1032 | 4.75 | 7,989 | 226 | 16,152 |
| OxidOWL 2.1.2 | 1054 | 646 | 5 | 3 | 0.49 | 19,967 | 26 | 6,291 |
| RustDL 0.4.44 | 1616 | 14 | 9 | 69 | 0.17 | 5,529 | 60 | 12,473 |
| ELK 0.6.0 | 1707 | 1 | 0 | 0 | 2.85 | 10,041 | 151 | 1,544 |
| Whelk 2.0.0 | 1677 | 31 | 0 | 0 | 4.25 | 20,750 | 199 | 7,962 |

### Classification, KM release-merge head against each reasoner

Inputs solved by both KM release-merge head and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, KM (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.8.0 | 1695 | 2,640 | 2,454 | 763 |
| KM 1.7.0 | 1695 | 2,640 | 2,508 | 680 |
| Konclude 0.7.0-1138 | 1693 | 2,611 | 4,278 | 1030 |
| Konclude master (unreleased) | 1692 | 2,597 | 4,326 | 1136 |
| HermiT 1.4.5.519 | 1556 | 978 | 21,859 | 1553 |
| Openllet 2.6.5 | 1428 | 536 | 18,650 | 1427 |
| JFact 5.0.3 | 1255 | 318 | 18,551 | 1254 |
| FaCT++ (d7f37735) | 1374 | 503 | 14,513 | 1368 |
| Sequoia 0.6.1-alpha | 632 | 402 | 8,760 | 632 |
| OxidOWL 2.1.2 | 938 | 130 | 8,516 | 727 |
| RustDL 0.4.44 | 1535 | 1,161 | 7,167 | 1059 |
| ELK 0.6.0 | 1693 | 2,612 | 14,958 | 1676 |
| Whelk 2.0.0 | 1657 | 2,254 | 24,425 | 1651 |

### Classification, KM 1.8.0 against each reasoner

Inputs solved by both KM 1.8.0 and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, KM (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM release-merge head | 1695 | 2,454 | 2,640 | 932 |
| KM 1.7.0 | 1696 | 2,454 | 2,509 | 718 |
| Konclude 0.7.0-1138 | 1694 | 2,428 | 4,278 | 1076 |
| Konclude master (unreleased) | 1693 | 2,415 | 4,326 | 1162 |
| HermiT 1.4.5.519 | 1556 | 911 | 21,859 | 1554 |
| Openllet 2.6.5 | 1429 | 528 | 18,654 | 1429 |
| JFact 5.0.3 | 1256 | 304 | 18,553 | 1256 |
| FaCT++ (d7f37735) | 1375 | 496 | 14,515 | 1371 |
| Sequoia 0.6.1-alpha | 632 | 414 | 8,760 | 632 |
| OxidOWL 2.1.2 | 939 | 121 | 8,516 | 744 |
| RustDL 0.4.44 | 1536 | 1,054 | 7,167 | 1069 |
| ELK 0.6.0 | 1694 | 2,422 | 14,961 | 1673 |
| Whelk 2.0.0 | 1658 | 2,074 | 24,427 | 1653 |

### Classification answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority: shared | no majority: alone |
|---|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 1695 | 1130 | 534 | 0 | 30 | 1 |
| KM 1.8.0 | 1696 | 1131 | 534 | 0 | 30 | 1 |
| KM 1.7.0 | 1696 | 1131 | 534 | 0 | 30 | 1 |
| Konclude 0.7.0-1138 | 1697 | 1131 | 499 | 5 | 58 | 4 |
| Konclude master (unreleased) | 1697 | 1131 | 534 | 1 | 28 | 3 |
| HermiT 1.4.5.519 | 1557 | 1059 | 476 | 0 | 22 | 0 |
| Openllet 2.6.5 | 1430 | 964 | 445 | 10 | 11 | 0 |
| JFact 5.0.3 | 1256 | 804 | 317 | 135 | 0 | 0 |
| FaCT++ (d7f37735) | 1376 | 904 | 445 | 23 | 4 | 0 |
| Sequoia 0.6.1-alpha | 632 | 523 | 103 | 1 | 5 | 0 |
| OxidOWL 2.1.2 | 939 | 568 | 21 | 348 | 1 | 1 |
| RustDL 0.4.44 | 1537 | 1059 | 469 | 4 | 5 | 0 |
| ELK 0.6.0 | 1705 | 1133 | 278 | 257 | 2 | 35 |
| Whelk 2.0.0 | 1666 | 1108 | 276 | 246 | 5 | 31 |

### Consistency answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority: shared | no majority: alone |
|---|---:|---:|---:|---:|---:|---:|
| KM release-merge head | 1695 | 1559 | 134 | 0 | 2 | 0 |
| KM 1.8.0 | 1696 | 1560 | 134 | 0 | 2 | 0 |
| KM 1.7.0 | 1696 | 1560 | 134 | 0 | 2 | 0 |
| Konclude 0.7.0-1138 | 1703 | 1568 | 127 | 2 | 6 | 0 |
| Konclude master (unreleased) | 1703 | 1568 | 134 | 0 | 1 | 0 |
| HermiT 1.4.5.519 | 1670 | 1541 | 124 | 0 | 5 | 0 |
| Openllet 2.6.5 | 1646 | 1517 | 121 | 1 | 7 | 0 |
| JFact 5.0.3 | 1514 | 1390 | 89 | 35 | 0 | 0 |
| FaCT++ (d7f37735) | 1564 | 1438 | 109 | 17 | 0 | 0 |
| Sequoia 0.6.1-alpha | 633 | 624 | 9 | 0 | 0 | 0 |
| OxidOWL 2.1.2 | 1054 | 938 | 24 | 92 | 0 | 0 |
| RustDL 0.4.44 | 1616 | 1499 | 110 | 1 | 6 | 0 |
| ELK 0.6.0 | 1707 | 1571 | 102 | 32 | 1 | 1 |
| Whelk 2.0.0 | 1677 | 1553 | 83 | 39 | 1 | 1 |

### ELK and Whelk inside and outside OWL 2 EL

| reasoner | inputs | solved | differs from majority |
|---|---|---:|---:|
| ELK 0.6.0 | in OWL 2 EL (761) | 761 | 0 |
| ELK 0.6.0 | outside OWL 2 EL (947) | 944 | 257 |
| Whelk 2.0.0 | in OWL 2 EL (761) | 753 | 50 |
| Whelk 2.0.0 | outside OWL 2 EL (947) | 913 | 196 |
