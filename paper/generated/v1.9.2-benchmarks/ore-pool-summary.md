# Results

1708 inputs. Times are wall-clock seconds of the measured run, memory the peak resident memory of the process tree. Medians and totals are over the inputs the reasoner solved.

### Classification

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,568 | 31 | 10,461 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 15 | 0 | 7 | 3.61 | 15,490 | 256 | 15,964 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 15 | 0 | 7 | 4.36 | 18,370 | 272 | 20,091 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 15 | 0 | 7 | 4.38 | 17,831 | 275 | 19,981 |
| KM 1.9.0 with the nominal fix (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,542 | 31 | 11,574 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 19 | 0 | 7 | 5.07 | 20,847 | 299 | 12,768 |
| KM 1.9.0 (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,670 | 31 | 11,474 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 18 | 0 | 7 | 4.16 | 19,069 | 287 | 12,845 |
| KM head (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,640 | 31 | 10,813 |
| KM 1.7.0 (CLI) | 1696 | 12 | 0 | 0 | 0.12 | 2,509 | 31 | 10,799 |
| KM head (Protégé plugin, OWL API) | 1684 | 17 | 0 | 7 | 4.44 | 19,799 | 279 | 12,793 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1684 | 18 | 0 | 6 | 4.45 | 19,714 | 277 | 12,788 |
| KM 1.8.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,454 | 31 | 11,813 |
| Konclude 0.7.0-1138 | 1697 | 6 | 5 | 0 | 0.18 | 4,360 | 49 | 11,118 |
| Konclude master (unreleased) | 1697 | 4 | 7 | 0 | 0.18 | 4,604 | 76 | 14,812 |
| HermiT 1.4.5.519 | 1557 | 135 | 0 | 16 | 4.15 | 21,917 | 169 | 2,949 |
| Openllet 2.6.5 | 1430 | 256 | 0 | 22 | 3.81 | 18,703 | 173 | 16,026 |
| JFact 5.0.3 | 1256 | 416 | 0 | 36 | 3.66 | 18,553 | 164 | 7,325 |
| FaCT++ 1.6.5 | 1376 | 252 | 1 | 79 | 2.13 | 14,538 | 122 | 7,227 |
| Sequoia 0.6.1-alpha | 632 | 44 | 0 | 1032 | 5.40 | 8,760 | 247 | 16,050 |
| OxidOWL 2.1.2 | 939 | 761 | 5 | 3 | 0.77 | 22,740 | 25 | 6,312 |
| RustDL 0.4.44 | 1537 | 113 | 9 | 49 | 0.24 | 7,253 | 62 | 17,740 |
| ELK 0.6.0 | 1705 | 3 | 0 | 0 | 3.65 | 15,303 | 166 | 6,889 |
| Whelk 2.0.0 | 1666 | 42 | 0 | 0 | 5.01 | 24,658 | 204 | 7,178 |

### Consistency

| reasoner | solved | timeout | memout | error / rejected | median time (s) | total time (s) | median memory (MiB) | max memory (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,568 | 31 | 10,461 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1685 | 16 | 0 | 7 | 3.50 | 14,207 | 259 | 9,260 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1685 | 15 | 1 | 7 | 4.30 | 16,997 | 261 | 9,277 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 15 | 0 | 7 | 4.26 | 16,573 | 258 | 19,817 |
| KM 1.9.0 with the nominal fix (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,542 | 31 | 11,574 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 19 | 0 | 7 | 4.93 | 19,757 | 298 | 12,018 |
| KM 1.9.0 (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,670 | 31 | 11,474 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1684 | 17 | 0 | 7 | 4.09 | 18,121 | 276 | 12,025 |
| KM head (CLI) | 1695 | 12 | 0 | 1 | 0.13 | 2,640 | 31 | 10,813 |
| KM 1.7.0 (CLI) | 1696 | 12 | 0 | 0 | 0.12 | 2,509 | 31 | 10,799 |
| KM head (Protégé plugin, OWL API) | 1684 | 17 | 0 | 7 | 4.36 | 18,847 | 270 | 11,945 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1684 | 18 | 0 | 6 | 4.31 | 18,625 | 268 | 12,028 |
| KM 1.8.0 | 1696 | 12 | 0 | 0 | 0.12 | 2,454 | 31 | 11,813 |
| Konclude 0.7.0-1138 | 1703 | 2 | 3 | 0 | 0.09 | 2,146 | 31 | 5,627 |
| Konclude master (unreleased) | 1703 | 2 | 3 | 0 | 0.09 | 2,096 | 63 | 5,600 |
| HermiT 1.4.5.519 | 1670 | 22 | 0 | 16 | 2.83 | 13,139 | 150 | 7,826 |
| Openllet 2.6.5 | 1646 | 60 | 0 | 2 | 2.79 | 14,185 | 152 | 16,008 |
| JFact 5.0.3 | 1514 | 159 | 0 | 35 | 3.06 | 17,886 | 150 | 5,055 |
| FaCT++ 1.6.5 | 1564 | 66 | 0 | 78 | 2.07 | 12,187 | 126 | 5,627 |
| Sequoia 0.6.1-alpha | 633 | 43 | 0 | 1032 | 4.75 | 7,989 | 226 | 16,152 |
| OxidOWL 2.1.2 | 1054 | 646 | 5 | 3 | 0.49 | 19,967 | 26 | 6,291 |
| RustDL 0.4.44 | 1616 | 14 | 9 | 69 | 0.17 | 5,529 | 60 | 12,473 |
| ELK 0.6.0 | 1707 | 1 | 0 | 0 | 2.85 | 10,041 | 151 | 1,544 |
| Whelk 2.0.0 | 1677 | 31 | 0 | 0 | 4.25 | 20,750 | 199 | 7,962 |

### Classification, KM 1.9.2 (CLI) against each reasoner

Inputs solved by both KM 1.9.2 (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 2,425 | 15,490 | 1685 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 2,425 | 18,370 | 1686 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 2,425 | 17,831 | 1685 |
| KM 1.9.0 with the nominal fix (CLI) | 1695 | 2,568 | 2,542 | 830 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 2,224 | 20,847 | 1682 |
| KM 1.9.0 (CLI) | 1695 | 2,568 | 2,670 | 817 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 2,300 | 19,069 | 1682 |
| KM head (CLI) | 1695 | 2,568 | 2,640 | 919 |
| KM 1.7.0 (CLI) | 1695 | 2,568 | 2,508 | 738 |
| KM head (Protégé plugin, OWL API) | 1684 | 2,345 | 19,799 | 1683 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 2,343 | 19,711 | 1680 |
| KM 1.8.0 | 1695 | 2,568 | 2,454 | 783 |
| Konclude 0.7.0-1138 | 1693 | 2,544 | 4,278 | 1027 |
| Konclude master (unreleased) | 1692 | 2,530 | 4,326 | 1120 |
| HermiT 1.4.5.519 | 1556 | 978 | 21,859 | 1553 |
| Openllet 2.6.5 | 1428 | 533 | 18,650 | 1426 |
| JFact 5.0.3 | 1255 | 317 | 18,551 | 1254 |
| FaCT++ 1.6.5 | 1374 | 505 | 14,513 | 1368 |
| Sequoia 0.6.1-alpha | 632 | 394 | 8,760 | 632 |
| OxidOWL 2.1.2 | 938 | 129 | 22,739 | 887 |
| RustDL 0.4.44 | 1535 | 1,146 | 7,167 | 1043 |
| ELK 0.6.0 | 1693 | 2,538 | 14,958 | 1676 |
| Whelk 2.0.0 | 1657 | 2,184 | 24,425 | 1651 |

### Classification, KM 1.9.2 (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM 1.9.2 (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1686 | 15,490 | 2,425 | 1 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 15,490 | 18,370 | 1273 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 15,490 | 17,831 | 1331 |
| KM 1.9.0 with the nominal fix (CLI) | 1686 | 15,490 | 2,397 | 0 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 14,840 | 20,847 | 1552 |
| KM 1.9.0 (CLI) | 1686 | 15,490 | 2,499 | 1 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 14,971 | 19,069 | 1457 |
| KM head (CLI) | 1686 | 15,490 | 2,485 | 0 |
| KM 1.7.0 (CLI) | 1686 | 15,490 | 2,471 | 1 |
| KM head (Protégé plugin, OWL API) | 1684 | 15,252 | 19,799 | 1421 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 15,247 | 19,711 | 1437 |
| KM 1.8.0 | 1686 | 15,490 | 2,416 | 0 |
| Konclude 0.7.0-1138 | 1684 | 15,424 | 4,069 | 6 |
| Konclude master (unreleased) | 1683 | 15,393 | 4,145 | 6 |
| HermiT 1.4.5.519 | 1555 | 10,034 | 21,855 | 996 |
| Openllet 2.6.5 | 1424 | 7,374 | 18,640 | 947 |
| JFact 5.0.3 | 1251 | 4,989 | 18,541 | 840 |
| FaCT++ 1.6.5 | 1369 | 7,282 | 14,505 | 322 |
| Sequoia 0.6.1-alpha | 630 | 5,181 | 8,483 | 593 |
| OxidOWL 2.1.2 | 934 | 2,854 | 22,648 | 341 |
| RustDL 0.4.44 | 1529 | 11,640 | 7,028 | 88 |
| ELK 0.6.0 | 1686 | 15,490 | 14,839 | 723 |
| Whelk 2.0.0 | 1649 | 13,852 | 24,071 | 1421 |

### Classification, KM plugin-speed branch, final (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM plugin-speed branch, final (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1686 | 18,370 | 2,425 | 0 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 18,370 | 15,490 | 413 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 18,370 | 17,831 | 897 |
| KM 1.9.0 with the nominal fix (CLI) | 1686 | 18,370 | 2,397 | 0 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 17,689 | 20,847 | 1228 |
| KM 1.9.0 (CLI) | 1686 | 18,370 | 2,499 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 17,884 | 19,069 | 899 |
| KM head (CLI) | 1686 | 18,370 | 2,485 | 0 |
| KM 1.7.0 (CLI) | 1686 | 18,370 | 2,471 | 1 |
| KM head (Protégé plugin, OWL API) | 1684 | 18,156 | 19,799 | 1008 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 18,149 | 19,711 | 997 |
| KM 1.8.0 | 1686 | 18,370 | 2,416 | 0 |
| Konclude 0.7.0-1138 | 1684 | 18,283 | 4,069 | 7 |
| Konclude master (unreleased) | 1683 | 18,239 | 4,145 | 4 |
| HermiT 1.4.5.519 | 1555 | 11,871 | 21,855 | 761 |
| Openllet 2.6.5 | 1424 | 8,770 | 18,640 | 713 |
| JFact 5.0.3 | 1251 | 6,018 | 18,541 | 664 |
| FaCT++ 1.6.5 | 1369 | 8,637 | 14,505 | 263 |
| Sequoia 0.6.1-alpha | 630 | 6,041 | 8,483 | 476 |
| OxidOWL 2.1.2 | 934 | 3,467 | 22,648 | 323 |
| RustDL 0.4.44 | 1529 | 13,892 | 7,028 | 80 |
| ELK 0.6.0 | 1686 | 18,370 | 14,839 | 372 |
| Whelk 2.0.0 | 1649 | 16,453 | 24,071 | 1114 |

### Classification, KM plugin-speed branch (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM plugin-speed branch (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1686 | 17,831 | 2,425 | 1 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 17,831 | 15,490 | 355 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 17,831 | 18,370 | 789 |
| KM 1.9.0 with the nominal fix (CLI) | 1686 | 17,831 | 2,397 | 0 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 17,109 | 20,847 | 1235 |
| KM 1.9.0 (CLI) | 1686 | 17,831 | 2,499 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 17,296 | 19,069 | 983 |
| KM head (CLI) | 1686 | 17,831 | 2,485 | 0 |
| KM 1.7.0 (CLI) | 1686 | 17,831 | 2,471 | 1 |
| KM head (Protégé plugin, OWL API) | 1684 | 17,576 | 19,799 | 959 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 17,569 | 19,711 | 1011 |
| KM 1.8.0 | 1686 | 17,831 | 2,416 | 0 |
| Konclude 0.7.0-1138 | 1684 | 17,719 | 4,069 | 5 |
| Konclude master (unreleased) | 1683 | 17,688 | 4,145 | 5 |
| HermiT 1.4.5.519 | 1555 | 11,693 | 21,855 | 772 |
| Openllet 2.6.5 | 1424 | 8,742 | 18,640 | 708 |
| JFact 5.0.3 | 1251 | 6,040 | 18,541 | 674 |
| FaCT++ 1.6.5 | 1369 | 8,476 | 14,505 | 288 |
| Sequoia 0.6.1-alpha | 630 | 5,915 | 8,483 | 470 |
| OxidOWL 2.1.2 | 934 | 3,491 | 22,648 | 324 |
| RustDL 0.4.44 | 1529 | 13,566 | 7,028 | 80 |
| ELK 0.6.0 | 1686 | 17,831 | 14,839 | 424 |
| Whelk 2.0.0 | 1649 | 15,976 | 24,071 | 1108 |

### Classification, KM 1.9.0 with the nominal fix (CLI) against each reasoner

Inputs solved by both KM 1.9.0 with the nominal fix (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1695 | 2,542 | 2,568 | 865 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 2,397 | 15,490 | 1686 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 2,397 | 18,370 | 1686 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 2,397 | 17,831 | 1686 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 2,188 | 20,847 | 1682 |
| KM 1.9.0 (CLI) | 1695 | 2,542 | 2,670 | 863 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 2,265 | 19,069 | 1682 |
| KM head (CLI) | 1695 | 2,542 | 2,640 | 927 |
| KM 1.7.0 (CLI) | 1695 | 2,542 | 2,508 | 724 |
| KM head (Protégé plugin, OWL API) | 1684 | 2,308 | 19,799 | 1683 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 2,307 | 19,711 | 1681 |
| KM 1.8.0 | 1695 | 2,542 | 2,454 | 837 |
| Konclude 0.7.0-1138 | 1693 | 2,516 | 4,278 | 1030 |
| Konclude master (unreleased) | 1692 | 2,502 | 4,326 | 1142 |
| HermiT 1.4.5.519 | 1556 | 954 | 21,859 | 1553 |
| Openllet 2.6.5 | 1428 | 526 | 18,650 | 1427 |
| JFact 5.0.3 | 1255 | 310 | 18,551 | 1254 |
| FaCT++ 1.6.5 | 1374 | 494 | 14,513 | 1369 |
| Sequoia 0.6.1-alpha | 632 | 394 | 8,760 | 632 |
| OxidOWL 2.1.2 | 938 | 128 | 22,739 | 884 |
| RustDL 0.4.44 | 1535 | 1,125 | 7,167 | 1048 |
| ELK 0.6.0 | 1693 | 2,512 | 14,958 | 1676 |
| Whelk 2.0.0 | 1657 | 2,175 | 24,425 | 1651 |

### Classification, KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1682 | 20,847 | 2,224 | 0 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1682 | 20,847 | 14,840 | 130 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1682 | 20,847 | 17,689 | 454 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1682 | 20,847 | 17,109 | 447 |
| KM 1.9.0 with the nominal fix (CLI) | 1682 | 20,847 | 2,188 | 0 |
| KM 1.9.0 (CLI) | 1682 | 20,847 | 2,287 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1680 | 20,471 | 18,574 | 479 |
| KM head (CLI) | 1682 | 20,847 | 2,268 | 0 |
| KM 1.7.0 (CLI) | 1682 | 20,847 | 2,264 | 0 |
| KM head (Protégé plugin, OWL API) | 1681 | 20,829 | 19,240 | 483 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1680 | 20,819 | 19,201 | 606 |
| KM 1.8.0 | 1682 | 20,847 | 2,204 | 0 |
| Konclude 0.7.0-1138 | 1680 | 20,760 | 3,764 | 3 |
| Konclude master (unreleased) | 1679 | 20,725 | 3,816 | 4 |
| HermiT 1.4.5.519 | 1555 | 14,228 | 21,855 | 587 |
| Openllet 2.6.5 | 1424 | 10,437 | 18,640 | 541 |
| JFact 5.0.3 | 1251 | 6,915 | 18,541 | 542 |
| FaCT++ 1.6.5 | 1369 | 9,981 | 14,505 | 220 |
| Sequoia 0.6.1-alpha | 628 | 6,849 | 8,200 | 366 |
| OxidOWL 2.1.2 | 934 | 3,959 | 22,648 | 313 |
| RustDL 0.4.44 | 1528 | 16,492 | 6,957 | 69 |
| ELK 0.6.0 | 1682 | 20,847 | 14,457 | 190 |
| Whelk 2.0.0 | 1646 | 18,872 | 23,525 | 839 |

### Classification, KM 1.9.0 (CLI) against each reasoner

Inputs solved by both KM 1.9.0 (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1695 | 2,670 | 2,568 | 878 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 2,499 | 15,490 | 1685 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 2,499 | 18,370 | 1686 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 2,499 | 17,831 | 1686 |
| KM 1.9.0 with the nominal fix (CLI) | 1695 | 2,670 | 2,542 | 832 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 2,287 | 20,847 | 1682 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 2,354 | 19,069 | 1683 |
| KM head (CLI) | 1695 | 2,670 | 2,640 | 890 |
| KM 1.7.0 (CLI) | 1695 | 2,670 | 2,508 | 698 |
| KM head (Protégé plugin, OWL API) | 1684 | 2,405 | 19,799 | 1684 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 2,403 | 19,711 | 1680 |
| KM 1.8.0 | 1695 | 2,670 | 2,454 | 755 |
| Konclude 0.7.0-1138 | 1693 | 2,638 | 4,278 | 1046 |
| Konclude master (unreleased) | 1692 | 2,624 | 4,326 | 1127 |
| HermiT 1.4.5.519 | 1556 | 997 | 21,859 | 1554 |
| Openllet 2.6.5 | 1428 | 553 | 18,650 | 1425 |
| JFact 5.0.3 | 1255 | 328 | 18,551 | 1254 |
| FaCT++ 1.6.5 | 1374 | 519 | 14,513 | 1368 |
| Sequoia 0.6.1-alpha | 632 | 418 | 8,760 | 632 |
| OxidOWL 2.1.2 | 938 | 138 | 22,739 | 888 |
| RustDL 0.4.44 | 1535 | 1,194 | 7,167 | 1054 |
| ELK 0.6.0 | 1693 | 2,634 | 14,958 | 1672 |
| Whelk 2.0.0 | 1657 | 2,287 | 24,425 | 1651 |

### Classification, KM 1.9.0 (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM 1.9.0 (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1683 | 19,069 | 2,300 | 1 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1683 | 19,069 | 14,971 | 226 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1683 | 19,069 | 17,884 | 784 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1683 | 19,069 | 17,296 | 700 |
| KM 1.9.0 with the nominal fix (CLI) | 1683 | 19,069 | 2,265 | 1 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1680 | 18,574 | 20,471 | 1201 |
| KM 1.9.0 (CLI) | 1683 | 19,069 | 2,354 | 0 |
| KM head (CLI) | 1683 | 19,069 | 2,358 | 1 |
| KM 1.7.0 (CLI) | 1683 | 19,069 | 2,328 | 0 |
| KM head (Protégé plugin, OWL API) | 1682 | 19,008 | 19,412 | 839 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1681 | 19,002 | 19,298 | 873 |
| KM 1.8.0 | 1683 | 19,069 | 2,271 | 0 |
| Konclude 0.7.0-1138 | 1681 | 18,955 | 3,893 | 4 |
| Konclude master (unreleased) | 1680 | 18,921 | 3,954 | 5 |
| HermiT 1.4.5.519 | 1555 | 12,879 | 21,855 | 725 |
| Openllet 2.6.5 | 1424 | 9,465 | 18,640 | 679 |
| JFact 5.0.3 | 1250 | 6,024 | 18,304 | 655 |
| FaCT++ 1.6.5 | 1368 | 8,931 | 14,353 | 248 |
| Sequoia 0.6.1-alpha | 629 | 6,259 | 8,266 | 504 |
| OxidOWL 2.1.2 | 934 | 3,377 | 22,648 | 327 |
| RustDL 0.4.44 | 1528 | 14,983 | 6,985 | 70 |
| ELK 0.6.0 | 1683 | 19,069 | 14,425 | 239 |
| Whelk 2.0.0 | 1648 | 17,346 | 23,859 | 1145 |

### Classification, KM head (CLI) against each reasoner

Inputs solved by both KM head (CLI) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1695 | 2,640 | 2,568 | 776 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 2,485 | 15,490 | 1686 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 2,485 | 18,370 | 1686 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 2,485 | 17,831 | 1686 |
| KM 1.9.0 with the nominal fix (CLI) | 1695 | 2,640 | 2,542 | 768 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 2,268 | 20,847 | 1682 |
| KM 1.9.0 (CLI) | 1695 | 2,640 | 2,670 | 805 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 2,358 | 19,069 | 1682 |
| KM 1.7.0 (CLI) | 1695 | 2,640 | 2,508 | 680 |
| KM head (Protégé plugin, OWL API) | 1684 | 2,402 | 19,799 | 1683 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 2,401 | 19,711 | 1681 |
| KM 1.8.0 | 1695 | 2,640 | 2,454 | 763 |
| Konclude 0.7.0-1138 | 1693 | 2,611 | 4,278 | 1030 |
| Konclude master (unreleased) | 1692 | 2,597 | 4,326 | 1136 |
| HermiT 1.4.5.519 | 1556 | 978 | 21,859 | 1553 |
| Openllet 2.6.5 | 1428 | 536 | 18,650 | 1427 |
| JFact 5.0.3 | 1255 | 318 | 18,551 | 1254 |
| FaCT++ 1.6.5 | 1374 | 503 | 14,513 | 1368 |
| Sequoia 0.6.1-alpha | 632 | 402 | 8,760 | 632 |
| OxidOWL 2.1.2 | 938 | 130 | 22,739 | 886 |
| RustDL 0.4.44 | 1535 | 1,161 | 7,167 | 1059 |
| ELK 0.6.0 | 1693 | 2,612 | 14,958 | 1676 |
| Whelk 2.0.0 | 1657 | 2,254 | 24,425 | 1651 |

### Classification, KM head (Protégé plugin, OWL API) against each reasoner

Inputs solved by both KM head (Protégé plugin, OWL API) and the other reasoner; total time of each on that set.

| reasoner | solved by both | total time, left (s) | total time, other (s) | KM faster on |
|---|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1684 | 19,799 | 2,345 | 1 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1684 | 19,799 | 15,252 | 263 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1684 | 19,799 | 18,156 | 676 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1684 | 19,799 | 17,576 | 725 |
| KM 1.9.0 with the nominal fix (CLI) | 1684 | 19,799 | 2,308 | 1 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1681 | 19,240 | 20,829 | 1198 |
| KM 1.9.0 (CLI) | 1684 | 19,799 | 2,405 | 0 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1682 | 19,412 | 19,008 | 843 |
| KM head (CLI) | 1684 | 19,799 | 2,402 | 1 |
| KM 1.7.0 (CLI) | 1684 | 19,799 | 2,388 | 1 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1683 | 19,792 | 19,711 | 928 |
| KM 1.8.0 | 1684 | 19,799 | 2,322 | 1 |
| Konclude 0.7.0-1138 | 1683 | 19,706 | 4,009 | 4 |
| Konclude master (unreleased) | 1682 | 19,667 | 4,049 | 4 |
| HermiT 1.4.5.519 | 1555 | 13,335 | 21,855 | 714 |
| Openllet 2.6.5 | 1423 | 9,740 | 18,629 | 678 |
| JFact 5.0.3 | 1251 | 6,207 | 18,541 | 662 |
| FaCT++ 1.6.5 | 1369 | 9,223 | 14,505 | 237 |
| Sequoia 0.6.1-alpha | 630 | 6,587 | 8,483 | 487 |
| OxidOWL 2.1.2 | 934 | 3,423 | 22,648 | 323 |
| RustDL 0.4.44 | 1529 | 15,448 | 7,028 | 73 |
| ELK 0.6.0 | 1684 | 19,799 | 14,706 | 254 |
| Whelk 2.0.0 | 1647 | 17,718 | 23,823 | 1114 |

### Classification answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority |
|---|---:|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1695 | 1130 | 534 | 0 | 31 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1686 | 1124 | 531 | 0 | 31 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1686 | 1124 | 531 | 0 | 31 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 1124 | 531 | 0 | 31 |
| KM 1.9.0 with the nominal fix (CLI) | 1695 | 1130 | 534 | 0 | 31 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 1121 | 531 | 0 | 30 |
| KM 1.9.0 (CLI) | 1695 | 1130 | 534 | 0 | 31 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1683 | 1121 | 531 | 0 | 31 |
| KM head (CLI) | 1695 | 1130 | 534 | 0 | 31 |
| KM 1.7.0 (CLI) | 1696 | 1131 | 534 | 0 | 31 |
| KM head (Protégé plugin, OWL API) | 1684 | 1123 | 531 | 0 | 30 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1684 | 1123 | 531 | 0 | 30 |
| KM 1.8.0 | 1696 | 1131 | 534 | 0 | 31 |
| Konclude 0.7.0-1138 | 1697 | 1131 | 499 | 5 | 62 |
| Konclude master (unreleased) | 1697 | 1131 | 534 | 1 | 31 |
| HermiT 1.4.5.519 | 1557 | 1059 | 476 | 0 | 22 |
| Openllet 2.6.5 | 1430 | 964 | 445 | 10 | 11 |
| JFact 5.0.3 | 1256 | 804 | 317 | 135 | 0 |
| FaCT++ 1.6.5 | 1376 | 904 | 445 | 23 | 4 |
| Sequoia 0.6.1-alpha | 632 | 523 | 103 | 1 | 5 |
| OxidOWL 2.1.2 | 939 | 568 | 21 | 348 | 2 |
| RustDL 0.4.44 | 1537 | 1059 | 469 | 4 | 5 |
| ELK 0.6.0 | 1705 | 1133 | 278 | 257 | 37 |
| Whelk 2.0.0 | 1666 | 1108 | 276 | 246 | 36 |

### Consistency answers

| reasoner | solved | same as every other solver | agrees with majority | differs from majority | no majority |
|---|---:|---:|---:|---:|---:|
| KM 1.9.2 (CLI) | 1695 | 1559 | 134 | 0 | 2 |
| KM 1.9.2 (Protégé plugin, OWL API) | 1685 | 1550 | 133 | 0 | 2 |
| KM plugin-speed branch, final (Protégé plugin, OWL API) | 1685 | 1550 | 133 | 0 | 2 |
| KM plugin-speed branch (Protégé plugin, OWL API) | 1686 | 1551 | 133 | 0 | 2 |
| KM 1.9.0 with the nominal fix (CLI) | 1695 | 1559 | 134 | 0 | 2 |
| KM 1.9.0 with the nominal fix (Protégé plugin, OWL API) | 1682 | 1547 | 133 | 0 | 2 |
| KM 1.9.0 (CLI) | 1695 | 1559 | 134 | 0 | 2 |
| KM 1.9.0 (Protégé plugin, OWL API) | 1684 | 1549 | 133 | 0 | 2 |
| KM head (CLI) | 1695 | 1559 | 134 | 0 | 2 |
| KM 1.7.0 (CLI) | 1696 | 1560 | 134 | 0 | 2 |
| KM head (Protégé plugin, OWL API) | 1684 | 1550 | 133 | 0 | 1 |
| KM 1.7.0 (Protégé plugin, OWL API) | 1684 | 1550 | 133 | 0 | 1 |
| KM 1.8.0 | 1696 | 1560 | 134 | 0 | 2 |
| Konclude 0.7.0-1138 | 1703 | 1568 | 127 | 2 | 6 |
| Konclude master (unreleased) | 1703 | 1568 | 134 | 0 | 1 |
| HermiT 1.4.5.519 | 1670 | 1541 | 124 | 0 | 5 |
| Openllet 2.6.5 | 1646 | 1517 | 121 | 1 | 7 |
| JFact 5.0.3 | 1514 | 1390 | 89 | 35 | 0 |
| FaCT++ 1.6.5 | 1564 | 1438 | 109 | 17 | 0 |
| Sequoia 0.6.1-alpha | 633 | 624 | 9 | 0 | 0 |
| OxidOWL 2.1.2 | 1054 | 938 | 24 | 92 | 0 |
| RustDL 0.4.44 | 1616 | 1499 | 110 | 1 | 6 |
| ELK 0.6.0 | 1707 | 1571 | 102 | 32 | 2 |
| Whelk 2.0.0 | 1677 | 1553 | 83 | 39 | 2 |

### ELK and Whelk inside and outside OWL 2 EL

| reasoner | inputs | solved | differs from majority |
|---|---|---:|---:|
| ELK 0.6.0 | in OWL 2 EL (761) | 761 | 0 |
| ELK 0.6.0 | outside OWL 2 EL (947) | 944 | 257 |
| Whelk 2.0.0 | in OWL 2 EL (761) | 753 | 50 |
| Whelk 2.0.0 | outside OWL 2 EL (947) | 913 | 196 |
