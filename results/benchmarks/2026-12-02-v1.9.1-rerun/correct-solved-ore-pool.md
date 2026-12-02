# Correctly solved, ORE pool classification (1708 inputs)

Reference answer exists for 1655 inputs (voter majority, or a hand check). Correct = equal to the reference; wrong = differs from it; unconfirmed = solved but the input has no reference. Times are over the correctly solved inputs.

| reasoner | correctly solved | wrong | unconfirmed | median time (s) | total time (s) |
|---|---:|---:|---:|---:|---:|
| KM 1.8.0 | 1,654 | 0 | 42 | 0.12 | 1,430 |
| KM 1.7.0 | 1,654 | 0 | 42 | 0.11 | 1,468 |
| KM 1.9.1 | 1,653 | 0 | 42 | 0.12 | 1,803 |
| KM 1.9.0 (release merge) | 1,653 | 0 | 42 | 0.12 | 1,598 |
| Konclude master (unreleased) | 1,653 | 1 | 43 | 0.17 | 3,217 |
| Konclude 0.7.0 | 1,650 | 4 | 43 | 0.16 | 3,166 |
| KM 1.9.0, Protégé plugin | 1,643 | 0 | 41 | 4.28 | 17,353 |
| HermiT 1.4.5 | 1,557 | 0 | 0 | 4.15 | 21,917 |
| RustDL 0.4.44 | 1,535 | 1 | 1 | 0.24 | 7,167 |
| Openllet 2.6.5 | 1,420 | 10 | 0 | 3.80 | 18,602 |
| ELK 0.6.0 | 1,392 | 261 | 52 | 3.71 | 12,213 |
| Whelk 2.0.0 | 1,370 | 250 | 46 | 4.75 | 17,278 |
| FaCT++ | 1,354 | 22 | 0 | 2.12 | 14,420 |
| JFact 5.0.3 | 1,121 | 135 | 0 | 3.33 | 16,083 |
| Sequoia 0.6.1-alpha | 631 | 1 | 0 | 5.41 | 8,756 |
| OxidOWL 2.1.2 | 590 | 349 | 0 | 0.15 | 3,353 |

## Head to head with KM 1.9.1, on inputs both solved correctly

| reasoner | both correct | KM 1.9.1 total (s) | other total (s) |
|---|---:|---:|---:|
| KM 1.9.0 (release merge) | 1,653 | 1,803 | 1,598 |
| KM 1.8.0 | 1,653 | 1,803 | 1,430 |
| KM 1.7.0 | 1,653 | 1,803 | 1,468 |
| KM 1.9.0, Protégé plugin | 1,643 | 1,642 | 17,353 |
| Konclude 0.7.0 | 1,648 | 1,776 | 3,161 |
| Konclude master (unreleased) | 1,651 | 1,801 | 3,213 |
| HermiT 1.4.5 | 1,556 | 1,111 | 21,859 |
| Openllet 2.6.5 | 1,418 | 572 | 18,550 |
| JFact 5.0.3 | 1,120 | 239 | 16,081 |
| FaCT++ | 1,352 | 517 | 14,395 |
| Sequoia 0.6.1-alpha | 631 | 439 | 8,756 |
| OxidOWL 2.1.2 | 589 | 66 | 3,353 |
| RustDL 0.4.44 | 1,534 | 1,271 | 7,167 |
| ELK 0.6.0 | 1,391 | 1,295 | 12,210 |
| Whelk 2.0.0 | 1,368 | 1,342 | 17,236 |
