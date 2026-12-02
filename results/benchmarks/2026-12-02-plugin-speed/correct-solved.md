1708 inputs, 1655 with a reference answer.

| reasoner | solved | correctly solved | wrong | unconfirmed | median time (s) | total time (s) |
|---|---:|---:|---:|---:|---:|---:|
| km-owlapi-plugin-speed2 | 1,686 | 1,644 | 0 | 42 | 4.28 | 15,554 |
| km-owlapi-1.9.0-fix | 1,682 | 1,642 | 0 | 40 | 4.94 | 18,250 |
| km-owlapi-1.9.0 | 1,683 | 1,643 | 0 | 40 | 4.04 | 16,846 |
| km-owlapi-plugin-speed | 1,686 | 1,644 | 0 | 42 | 4.33 | 15,181 |
| km-1.9.0-fix | 1,695 | 1,653 | 0 | 42 | 0.12 | 1,548 |

On the 1,642 inputs both solve correctly: km-owlapi-plugin-speed2 total 15,230 s, median 4.27 s; km-owlapi-1.9.0-fix total 18,250 s, median 4.94 s; median per-input ratio km-owlapi-plugin-speed2/km-owlapi-1.9.0-fix 0.86.

Correct only for km-owlapi-plugin-speed2: ore_ont_15059, ore_ont_1559.
Correct only for km-owlapi-1.9.0-fix: none.

On the 1,643 inputs both solve correctly: km-owlapi-plugin-speed2 total 15,432 s, median 4.28 s; km-owlapi-1.9.0 total 16,846 s, median 4.04 s; median per-input ratio km-owlapi-plugin-speed2/km-owlapi-1.9.0 0.98.

Correct only for km-owlapi-plugin-speed2: ore_ont_8486.
Correct only for km-owlapi-1.9.0: none.
