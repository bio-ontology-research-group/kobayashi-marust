#!/usr/bin/env python3
"""check.py DUMP... : KLocal on KM_DUMP_WO dumps (decoded ground terms).
Every role atom R(s,t) with one end a ground Skolem term fI(oK) and the other an
individual oM must have M == K. Prints violations and a count of checked atoms."""
import re, sys
role = re.compile(r'([^\s&|()]+)\(([^(),]+(?:\([^()]*\))?),([^(),]+(?:\([^()]*\))?)\)')
comp = re.compile(r'^f\d+\(o(\d+)\)$'); ind = re.compile(r'^o(\d+)$')
tot = bad = 0
for fn in sys.argv[1:]:
    for line in open(fn, errors='replace'):
        if '->' not in line: continue
        for m in role.finditer(line):
            a, b = m.group(2), m.group(3)
            for s, t in ((a, b), (b, a)):
                cs, it = comp.match(s), ind.match(t)
                if cs and it:
                    tot += 1
                    if cs.group(1) != it.group(1):
                        bad += 1; print('VIOLATION', fn, line.strip())
print('checked', tot, 'violations', bad)
