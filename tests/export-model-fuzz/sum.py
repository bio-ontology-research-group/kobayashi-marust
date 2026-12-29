#!/usr/bin/env python3
"""sum.py LOG... : add up the SUM lines of e1fuzz.py array tasks, list the CASE lines"""
import sys, collections
N = collections.Counter(); cases = []; done = 0
for f in sys.argv[1:]:
    for l in open(f, errors='replace'):
        if l.startswith('SUM '):
            p = l.split(' ', 3)[3].rsplit(' = ', 1); N[p[0]] += int(p[1])
        elif l.startswith('CASE '): cases.append(l.strip())
        elif l.startswith('TASK-DONE'): done += 1
print('tasks done:', done, 'of', len(sys.argv) - 1)
for k in sorted(N): print('%8d  %s' % (N[k], k))
print('CASE lines:', len(cases))
for c in cases[:int(__import__('os').environ.get('SHOW', '40'))]: print(c[:500])
