"""Why did runs not give an accepted answer? Untimed, reads the per-run stderr and records on Ibex.

  categorize.py <root> <per-run.tsv> > failure-categories.tsv
"""
import collections
import json
import re
import sys
from pathlib import Path

root = Path(sys.argv[1])
RULES = [('unsupported construct', r'does not support|not supported|unsupported|UnsupportedEntailmentType|cannot handle|ReasonerInternalException: .*(?:datatype|Datatype)|UnsupportedDatatype|unknown datatype'),
         ('JVM out of memory', r'OutOfMemoryError'),
         ('literal rejected as malformed', r'MalformedLiteralException'),
         ('stack overflow', r'StackOverflowError|stack overflow'),
         ('input not loaded (parse/import)', r'OWLOntologyCreationException|UnparsableOntology|OWLParserException|parse error|Parse error|failed to parse|ParseError|UnloadableImport'),
         ('incomplete answer (declined)', r'incomplete|INCOMPLETE')]
counts = collections.Counter()
examples = {}
per_run = open(sys.argv[2], 'w')
per_run.write('ontology\treasoner\ttask\tstatus\tcategory\n')
for rdir in sorted(p for p in (root / 'out').iterdir() if p.is_dir()):
    for odir in rdir.glob('ore_ont_*'):
        for mdir in odir.iterdir():
            rec = mdir / 'record.json'
            if not rec.is_file():
                continue
            r = json.loads(rec.read_text())
            if r.get('status') in ('solved', 'timeout', 'memout'):
                continue
            err = ''
            if (mdir / 'stderr').is_file():
                with (mdir / 'stderr').open('rb') as h:
                    h.seek(0, 2)
                    h.seek(max(0, h.tell() - 20000))
                    err = h.read().decode(errors='replace')
            err += '\n' + (r.get('answer_error') or '')
            cat = None
            if r.get('status') == 'answer_rejected':
                cat = 'answer rejected: ' + ('incomplete or dropped axioms' if 'incomplete reasoning or dropped' in err else
                                             'classes outside source signature' if 'outside source signature' in err else
                                             'its consistency run did not finish' if 'consistency run not solved' in err else
                                             'omits source classes' if 'omits source classes' in err else 'other')
            elif r.get('exit_code') == 3 and rdir.name.startswith(('km', 'rustdl')):
                cat = 'incomplete answer (declined)'
            else:
                for name, pat in RULES:
                    if re.search(pat, err):
                        cat = name
                        break
            if cat is None:
                m = re.findall(r'(?m)^(?:Exception in thread "main" )?([\w.$]+(?:Exception|Error)[^\n]{0,80})', err)
                cat = 'other: ' + (m[0][:90] if m else 'exit %s' % r.get('exit_code'))
            key = (rdir.name, mdir.name, r.get('status'), cat)
            counts[key] += 1
            per_run.write('\t'.join([odir.name, rdir.name, mdir.name, str(r.get('status')), cat]) + '\n')
            examples.setdefault(key, odir.name)
print('reasoner\ttask\tstatus\tcategory\truns\texample')
for k, v in sorted(counts.items()):
    print('\t'.join(k) + '\t%d\t%s' % (v, examples[k]))
