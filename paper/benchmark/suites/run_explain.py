#!/usr/bin/env python3
"""Justification suite: one (query source, configuration) per call.

  run_explain.py TASK [--configs a,b,...]

Queries: R/justifications/queries/<source>/queries.tsv (PickQueries, fixed before any run): up to three
entailed, non-asserted named subsumptions or unsatisfiable classes per source, chosen among the
400 hash-first candidates as those with the largest STAR modules of 2..256 logical axioms. Every
configuration gets the same module file as its input and asks for up to LIMIT=10 justifications.

Configurations (inventory-suites.json):
  km-head, km-1.7.0               `km explain --max-justifications 10 MODULE subclass SUB SUPER`
                                  (`unsatisfiable SUB` when SUPER is owl:Nothing), JSON schema 2
  km-owlapi-head, km-owlapi-1.7.0 ExplainAll generator:KMExplanationGeneratorFactory (the Protégé plugin's
                                  OWL Explanation API generator), getExplanations(entailment, 10)
  hermit, openllet, jfact, elk, factpp
                                  ExplainAll owlexpl:<OWLReasonerFactory>: OWL Explanation's default
                                  generator (what Protégé's explanation panel uses), getExplanations(entailment, 10)
Measured: process wall time and peak memory (one core, 240 s, 20 GiB). Untimed afterwards: every returned
justification is checked by HermiT (and by JFact when HermiT generated it) with VerifyJustifications:
in the source, entails the query, subset-minimal.
"""
import csv
import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import common  # noqa: E402
from common import R, watchdog, digest, measure, untimed  # noqa: E402

LIMIT = 10
NOTHING = 'http://www.w3.org/2002/07/owl#Nothing'
CONFIGS = ['km-head', 'km-1.7.0', 'km-owlapi-head', 'km-owlapi-1.7.0', 'hermit', 'openllet', 'jfact', 'elk', 'factpp']
args = sys.argv[1:]
task = int(args[0])
if '--configs' in args:
    CONFIGS = args[args.index('--configs') + 1].split(',')
inv = common.suites_inventory()
Q = R / 'justifications/queries'
sources = sorted(p.name for p in Q.iterdir() if (p / 'queries.tsv').exists())
if task >= len(sources) * len(CONFIGS):
    sys.exit(0)
source, config = sources[task // len(CONFIGS)], CONFIGS[task % len(CONFIGS)]
if '--source' in args:  # smoke tests: one named source, TASK selects the configuration
    source, config = args[args.index('--source') + 1], CONFIGS[task % len(CONFIGS)]
# km-head-maxax: the CLI with --max-axioms 4096 (default 256 counts every source axiom, declarations
# included, and refuses larger modules); the check budget scales with it, (4096 + 2) * 10
EXTRA = ['--max-axioms', '4096'] if config.endswith('-maxax') else []
spec = inv[config[:-6] if config.endswith('-maxax') else config]
out = R / ('justifications/smoke' if '--source' in args else 'justifications/out') / source / config
done = out / 'result.json'
if done.exists():
    sys.exit(0)
if out.exists():
    subprocess.run(['rm', '-rf', str(out)])
out.mkdir(parents=True)
assert digest(spec['hash_path']) == spec['sha256'], 'artifact hash mismatch ' + config
with (Q / source / 'queries.tsv').open() as f:
    queries = list(csv.DictReader(f, delimiter='\t'))
result = {'source': source, 'config': config, 'version': spec['version'], 'artifact_sha256': spec['sha256'],
          'host': os.uname().nodename, 'slurm_job_id': os.getenv('SLURM_JOB_ID'), 'limit': LIMIT, 'queries': []}
verifier = inv['hermit']
watchdog.protect_supervisor()


def km_files(o, module, text):
    """KM schema-2 JSON -> j-NNN.ofn with the module's prefixes and declarations."""
    data = json.loads(text)
    decl = [l for l in Path(module).read_text().splitlines() if l.startswith('Declaration(')]
    prefixes = data.get('prefixDeclarations') or [l for l in Path(module).read_text().splitlines() if l.startswith('Prefix(')]
    js = data.get('justifications') or []
    files = []
    for k, j in enumerate(js):
        axioms = [a['functionalSyntax'] for a in j['axioms']]
        p = o / f'j-{k:03}.ofn'
        p.write_text('\n'.join(prefixes) + '\nOntology(\n' + '\n'.join(decl + axioms) + '\n)\n')
        files.append(p)
    meta = {k: data.get(k) for k in ('status', 'enumerationComplete', 'justificationLimitReached', 'limitReached',
                                     'checkLimitReached', 'classificationChecks', 'reasonerVersion')}
    return files, meta


for q in queries:
    module = Q / source / (q['query'] + '.ofn')
    assert digest(module) == q['module_sha256']
    o = out / q['query']
    row = {'query': q['query'], 'sub': q['sub_iri'], 'super': q['super_iri'], 'module_axioms': int(q['module_logical_axioms'])}
    if spec['kind'] == 'km':
        what = ['unsatisfiable', q['sub_iri']] if q['super_iri'] == NOTHING else ['subclass', q['sub_iri'], q['super_iri']]
        rec = measure([spec['bin'], 'explain', '--max-justifications', str(LIMIT)] + EXTRA + [str(module)] + what, o, 'answer.raw', spec.get('env'))
    else:
        rec = measure(common.JAVA + spec.get('jvm', []) + ['-cp', spec['cp'], 'org.kmbenchmark.ExplainAll', spec['explainer'], str(module),
                       q['sub_iri'], q['super_iri'], str(LIMIT), str(o / 'expl')], o, 'stdout', spec.get('env'))
    row.update(status=rec['status'], wall_s=rec['wall_s'], peak_bytes=rec['peak_bytes'], exit_code=rec['exit_code'])
    files = []
    try:
        if rec['status'] in ('executed', 'process_error'):
            if spec['kind'] == 'km':
                text = (o / 'answer.raw').read_text()
                files, meta = km_files(o, module, text)
                row['km'] = meta
                if rec['status'] == 'process_error' or meta.get('status') not in ('entailed',):
                    row['status'] = 'not_entailed_or_error' if rec['status'] == 'executed' else 'process_error'
                    row['error'] = (o / 'stderr').read_text(errors='replace')[-300:] + text[-300:]
                else:
                    row['status'] = 'solved'
            elif rec['status'] == 'executed' and (o / 'expl/result.tsv').exists():
                m = dict(l.split('\t')[1:3] for l in (o / 'expl/result.tsv').read_text().splitlines() if l.startswith('M\t'))
                row['explain_s'] = int(m['explain_ns']) / 1e9
                row['load_s'] = int(m['load_ns']) / 1e9
                files = sorted((o / 'expl').glob('j-*.ofn'))
                row['status'] = 'solved'
            else:
                row['error'] = (o / 'stderr').read_text(errors='replace')[-400:]
        row['justifications'] = len(files)
        if files:
            checks = [('hermit', inv['hermit'])] + ([('jfact', inv['jfact'])] if config == 'hermit' else [])
            row['verification'] = {}
            for vname, v in checks:
                untimed(common.JAVA + ['-cp', v['cp'], 'org.kmbenchmark.VerifyJustifications', v['factory'], str(module),
                                       q['sub_iri'], q['super_iri'], str(o / f'verify-{vname}.tsv')] + [str(p) for p in files],
                        o, f'verify-{vname}')
                with (o / f'verify-{vname}.tsv').open() as f:
                    vr = list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))
                row['verification'][vname] = vr
            # canonical axiom sets for cross-tool comparison: OWL API renderings from the HermiT check
            row['sets'] = [v['axioms'] for v in row['verification']['hermit']]
    except Exception as e:  # noqa: BLE001
        row['status'], row['answer_error'] = 'adapter_error', str(e)[:400]
    result['queries'].append(row)
    (out / 'partial.json').write_text(json.dumps(result) + '\n')
done.write_text(json.dumps(result) + '\n')
if (out / 'partial.json').exists():
    (out / 'partial.json').unlink()
