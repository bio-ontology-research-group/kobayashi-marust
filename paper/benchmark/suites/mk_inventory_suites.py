#!/usr/bin/env python3
"""Write R/inventory-suites.json (configurations of the incremental and justification suites) and
R/random-root/harness/inventory.json, R/cls-root/harness/inventory.json (competitor run_bench.py format,
with the KM Protégé-plugin entries km-owlapi-head and km-owlapi-1.7.0 added).

Reuses read-only the competitor run's artifacts (C/bin/km-head, C/bin/km-1.7.0, C/bin/konclude-1138,
C/harness/java/*/target/runner-*.jar). Every entry records version, artifact path and SHA-256."""
import json
import shutil
import subprocess
from pathlib import Path

import sys
sys.path.insert(0, str(Path(__file__).parent))
from common import C, R, digest, JAVA  # noqa: E402

J = R / 'java'
comp = json.loads((C / 'harness/inventory.json').read_text())['reasoners']
FACTORIES = {'hermit': 'org.semanticweb.HermiT.ReasonerFactory', 'jfact': 'uk.ac.manchester.cs.jfact.JFactFactory',
             'openllet': 'openllet.owlapi.OpenlletReasonerFactory', 'elk': 'org.semanticweb.elk.owlapi.ElkReasonerFactory',
             'whelk': 'org.geneontology.whelk.owlapi.WhelkOWLReasonerFactory',
             'factpp': 'uk.ac.manchester.cs.factplusplus.owlapiv3.FaCTPlusPlusReasonerFactory'}
inv = {}
for k in ('km-head', 'km-1.7.0'):
    b = C / 'bin' / k / 'km'
    if b.is_file():
        inv[k] = dict(kind='km', bin=str(b), hash_path=str(b), sha256=digest(b), version=(C / 'bin' / k / 'VERSION').read_text().strip())
for k, f in FACTORIES.items():
    jar = Path(comp[k]['path'])
    four = k == 'factpp'
    cp = f"{J / ('tools4' if four else 'tools5')}:{jar}:{J / ('expl2' if four else 'expl5')}/*"
    inv[k] = dict(kind='owlapi', cp=cp, hash_path=str(jar), sha256=digest(jar), factory=f, explainer='owlexpl:' + f,
                  version=comp[k]['version'] + (', OWL Explanation 2.0.1' if four else ', OWL Explanation 5.0.1'),
                  jvm=['-Djava.library.path=' + str(C / 'bin/factpp/lib')] if four else [])
# Openllet incremental classifier (openllet-modularity): factory written for it (OpenlletIncrementalFactory)
oj = J / 'openllet-inc/target/runner-openllet-inc.jar'
oc = J / 'tools-openllet-inc'
subprocess.run(['javac', '--release', '11', '-nowarn', '-cp', str(oj), '-d', str(oc),
                str(R / 'src/suites/java-openllet/org/kmbenchmark/OpenlletIncrementalFactory.java')], check=True)
inv['openllet-inc'] = dict(kind='owlapi', cp=f"{J / 'tools5'}:{oc}:{oj}:{J / 'expl5'}/*", hash_path=str(oj), sha256=digest(oj),
                           factory='org.kmbenchmark.OpenlletIncrementalFactory',
                           version='Openllet 2.6.5 openllet.modularity.IncrementalClassifier (openllet-modularity 2.6.5), OWL API 5.5.1')
for v in ('head', '1.7.0'):
    jar = next((J / f'km-owlapi-{v}').glob('kobayashi-marust-protege6-*.jar'))
    km = inv.get('km-' + v)
    if not km:
        continue
    inv[f'km-owlapi-{v}'] = dict(kind='owlapi', cp=f"{J / 'tools5'}:{jar}:{J / f'km-owlapi-{v}'}/lib/*", hash_path=str(jar), sha256=digest(jar),
                                 factory='org.bioontology.kobayashimarust.protege.KMReasonerFactory',
                                 explainer='generator:org.bioontology.kobayashimarust.protege.KMExplanationGeneratorFactory',
                                 env={'KM_BIN': km['bin']}, km_sha256=km['sha256'],
                                 version=f'KM Protégé 6 plugin {jar.name} (OWL API 5.5.1, OWL Explanation 5.0.1) running {km["version"]}')
k = comp['konclude']
inv['konclude'] = dict(kind='konclude', bin=k['path'], hash_path=k['path'], sha256=k['sha256'], env=k.get('env', {}), version=k['version'])
(R / 'inventory-suites.json').write_text(json.dumps(inv, indent=1) + '\n')
print(sorted(inv))

# run_bench.py roots (random suite, Protégé classification variant)
for root, manifest in (('random-root', R / 'random/manifest.tsv'), ('cls-root', C / 'inputs/manifest.tsv')):
    rr = R / root
    (rr / 'inputs').mkdir(parents=True, exist_ok=True)
    if not (rr / 'harness').exists():
        shutil.copytree(C / 'harness/protocol', rr / 'harness/protocol')
        shutil.copy(C / 'harness/run_bench.py', rr / 'harness/run_bench.py')
        shutil.copy(C / 'harness/aggregate.py', rr / 'harness/aggregate.py')
    if manifest.exists():
        shutil.copy(manifest, rr / 'inputs/manifest.tsv')
    reasoners = dict(comp)
    for v in ('head', '1.7.0'):
        e = inv.get(f'km-owlapi-{v}')
        if not e:
            continue
        reasoners[f'km-owlapi-{v}'] = dict(path=e['hash_path'], sha256=e['sha256'], version=e['version'], family='owlapi',
                                          factory=e['factory'], env=e['env'], modes={
            'cls': dict(task='classification', format='owlapi-tsv',
                        command=JAVA + ['-cp', e['cp'], 'org.kmbenchmark.FullIriClassifier', e['factory'], '{in}', '{out}']),
            'con': dict(task='consistency', parse='owlapi', stdout=True,
                        command=JAVA + ['-cp', e['cp'], 'org.kmbenchmark.ConsistencyCheck', e['factory'], '{in}'])})
    (rr / 'harness/inventory.json').write_text(json.dumps({'reasoners': reasoners}, indent=1) + '\n')
    print(root, sorted(reasoners))
