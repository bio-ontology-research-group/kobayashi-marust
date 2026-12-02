#!/usr/bin/env python3
"""Register KM 1.9.0 for the rerun of the KM rows (docs/RELEASE-1.9.0.md):

  km-1.9.0         R/bin/km-1.9.0/km, the competitor run's KM command line and environment (as km-head)
  km-owlapi-1.9.0  the Protégé-6 plugin jar built from the same commit, KM_BIN = km-1.9.0

  add_release_190.py COMMIT [VERSION]   VERSION (default 1.9.0) names the build: km-VERSION, km-owlapi-VERSION
  (1.9.0-fix: the build with the nominal-inverse-functional fix, second rerun 2026-12-02).

Adds both to R/inventory-suites.json (justification suite) and to the run_bench.py inventories of
random-root and cls-root. Existing entries are left as they are."""
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from common import R, digest, JAVA  # noqa: E402

commit = sys.argv[1] if len(sys.argv) > 1 else '?'
V = sys.argv[2] if len(sys.argv) > 2 else '1.9.0'
J = R / 'java'
b = R / f'bin/km-{V}/km'
km = dict(kind='km', bin=str(b), hash_path=str(b), sha256=digest(b), version=(b.parent / 'VERSION').read_text().strip())
jar = next((J / f'km-owlapi-{V}').glob('kobayashi-marust-protege6-*.jar'))
cp = f"{J / 'tools5'}:{jar}:{J / f'km-owlapi-{V}'}/lib/*"
plugin = dict(kind='owlapi', cp=cp, hash_path=str(jar), sha256=digest(jar),
              factory='org.bioontology.kobayashimarust.protege.KMReasonerFactory',
              explainer='generator:org.bioontology.kobayashimarust.protege.KMExplanationGeneratorFactory',
              env={'KM_BIN': km['bin']}, km_sha256=km['sha256'],
              version=f'KM Protégé 6 plugin {jar.name} (OWL API 5.5.1, OWL Explanation 5.0.1) running {km["version"]}')
p = R / 'inventory-suites.json'
inv = json.loads(p.read_text())
inv[f'km-{V}'], inv[f'km-owlapi-{V}'] = km, plugin
p.write_text(json.dumps(inv, indent=1) + '\n')
for root in ('random-root', 'cls-root'):
    p = R / root / 'harness/inventory.json'
    d = json.loads(p.read_text())
    rs = d['reasoners']
    cli = json.loads(json.dumps(rs['km-head']))
    cli.update(path=km['bin'], sha256=km['sha256'], version=km['version'])
    rs[f'km-{V}'] = cli
    rs[f'km-owlapi-{V}'] = dict(path=str(jar), sha256=plugin['sha256'], version=plugin['version'], family='owlapi',
                                 factory=plugin['factory'], env=plugin['env'], modes={
        'cls': dict(task='classification', format='owlapi-tsv',
                    command=JAVA + ['-cp', cp, 'org.kmbenchmark.FullIriClassifier', plugin['factory'], '{in}', '{out}']),
        'con': dict(task='consistency', parse='owlapi', stdout=True,
                    command=JAVA + ['-cp', cp, 'org.kmbenchmark.ConsistencyCheck', plugin['factory'], '{in}'])})
    p.write_text(json.dumps(d, indent=1) + '\n')
    print(root, sorted(rs))
print(f'km-{V}', km['sha256'], 'plugin', plugin['sha256'], 'commit', commit)
