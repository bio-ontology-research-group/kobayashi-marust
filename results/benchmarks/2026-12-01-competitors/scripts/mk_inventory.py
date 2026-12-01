"""Write harness/inventory.json: every reasoner's artifact (path, sha256, version, build) and commands."""
import hashlib, json, sys
from pathlib import Path
R = Path(sys.argv[1]); B = R / 'bin'
J = ['/usr/bin/java', '-Xms256m', '-Xmx16g', '-XX:ActiveProcessorCount=1']
def h(p):
    d = hashlib.sha256(); d.update(Path(p).read_bytes()); return d.hexdigest()
def owlapi(jar, factory, version, extra=()):
    j = J + list(extra)
    return dict(path=str(jar), version=version, family='owlapi', factory=factory, modes={
        'cls': dict(task='classification', format='owlapi-tsv', command=j + ['-cp', '{bin}', 'org.kmbenchmark.FullIriClassifier', factory, '{in}', '{out}']),
        'con': dict(task='consistency', parse='owlapi', stdout=True, command=j + ['-cp', '{bin}', 'org.kmbenchmark.ConsistencyCheck', factory, '{in}'])})
KMFLAGS = dict(KM_HT_DDB='1', KM_HT_NATIVE_FULL='1', KM_CACHE_CONFORMANCE='1', KM_BRIDGE_SUBJECT_WORKERS_OVERRIDE='1',
               KM_FAST_IRI_GRAMMAR='1', KM_JSON_GRAPH_EDGES='1')
def km(path, version):
    return dict(path=str(path), version=version, family='km', env=KMFLAGS, modes={
        'cls': dict(task='classification', format='km-json', stdout=True, command=['{bin}', 'classify', '{in}'])})
def konclude(name, version):
    return dict(path=str(B / name / 'Konclude'), version=version, family='konclude',
                env={'LD_LIBRARY_PATH': str(B / name / 'runtime-lib')}, modes={
        'cls': dict(task='classification', format='owlxml', command=['{bin}', 'classification', '-w', '1', '-v', '-i', '{owlxml}', '-o', '{out}']),
        'con': dict(task='consistency', parse='konclude', stdout=True, command=['{bin}', 'consistency', '-w', '1', '-i', '{owlxml}'])})
JAR = R / 'harness/java'
inv = {
 'hermit': owlapi(JAR / 'hermit/target/runner-hermit.jar', 'org.semanticweb.HermiT.ReasonerFactory', 'HermiT 1.4.5.519 (Maven net.sourceforge.owlapi:org.semanticweb.hermit), OWL API 5.5.1'),
 'jfact': owlapi(JAR / 'jfact/target/runner-jfact.jar', 'uk.ac.manchester.cs.jfact.JFactFactory', 'JFact 5.0.3 (Maven net.sourceforge.owlapi:jfact), OWL API 5.5.1'),
 'openllet': owlapi(JAR / 'openllet/target/runner-openllet.jar', 'openllet.owlapi.OpenlletReasonerFactory', 'Openllet 2.6.5 (Maven com.github.galigator.openllet:openllet-owlapi), OWL API 5.5.1'),
 'elk': owlapi(JAR / 'elk/target/runner-elk.jar', 'org.semanticweb.elk.owlapi.ElkReasonerFactory', 'ELK 0.6.0 (Maven io.github.liveontologies:elk-owlapi), OWL API 5.5.1'),
 'whelk': owlapi(JAR / 'whelk/target/runner-whelk.jar', 'org.geneontology.whelk.owlapi.WhelkOWLReasonerFactory', 'Whelk 2.0.0 (Maven org.geneontology:whelk-owlapi_2.13), OWL API 5.5.1'),
 'konclude': konclude('konclude-1138', 'Konclude v0.7.0-1138 (latest release tag, commit 0002e806), built on Ibex, KoncludeWithoutRedland.pro, Qt 5.15.5'),
 'konclude-head': konclude('konclude-head', 'Konclude master 681d2ca1 (2026-11-29, unreleased), built on Ibex as the release'),
 'oxidowl': dict(path=str(B / 'oxidowl/oxidowl'), version='OxidOWL v2.1.2 (commit 0a63bf3e), built on Ibex, rustc 1.95.0', family='oxidowl', modes={
     'con': dict(task='consistency', parse='oxidowl', stdout=True, command=['{bin}', '--max-memory-mb', '{mem}', '-k', '{in}']),
     'cls': dict(task='classification', compose='oxidowl', command=['{bin}', '--max-memory-mb', '{mem}', 'classification', '-i', '{in}', '-o', '{out}'])}),
 'rustdl': dict(path=str(R / 'src/rustdl/rustdl-x86_64-unknown-linux-musl'), version='RustDL v0.4.44 (release binary x86_64-unknown-linux-musl, SHA256SUMS checked)', family='rustdl', modes={
     'cls': dict(task='classification', format='rustdl-json', stdout=True, command=['{bin}', 'classify', '--json', '--pair-timeout-ms', '0', '{in}']),
     'con': dict(task='consistency', parse='rustdl', stdout=True, command=['{bin}', 'consistent', '--json', '{in}'])}),
}
seq = B / 'sequoia/bin/sequoia'
if seq.is_file():
    inv['sequoia'] = dict(path=str(seq), version='Sequoia 0.6.1-alpha (GitHub andrewdbate/Sequoia c5248ec7, newest commit; no tagged release), built on Ibex with sbt, OWL API 4.5.0', family='sequoia', modes={
        'cls': dict(task='classification', format='functional', inconsistent_marker='Ontology is inconsistent', command=['{bin}', '-no-version-check', '-main', 'com.sequoiareasoner.cli.Sequoia', 'classify', '--output', '{out}', '{in}']),
        'con': dict(task='consistency', parse='sequoia', stdout=True, command=['{bin}', '-no-version-check', '-main', 'com.sequoiareasoner.cli.Sequoia', 'consistency', '{in}'])})
fj = JAR / 'factpp/target/runner-factpp.jar'
if fj.is_file():
    inv['factpp'] = owlapi(fj, 'uk.ac.manchester.cs.factplusplus.owlapiv3.FaCTPlusPlusReasonerFactory', 'FaCT++ 1.6.5 (newest source, tweag mirror of bitbucket dtsarkov/factplusplus d7f37735), JNI built on Ibex, OWL API 4.5.29', ['-Djava.library.path=' + str(B / 'factpp/lib')])
for k, p in [('km-head', B / 'km-head/km'), ('km-1.8.0', B / 'km-1.8.0/km'), ('km-1.7.0', B / 'km-1.7.0/km')]:
    if p.is_file():
        inv[k] = km(p, (B / k / 'VERSION').read_text().strip())
for k, v in list(inv.items()):
    if not Path(v['path']).is_file():
        print('missing', k, v['path']); del inv[k]; continue
    v['sha256'] = h(v['path'])
(R / 'harness/inventory.json').write_text(json.dumps({'reasoners': inv}, indent=1) + '\n')
print(sorted(inv))
