"""Build inputs/manifest.tsv: the 1,708 admitted pool inputs of the pool gate (pool.txt),
their sha256, the verified OWL/XML conversion of 2026-10-04 (for Konclude) and the
source signature of the 2026-10-04 audit. Conversion receipts are checked as in
measure_classification.py (source hash, output hash, round-trip axioms and signature equal)."""
import hashlib, sys
from pathlib import Path
R = Path(sys.argv[1])
V = Path('/ibex/scratch/projects/c2014/hohndor/km/v145-comparative-20261004')
CONV, AUD = V / 'classification-konclude-53201252/conversion', V / 'classification-audit-53234885'
FILES = Path('/ibex/project/c2014/hohndor/km/corpus/pool_sample/files')
sig = {p.parent.name: p for p in AUD.glob('*/ore_ont_*/signature.tsv')}
def h(p):
    d = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''): d.update(b)
    return d.hexdigest()
out = ['ontology\tpath\tsha256\towlxml\tsignature']
bad = []
for n in (R / 'inputs/pool.txt').read_text().split():
    src = FILES / (n + '.owl'); s = h(src); ox = CONV / n / 'input.owlxml'
    lines = (CONV / n / 'roundtrip.tsv').read_text().splitlines()
    f = dict(l.split('\t', 2)[1:] for l in lines if l.startswith('M\t'))
    ok = lines and lines[-1] == 'Z\tcomplete' and f.get('source_sha256') == s and f.get('output_sha256') == h(ox) \
        and f.get('roundtrip_logical_axioms_equal') == 'true' and f.get('roundtrip_signature_equal') == 'true'
    if not ok: bad.append(n)
    out.append('\t'.join([n, str(src), s, str(ox) if ok else 'NONE', str(sig[n])]))
(R / 'inputs/manifest.tsv').write_text('\n'.join(out) + '\n')
print(len(out) - 1, 'inputs; conversions not verified:', len(bad), bad[:20])
