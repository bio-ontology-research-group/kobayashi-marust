#!/usr/bin/env python3
"""Write the random-ontology suite inputs into OUT/files and OUT/inputs.tsv.

  make_random_inputs.py OUT [FUZZ_ROOT]

scaled: gen_scaled.py, 5 expressivity levels x 4 sizes (25, 250, 2,500, 25,000 classes) x 4 seeds.
fuzz:   200 'standard' and 200 'blocking' cases sampled from the KM 1.7.0 differential fuzz
        (fuzz_missed.py -> fz2..fz4, fuzz_block.py -> fzb0..fzb7; 4,920 and 9,600 cases),
        taking the 200 file names with the smallest SHA-256 of '<dir>/<name>'.
"""
import hashlib, os, shutil, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).parent))
from gen_scaled import build, LEVELS
out = Path(sys.argv[1]); files = out / 'files'; files.mkdir(parents=True, exist_ok=True)
fuzz = Path(sys.argv[2]) if len(sys.argv) > 2 else Path('/mnt/data1/leechuck/km-work/v170/scratch/missed')
rows = []
for level in LEVELS:
    for n in (25, 250, 2500, 25000):
        for seed in range(1, 5):
            name = f'scaled-{level}-{n}-{seed}'
            (files / (name + '.ofn')).write_text(build(level, n, seed))
            rows.append((name, 'scaled', level, str(n), str(seed)))
for family, dirs in (('standard', ['fz2', 'fz3', 'fz4']), ('blocking', [f'fzb{i}' for i in range(8)])):
    cand = sorted((hashlib.sha256(f'{d}/{f}'.encode()).hexdigest(), d, f)
                  for d in dirs for f in os.listdir(fuzz / d) if f.endswith('.ofn'))
    for _, d, f in cand[:200]:
        name = f'fuzz-{family}-{d}-{f[:-4]}'
        shutil.copyfile(fuzz / d / f, files / (name + '.ofn'))
        rows.append((name, 'fuzz-' + family, 'template', '', ''))
with (out / 'inputs.tsv').open('w') as w:
    w.write('ontology\tsuite\tlevel\tclasses\tseed\tsha256\n')
    for r in rows:
        h = hashlib.sha256((files / (r[0] + '.ofn')).read_bytes()).hexdigest()
        w.write('\t'.join(r + (h,)) + '\n')
print(len(rows), 'inputs')
