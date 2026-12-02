#!/usr/bin/env python3
"""gens.py GEN SEED COUNT OUTDIR: write COUNT ontologies of generator GEN to OUTDIR/GEN_SEED_N.ofn.

The existing fuzzers mix generation and km runs in one script; this wrapper executes only their
generation part (the source up to `def run(` or up to the module-level case loop) and calls the
generator function, so every generator feeds the same campaign driver.
  missed  gens/fuzz_missed.py   case(rng) -> (feats, text)
  block   gens/fuzz_block.py    case(rng) -> (feats, text)
  func2   gens/fuzz_func2.py    case(rng) -> (feats, text)
  e9      gens/fuzz_e9.py       gen(rng)  -> text   (review/e9 NamedRoleBound fuzz)
  real    gens/fuzz_real.py     gen(rng)  -> text   (review/e10 realization fuzz)
  chain   gens/gen_chain.py     gen(rng)  -> text   (dsound chain generator)
  cover   gens/gen_cover.py     gen(rng, i) -> text (ncover nominal covers)
  conj    gens/gen_conj2.py     script writing its own files (dsound conjunctive generator)
  new     gens/gen_new.py       gen(rng)  -> text   (feature mixes the others miss)
  inv     gens/gen_inv.py       gen(rng)  -> text   (nominals next to inverse roles)
"""
import os, random, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))


def load(path, cut, argv):
    src = open(path).read()
    src = src[: src.index(cut)] if cut else src
    ns = {'__name__': 'gen_' + os.path.basename(path)}
    old = sys.argv
    sys.argv = argv
    try:
        exec(compile(src, path, 'exec'), ns)
    finally:
        sys.argv = old
    return ns


def main():
    gen, seed, count, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    os.makedirs(out, exist_ok=True)
    g = lambda name: os.path.join(HERE, 'gens', name)
    tmp = os.path.join(out, '.gen-scratch')
    if gen == 'conj':
        os.makedirs(tmp, exist_ok=True)
        subprocess.run([sys.executable, g('gen_conj2.py'), str(seed), str(count), tmp], check=True,
                       stdout=subprocess.DEVNULL)
        for n, f in enumerate(sorted(os.listdir(tmp))):
            os.replace(os.path.join(tmp, f), os.path.join(out, f'{gen}_{seed}_{n}.ofn'))
        os.rmdir(tmp)
        return
    argv = ['x', 'km', str(seed), str(count), tmp]
    if gen in ('missed', 'block', 'func2'):
        ns = load(g({'missed': 'fuzz_missed.py', 'block': 'fuzz_block.py', 'func2': 'fuzz_func2.py'}[gen]),
                  '\ndef run(', argv)
        fn = lambda rng, i: ns['case'](rng)[1]
    elif gen in ('e9', 'real'):
        ns = load(g({'e9': 'fuzz_e9.py', 'real': 'fuzz_real.py'}[gen]), '\ndef run(', argv)
        fn = lambda rng, i: ns['gen'](rng)
    elif gen == 'chain':
        ns = load(g('gen_chain.py'), '\nrng = random.Random(seed)', ['x', str(seed), str(count), tmp])
        fn = lambda rng, i: ns['gen'](rng)
    elif gen == 'cover':
        ns = load(g('gen_cover.py'), '\nif __name__ ==', ['x'])
        fn = lambda rng, i: ns['gen'](rng, i)
    elif gen == 'new':
        ns = load(g('gen_new.py'), None, ['x'])
        fn = lambda rng, i: ns['gen'](rng)
    elif gen == 'inv':
        ns = load(g('gen_inv.py'), None, ['x'])
        fn = lambda rng, i: ns['gen'](rng)
    elif gen == 'unit':
        ns = load(g('gen_unit.py'), None, ['x'])
        fn = lambda rng, i: ns['gen'](rng)
    elif gen == 'invu':
        ns = load(g('gen_invu.py'), None, ['x'])
        fn = lambda rng, i: ns['gen'](rng)
    elif gen == 'nifp':
        ns = load(g('gen_nifp.py'), "\nif __name__ ==", ['x'])
        fn = lambda rng, i: ns['gen'](rng)
    elif gen == 'invt':
        ns = load(g('gen_invt.py'), None, ['x'])
        fn = lambda rng, i: ns['gen'](rng)
    else:
        sys.exit(f'unknown generator {gen}')
    if os.path.isdir(tmp) and not os.listdir(tmp):
        os.rmdir(tmp)
    rng = random.Random(seed)
    for n in range(count):
        open(os.path.join(out, f'{gen}_{seed}_{n}.ofn'), 'w').write(fn(rng, n))


if __name__ == '__main__':
    main()
