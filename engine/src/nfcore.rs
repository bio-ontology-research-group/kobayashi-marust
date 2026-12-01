//! The clause-to-normal-form step of the bare EL route (`elcomplete::to_nf`),
//! in the Rust subset that Charon and Aeneas translate to Lean
//! (`lean-aeneas/NfCore/`).
//!
//! Input: the clause set with every name already interned (the string layer
//! in `elcomplete::to_nf` does that). An atom is `[kind, pred, s_kind, s_a,
//! s_b, t_kind, t_a, t_b]`: kind 0 is the concept atom `pred(s)`, kind 1 the
//! role atom `pred(s, t)`, any other kind an atom outside EL (equality). A
//! term `[kind, a, b]` is the variable `a` (kind 0), the function `a` applied
//! to the variable `b` (kind 1), or a term outside EL (any other kind:
//! individuals, nested functions). A clause is `[b0, b1, h1]`: body
//! `atoms[b0..b1]`, head `atoms[b1..h1]`.
//!
//! [`nf_classify`] reads one clause as one shape of the common-source
//! recogniser (`ELCommonSourceRecognizerCopy.classifyClause`) or as residual;
//! [`nf_emit`] appends its normal forms; [`nf_pair`] joins the two halves
//! `A(x) → R(x, f(x))`, `A(x) → B(f(x))` of each existential into `A ⊑ ∃R.B`
//! and declines (`false`) when a function's halves do not form one
//! existential. The string layer supplies, through [`NfAux`], the order of a
//! conjunction's operands (by name) and the auxiliary concept of each
//! conjunction prefix.
//!
//! Keep this file inside the translatable subset: no closures, no iterators,
//! plain `while` loops.

/// An interned atom, see the module note.
pub type NAtom = [u32; 8];

/// The interned `⊤` and `⊥` (`elcomplete::TOP`, `elcomplete::BOTTOM`).
pub const NF_TOP: u32 = 0;
pub const NF_BOTTOM: u32 = 1;

/// The string layer's part of the conjunction normal form.
pub trait NfAux {
    /// Reorder the operand ids (by name).
    fn nf_sort(&mut self, ids: &mut Vec<u32>);
    /// The auxiliary concept that stands for the conjunction of `prefix`.
    fn nf_aux(&mut self, prefix: &[u32]) -> u32;
}

/// The normal forms, in the column order of `idxcore`: NF1 `[a, b]` for
/// `a ⊑ b`, NF2 `[a, b, c]` for `a ⊓ b ⊑ c`, NF3 `[a, r, b]` for `a ⊑ ∃r.b`,
/// NF4 `[r, b, c]` for `∃r.b ⊑ c`, NF5 `a` for `a ⊑ ⊥`, NF6 `[r, s]`, NF7
/// `[r, s, t]` for `r ∘ s ⊑ t`, the reflexive roles; the existential halves
/// `[f, a, r]` and `[f, a, b]`; the residual clause indices; the concept and
/// role ids to record in the signature; the joined existentials
/// `[f, a, r, b]`.
pub struct NfOut {
    pub nf1: Vec<[u32; 2]>,
    pub nf2: Vec<[u32; 3]>,
    pub nf3: Vec<[u32; 3]>,
    pub nf4: Vec<[u32; 3]>,
    pub nf5: Vec<u32>,
    pub nf6: Vec<[u32; 2]>,
    pub nf7: Vec<[u32; 3]>,
    pub refl: Vec<u32>,
    pub roles: Vec<[u32; 3]>,
    pub fills: Vec<[u32; 3]>,
    pub res: Vec<u32>,
    pub cn: Vec<u32>,
    pub rn: Vec<u32>,
    pub sk: Vec<[u32; 4]>,
}

/// An empty output.
pub fn nf_out_new() -> NfOut {
    NfOut {
        nf1: Vec::new(),
        nf2: Vec::new(),
        nf3: Vec::new(),
        nf4: Vec::new(),
        nf5: Vec::new(),
        nf6: Vec::new(),
        nf7: Vec::new(),
        refl: Vec::new(),
        roles: Vec::new(),
        fills: Vec::new(),
        res: Vec::new(),
        cn: Vec::new(),
        rn: Vec::new(),
        sk: Vec::new(),
    }
}

/// `a` is a concept atom on a variable.
pub fn nf_cv(a: &NAtom) -> bool {
    a[0] == 0 && a[2] == 0
}

/// `a` is a role atom between two variables.
pub fn nf_rvv(a: &NAtom) -> bool {
    a[0] == 1 && a[2] == 0 && a[5] == 0
}

/// Every atom of `atoms[lo..hi]` is a concept atom on the variable `v`.
pub fn nf_all_cv(atoms: &[NAtom], lo: usize, hi: usize, v: u32) -> bool {
    let mut i = lo;
    while i < hi {
        let a = atoms[i];
        if !(a[0] == 0 && a[2] == 0 && a[3] == v) {
            return false;
        }
        i += 1;
    }
    true
}

/// The shape of the clause `atoms[b0..b1] → atoms[b1..h1]`, as `[tag, x, y,
/// z]`: 0 residual; 1 `→ x(v)`; 2 `→ x(v, v)`; 3 `x(v) →`; 4 `a1(v) ∧ … ∧
/// ak(v) →` (k ≥ 2); 5 `x(v) → y(v)`; 6 `x(v) ∧ y(v) → z(v)`; 7 `a1(v) ∧ … ∧
/// ak(v) → x(v)` (k ≥ 3); 8 `x(v, w) → y(v)`; 9 `x(v, w) ∧ y(w) → z(v)` (either
/// body order); 10 `y(v) → z(x(v))`; 11 `y(v) → z(v, x(v))`; 12 `x(v, w) →
/// y(v, w)`; 13 `x(u, v) ∧ y(v, w) → z(u, w)` (either body order); the
/// variables of each shape distinct as in the recogniser.
pub fn nf_classify(atoms: &[NAtom], b0: usize, b1: usize, h1: usize) -> [u32; 4] {
    let nb = b1 - b0;
    let nh = h1 - b1;
    if nh == 0 {
        if nb == 0 {
            return [0, 0, 0, 0];
        }
        let a = atoms[b0];
        if !nf_cv(&a) || !nf_all_cv(atoms, b0, b1, a[3]) {
            return [0, 0, 0, 0];
        }
        if nb == 1 {
            return [3, a[1], 0, 0];
        }
        return [4, 0, 0, 0];
    }
    if nh != 1 {
        return [0, 0, 0, 0];
    }
    let h = atoms[b1];
    if nb == 0 {
        if nf_cv(&h) {
            return [1, h[1], 0, 0];
        }
        if nf_rvv(&h) && h[3] == h[6] {
            return [2, h[1], 0, 0];
        }
        return [0, 0, 0, 0];
    }
    if h[0] == 0 {
        if h[2] == 0 {
            let x = h[3];
            if nf_all_cv(atoms, b0, b1, x) {
                if nb == 1 {
                    return [5, atoms[b0][1], h[1], 0];
                }
                if nb == 2 {
                    return [6, atoms[b0][1], atoms[b0 + 1][1], h[1]];
                }
                return [7, h[1], 0, 0];
            }
            if nb == 1 {
                let r = atoms[b0];
                if nf_rvv(&r) && r[3] == x && r[6] != x {
                    return [8, r[1], h[1], 0];
                }
                return [0, 0, 0, 0];
            }
            if nb == 2 {
                let p = atoms[b0];
                let q = atoms[b0 + 1];
                if nf_rvv(&p) && nf_cv(&q) && p[3] == x && p[6] != x && q[3] == p[6] {
                    return [9, p[1], q[1], h[1]];
                }
                if nf_cv(&p) && nf_rvv(&q) && q[3] == x && q[6] != x && p[3] == q[6] {
                    return [9, q[1], p[1], h[1]];
                }
            }
            return [0, 0, 0, 0];
        }
        if h[2] == 1 && nb == 1 {
            let a = atoms[b0];
            if nf_cv(&a) && a[3] == h[4] {
                return [10, h[3], a[1], h[1]];
            }
        }
        return [0, 0, 0, 0];
    }
    if h[0] == 1 && h[2] == 0 {
        let x = h[3];
        if h[5] == 1 {
            if nb == 1 {
                let a = atoms[b0];
                if nf_cv(&a) && a[3] == x && h[7] == x {
                    return [11, h[6], a[1], h[1]];
                }
            }
            return [0, 0, 0, 0];
        }
        if h[5] == 0 {
            let y = h[6];
            if nb == 1 {
                let r = atoms[b0];
                if nf_rvv(&r) && r[3] == x && r[6] == y && x != y {
                    return [12, r[1], h[1], 0];
                }
                return [0, 0, 0, 0];
            }
            if nb == 2 {
                let p = atoms[b0];
                let q = atoms[b0 + 1];
                if nf_rvv(&p) && nf_rvv(&q) {
                    let a0 = p[3];
                    let a1 = p[6];
                    let c0 = q[3];
                    let c1 = q[6];
                    if a0 != a1 && a1 != c1 && a0 != c1 && a1 == c0 && x == a0 && y == c1 {
                        return [13, p[1], q[1], h[1]];
                    }
                    if c0 != c1 && c1 != a1 && c0 != a1 && c1 == a0 && x == c0 && y == a1 {
                        return [13, q[1], p[1], h[1]];
                    }
                }
            }
        }
    }
    [0, 0, 0, 0]
}

/// The operands `a1 … ak` of a conjunction body `atoms[b0..b1]` (k ≥ 2),
/// ordered by [`NfAux::nf_sort`], as the NF2 chain `a1 ⊓ a2 ⊑ q2`, `q2 ⊓ a3
/// ⊑ q3`, …, `q(k-1) ⊓ ak ⊑ target`, where `qj` is the auxiliary concept of
/// the prefix `a1 … aj`.
pub fn nf_chain<A: NfAux>(
    atoms: &[NAtom],
    b0: usize,
    b1: usize,
    target: u32,
    out: &mut NfOut,
    aux: &mut A,
) {
    let mut buf: Vec<u32> = Vec::new();
    let mut i = b0;
    while i < b1 {
        buf.push(atoms[i][1]);
        i += 1;
    }
    aux.nf_sort(&mut buf);
    let k = buf.len();
    let mut acc = buf[0];
    let mut j = 1;
    while j + 1 < k {
        let sup = aux.nf_aux(&buf[0..j + 1]);
        let b = buf[j];
        out.nf2.push([acc, b, sup]);
        out.cn.push(acc);
        out.cn.push(b);
        out.cn.push(sup);
        acc = sup;
        j += 1;
    }
    let last = buf[k - 1];
    out.nf2.push([acc, last, target]);
    out.cn.push(acc);
    out.cn.push(last);
    out.cn.push(target);
}

/// Append the normal forms of clause `i` with shape `code` (from
/// [`nf_classify`]); a residual clause is recorded by its index.
pub fn nf_emit<A: NfAux>(
    atoms: &[NAtom],
    b0: usize,
    b1: usize,
    i: u32,
    code: [u32; 4],
    out: &mut NfOut,
    aux: &mut A,
) {
    let t = code[0];
    let x = code[1];
    let y = code[2];
    let z = code[3];
    if t == 1 {
        out.nf1.push([NF_TOP, x]);
        out.cn.push(x);
        out.cn.push(NF_TOP);
    } else if t == 2 {
        out.refl.push(x);
        out.rn.push(x);
    } else if t == 3 {
        out.nf5.push(x);
        out.cn.push(x);
    } else if t == 4 {
        nf_chain(atoms, b0, b1, NF_BOTTOM, out, aux);
    } else if t == 5 {
        out.nf1.push([x, y]);
        out.cn.push(x);
        out.cn.push(y);
    } else if t == 6 {
        out.nf2.push([x, y, z]);
        out.cn.push(x);
        out.cn.push(y);
        out.cn.push(z);
    } else if t == 7 {
        nf_chain(atoms, b0, b1, x, out, aux);
    } else if t == 8 {
        out.nf4.push([x, NF_TOP, y]);
        out.rn.push(x);
        out.cn.push(NF_TOP);
        out.cn.push(y);
    } else if t == 9 {
        out.nf4.push([x, y, z]);
        out.rn.push(x);
        out.cn.push(y);
        out.cn.push(z);
    } else if t == 10 {
        out.fills.push([x, y, z]);
        out.cn.push(y);
        out.cn.push(z);
    } else if t == 11 {
        out.roles.push([x, y, z]);
        out.cn.push(y);
        out.rn.push(z);
    } else if t == 12 {
        out.nf6.push([x, y]);
        out.rn.push(x);
        out.rn.push(y);
    } else if t == 13 {
        out.nf7.push([x, y, z]);
        out.rn.push(x);
        out.rn.push(y);
        out.rn.push(z);
    } else {
        out.res.push(i);
    }
}

/// `n` zeros.
pub fn nf_zeros(n: usize) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::new();
    while v.len() < n {
        v.push(0);
    }
    v
}

/// The role halves into the tables: `rs[f]` is 1 when `f` has a role half,
/// `ra[f]`, `rr[f]` its subject and role; `false` when `f` is out of range
/// or has two different role halves.
pub fn nf_pair_roles(roles: &[[u32; 3]], rs: &mut Vec<u32>, ra: &mut Vec<u32>, rr: &mut Vec<u32>) -> bool {
    let mut i = 0;
    while i < roles.len() {
        let h = roles[i];
        let f = h[0] as usize;
        if f >= rs.len() {
            return false;
        }
        if rs[f] == 0 {
            rs[f] = 1;
            ra[f] = h[1];
            rr[f] = h[2];
        } else if ra[f] != h[1] || rr[f] != h[2] {
            return false;
        }
        i += 1;
    }
    true
}

/// The filler halves into the tables `fs`, `fb`; `false` when a filler half
/// has no role half with the same subject, or `f` has two different filler
/// halves.
pub fn nf_pair_fills(
    fills: &[[u32; 3]],
    rs: &[u32],
    ra: &[u32],
    fs: &mut Vec<u32>,
    fb: &mut Vec<u32>,
) -> bool {
    let mut j = 0;
    while j < fills.len() {
        let h = fills[j];
        let f = h[0] as usize;
        if f >= rs.len() {
            return false;
        }
        if rs[f] == 0 || ra[f] != h[1] {
            return false;
        }
        if fs[f] == 0 {
            fs[f] = 1;
            fb[f] = h[2];
        } else if fb[f] != h[2] {
            return false;
        }
        j += 1;
    }
    true
}

/// One existential per function with a role half, in the order of the role
/// halves: `a ⊑ ∃r.b` with `b` the filler half or `⊤` (`a ⊑ ⊥` when `b` is
/// `⊥`).
pub fn nf_pair_emit(rs: &mut Vec<u32>, fs: &[u32], fb: &[u32], out: &mut NfOut) {
    let mut l = 0;
    while l < out.roles.len() {
        let h = out.roles[l];
        let f = h[0] as usize;
        if rs[f] == 1 {
            rs[f] = 2;
            let a = h[1];
            let r = h[2];
            let mut b = NF_TOP;
            if fs[f] == 1 {
                b = fb[f];
            }
            out.rn.push(r);
            out.cn.push(a);
            if b == NF_BOTTOM {
                out.nf5.push(a);
            } else {
                out.cn.push(b);
                out.nf3.push([a, r, b]);
            }
            out.sk.push([h[0], a, r, b]);
        }
        l += 1;
    }
}

/// Join the existential halves: for every function `f` (below `width`) with
/// a role half `[f, a, r]`, the axiom `a ⊑ ∃r.b` with `b` its filler half, or
/// `⊤` when it has none (`a ⊑ ⊥` when `b` is `⊥`). Returns `false` (decline)
/// when a function has two different role halves, two different filler
/// halves, a filler half without a role half, or halves with different
/// subjects: such a source is not one existential per function.
pub fn nf_pair(out: &mut NfOut, width: usize) -> bool {
    let mut rs = nf_zeros(width);
    let mut ra = nf_zeros(width);
    let mut rr = nf_zeros(width);
    if !nf_pair_roles(&out.roles, &mut rs, &mut ra, &mut rr) {
        return false;
    }
    let mut fs = nf_zeros(width);
    let mut fb = nf_zeros(width);
    if !nf_pair_fills(&out.fills, &rs, &ra, &mut fs, &mut fb) {
        return false;
    }
    nf_pair_emit(&mut rs, &fs, &fb, out);
    true
}

/// The normal forms of the clauses `cls` (see the module note); `false`
/// when [`nf_pair`] declines. Every function id is below `width`.
pub fn nf_all<A: NfAux>(
    atoms: &[NAtom],
    cls: &[[u32; 3]],
    width: usize,
    out: &mut NfOut,
    aux: &mut A,
) -> bool {
    let mut i = 0;
    while i < cls.len() {
        let c = cls[i];
        let b0 = c[0] as usize;
        let b1 = c[1] as usize;
        let h1 = c[2] as usize;
        let code = nf_classify(atoms, b0, b1, h1);
        nf_emit(atoms, b0, b1, i as u32, code, out, aux);
        i += 1;
    }
    nf_pair(out, width)
}

/// The published row of the subject `cid` (the readout of
/// `elcomplete::classify_inner_mode_dense`): every member of its label
/// `sups` other than `cid` itself and `⊤`, in label order, appended to `out`.
pub fn nf_row(sups: &[u32], cid: u32, out: &mut Vec<u32>) {
    let mut i = 0;
    while i < sups.len() {
        let d = sups[i];
        if d != cid && d != NF_TOP {
            out.push(d);
        }
        i += 1;
    }
}

/// The inconsistency flag: `⊥` is in the label of `⊤`.
pub fn nf_flag(top_label: &[u32]) -> bool {
    let mut i = 0;
    while i < top_label.len() {
        if top_label[i] == NF_BOTTOM {
            return true;
        }
        i += 1;
    }
    false
}
