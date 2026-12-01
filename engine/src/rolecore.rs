//! The role hierarchy of the bare EL route's index (`elcomplete::build_idx`):
//! the super-roles of every role and the reflexive-role list, in the Rust
//! subset that Charon and Aeneas translate to Lean (`lean-aeneas/FlatCore/
//! Role*.lean`; Charon compiles this file in `verify/flatcore-charon/`).
//!
//! The super-roles of `r` are `r` itself followed by the roles strictly
//! reachable from `r` in the graph of the NF6 axioms `r ⊑ s`: one row of the
//! proved search [`flat_reach_row`]. The rows of all ids below the width are
//! stored one after the other (`off[r]..off[r + 1]` of `data`).
//!
//! Keep this file inside the translatable subset: no closures, no iterators,
//! plain `while` loops.

use crate::flatcore::flat_reach_row;

/// The NF6 graph on `0..n`: `g[a]` lists `b` for every axiom `[a, b]`
/// (`a ⊑ b`), in axiom order. Every id must be below `n`.
pub fn rc_graph(nf6: &[[u32; 2]], n: usize) -> Vec<Vec<u32>> {
    let mut g: Vec<Vec<u32>> = Vec::new();
    while g.len() < n {
        g.push(Vec::new());
    }
    let mut i = 0;
    while i < nf6.len() {
        let a = nf6[i];
        g[a[0] as usize].push(a[1]);
        i += 1;
    }
    g
}

/// The super-roles of every id below `seen.len()`, as one table.
pub struct RoleClosure {
    pub off: Vec<usize>,
    pub data: Vec<u32>,
}

/// The rows `r, then every role strictly reachable from r` of the NF6 graph
/// `g`, for every `r < seen.len()`. `seen`, `stack` and `out` are work
/// buffers (any contents; `seen` has one entry per id).
pub fn rc_build(g: &Vec<Vec<u32>>, seen: &mut [u32], stack: &mut Vec<u32>, out: &mut Vec<u32>) -> RoleClosure {
    let n = seen.len();
    let mut off: Vec<usize> = Vec::new();
    off.push(0);
    let mut data: Vec<u32> = Vec::new();
    let mut gen = u32::MAX;
    let mut r = 0;
    while r < n {
        let (next, k) = flat_reach_row(g, r as u32, seen, gen, stack, out);
        gen = next;
        data.push(r as u32);
        let mut i = 0;
        while i < k {
            data.push(out[i]);
            i += 1;
        }
        off.push(data.len());
        r += 1;
    }
    RoleClosure { off, data }
}

/// The super-roles of `r` (empty beyond the table; `off` is never empty).
pub fn rc_supers(rc: &RoleClosure, r: u32) -> &[u32] {
    let k = r as usize;
    if k < rc.off.len() - 1 {
        &rc.data[rc.off[k]..rc.off[k + 1]]
    } else {
        &rc.data[0..0]
    }
}

/// The roles whose self-edges the completion seeds: every super-role of a
/// reflexive role (with repetitions).
pub fn rc_reflexive(rc: &RoleClosure, refl: &[u32]) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < refl.len() {
        let s = rc_supers(rc, refl[i]);
        let mut j = 0;
        while j < s.len() {
            v.push(s[j]);
            j += 1;
        }
        i += 1;
    }
    v
}
