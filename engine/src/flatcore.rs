//! The graph searches of the flat direct route (`orchestrate/flat_nf1.rs`)
//! and of the streamed taxonomy readout (`orchestrate/mod.rs`), in the Rust
//! subset that Charon and Aeneas translate to Lean.
//!
//! * [`flat_reach_row`]: the classes strictly reachable from a source, minus
//!   the source (one published row of a reachability graph).
//! * [`flat_common_reach`]: whether two classes have a common class reachable
//!   from both (the disjointness screen, run on the reversed graph).
//!
//! The Lean proof (`lean-aeneas/FlatCore/`) is about the Aeneas translation
//! of THIS file and assumes only the contract of [`FlatGraph`]; the impl on
//! `Vec<Vec<u32>>` is the trusted part (one line). Keep this file inside the
//! translatable subset: no closures, no iterators, no `Vec::pop`, plain
//! `while` loops. `verify/elcore-charon/` compiles this same file for Charon.

/// A directed graph on `0..n`. Contract: `succ(v)` lists the successors of
/// `v`; for `v < n` each listed successor is below `n`, where `n` is the
/// length of the mark table passed to the searches.
pub trait FlatGraph {
    fn succ(&self, v: u32) -> &[u32];
}

impl FlatGraph for Vec<Vec<u32>> {
    #[inline]
    fn succ(&self, v: u32) -> &[u32] {
        &self[v as usize]
    }
}

/// Write `x` at position `i` of a reused buffer (`i <= buf.len()`).
#[inline]
pub fn flat_buf_put(buf: &mut Vec<u32>, i: usize, x: u32) {
    if i < buf.len() {
        buf[i] = x;
    } else {
        buf.push(x);
    }
}

/// The next search generation: every mark is at most `gen` before, every
/// mark is below the returned generation after (marks are cleared when the
/// counter would wrap).
pub fn flat_next_gen(seen: &mut [u32], gen: u32) -> u32 {
    if gen == u32::MAX {
        let mut i = 0;
        while i < seen.len() {
            seen[i] = 0;
            i += 1;
        }
        1
    } else {
        gen + 1
    }
}

/// Push the successors of `v` on the stack buffer at depth `sp`; returns the
/// new depth.
pub fn flat_push_succ<G: FlatGraph>(g: &G, v: u32, stack: &mut Vec<u32>, sp: usize) -> usize {
    let s = g.succ(v);
    let mut i = 0;
    let mut sp = sp;
    while i < s.len() {
        flat_buf_put(stack, sp, s[i]);
        sp += 1;
        i += 1;
    }
    sp
}

/// Depth-first search from `source` with marks `seen[v] == gen`: mark the
/// source, push its successors, pop, skip marked, mark, record, push.
/// Returns the number `k` of recorded classes, `out[..k]`.
pub fn flat_search<G: FlatGraph>(
    g: &G,
    source: u32,
    seen: &mut [u32],
    gen: u32,
    stack: &mut Vec<u32>,
    out: &mut Vec<u32>,
) -> usize {
    seen[source as usize] = gen;
    let mut sp = flat_push_succ(g, source, stack, 0);
    let mut k = 0;
    while sp > 0 {
        sp -= 1;
        let v = stack[sp];
        if seen[v as usize] != gen {
            seen[v as usize] = gen;
            flat_buf_put(out, k, v);
            k += 1;
            sp = flat_push_succ(g, v, stack, sp);
        }
    }
    k
}

/// One row: advance the generation, search. Requires every mark to be at
/// most `gen`; returns the new generation (every mark at most it again) and
/// `k` with `out[..k]` the classes strictly reachable from `source` other
/// than `source`, each once (unsorted).
pub fn flat_reach_row<G: FlatGraph>(
    g: &G,
    source: u32,
    seen: &mut [u32],
    gen: u32,
    stack: &mut Vec<u32>,
    out: &mut Vec<u32>,
) -> (u32, usize) {
    let gen = flat_next_gen(seen, gen);
    let k = flat_search(g, source, seen, gen, stack, out);
    (gen, k)
}

/// Whether some class is reachable (in zero or more steps) from both `a` and
/// `b`. Two mark tables of the same length, with their generations.
/// Returns the two new generations and the answer.
pub fn flat_common_reach<G: FlatGraph>(
    g: &G,
    a: u32,
    b: u32,
    seen_a: &mut [u32],
    gen_a: u32,
    seen_b: &mut [u32],
    gen_b: u32,
    stack: &mut Vec<u32>,
    out: &mut Vec<u32>,
) -> (u32, u32, bool) {
    let (ga, _) = flat_reach_row(g, a, seen_a, gen_a, stack, out);
    let (gb, kb) = flat_reach_row(g, b, seen_b, gen_b, stack, out);
    if seen_a[b as usize] == ga {
        return (ga, gb, true);
    }
    let mut i = 0;
    while i < kb {
        if seen_a[out[i] as usize] == ga {
            return (ga, gb, true);
        }
        i += 1;
    }
    (ga, gb, false)
}
