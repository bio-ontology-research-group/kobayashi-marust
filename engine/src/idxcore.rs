//! The per-trigger rule lists of the bare EL route's index
//! (`elcomplete::build_idx`), in the Rust subset that Charon and Aeneas
//! translate to Lean (`lean-aeneas/IdxCore/`).
//!
//! The lists are built by stable counting sorts over items `[key, sort, a, b]`:
//! [`ix_offsets`] counts the items per key and turns the counts into offsets
//! (`off[k]` = number of items with key below `k`), [`ix_fill`] places every
//! item at the next free slot of its key, in input order. So the segment
//! `off[k]..off[k + 1]` of the output holds exactly the items with key `k`,
//! in input order. Sorting by `sort` first (one more pass, keyed by column 1)
//! makes every segment sorted by `sort`, which the NF2 label-side binary
//! search needs.
//!
//! Keep this file inside the translatable subset: no closures, no iterators,
//! plain `while` loops.

/// Where [`ix_fill`] writes a placed item: the output keeps column 2
/// (`Vec<u32>`), columns 2 and 3 (`Vec<[u32; 2]>`) or the whole item.
pub trait IxOut {
    fn ix_put(&mut self, p: usize, it: [u32; 4]);
}

impl IxOut for Vec<u32> {
    fn ix_put(&mut self, p: usize, it: [u32; 4]) {
        self[p] = it[2];
    }
}

impl IxOut for Vec<[u32; 2]> {
    fn ix_put(&mut self, p: usize, it: [u32; 4]) {
        self[p] = [it[2], it[3]];
    }
}

impl IxOut for Vec<[u32; 4]> {
    fn ix_put(&mut self, p: usize, it: [u32; 4]) {
        self[p] = it;
    }
}

/// `off[k]` (for `k ≤ width`) is the number of items whose column `col` is
/// below `k`. Every item's column `col` must be below `width`.
pub fn ix_offsets(items: &[[u32; 4]], col: usize, width: usize) -> Vec<u32> {
    let mut off: Vec<u32> = vec![0u32; width + 1];
    let mut i = 0;
    while i < items.len() {
        let k = items[i][col] as usize;
        off[k + 1] += 1;
        i += 1;
    }
    let mut k = 0;
    while k < width {
        off[k + 1] += off[k];
        k += 1;
    }
    off
}

/// Place every item at the next free slot of its key (column `col`), in
/// input order. `off` is `ix_offsets(items, col, off.len() - 1)`; `out` has
/// room for every item.
pub fn ix_fill<O: IxOut>(items: &[[u32; 4]], col: usize, off: &[u32], out: &mut O) {
    let width = off.len() - 1;
    let mut cur: Vec<u32> = vec![0u32; width];
    let mut k = 0;
    while k < width {
        cur[k] = off[k];
        k += 1;
    }
    let mut i = 0;
    while i < items.len() {
        let it = items[i];
        let key = it[col] as usize;
        let p = cur[key];
        out.ix_put(p as usize, it);
        cur[key] = p + 1;
        i += 1;
    }
}

/// The per-trigger NF2, NF3 and NF4 lists in one sorted table, keyed by
/// `3 * trigger + kind` (kind 0: NF2 `[partner, sup]`, sorted by partner;
/// kind 1: NF3 `[role, filler]`, in axiom order; kind 2: NF4 `[role, sup]`,
/// sorted by role), and the NF1 lists `[sup]` keyed by the subclass.
pub struct IxCore {
    pub off: Vec<u32>,
    pub pairs: Vec<[u32; 2]>,
    pub off1: Vec<u32>,
    pub sups: Vec<u32>,
    pub bottom: Vec<bool>,
    pub has_nf4: bool,
}

/// The table items of the normal forms: NF2 `a ⊓ b ⊑ c` under both
/// operands, NF3 `a ⊑ ∃r.f` under `a`, NF4 `∃r.f ⊑ e` under `f`. Every id
/// is below `width`, `3 * width` fits a `u32`.
pub fn ix_items(nf2: &[[u32; 3]], nf3: &[[u32; 3]], nf4: &[[u32; 3]]) -> Vec<[u32; 4]> {
    let mut items: Vec<[u32; 4]> = Vec::new();
    let mut i = 0;
    while i < nf2.len() {
        let a = nf2[i];
        items.push([3 * a[0], a[1], a[1], a[2]]);
        items.push([3 * a[1], a[0], a[0], a[2]]);
        i += 1;
    }
    let mut j = 0;
    while j < nf3.len() {
        let a = nf3[j];
        items.push([3 * a[0] + 1, 0, a[1], a[2]]);
        j += 1;
    }
    let mut l = 0;
    while l < nf4.len() {
        let a = nf4[l];
        items.push([3 * a[1] + 2, a[0], a[0], a[2]]);
        l += 1;
    }
    items
}

/// The NF1 items `a ⊑ b` under `a`.
pub fn ix_items1(nf1: &[[u32; 2]]) -> Vec<[u32; 4]> {
    let mut items: Vec<[u32; 4]> = Vec::new();
    let mut i = 0;
    while i < nf1.len() {
        let a = nf1[i];
        items.push([a[0], 0, a[1], 0]);
        i += 1;
    }
    items
}

/// `n` zero items (the output buffer of the first pass).
pub fn ix_zeros4(n: usize) -> Vec<[u32; 4]> {
    let mut v: Vec<[u32; 4]> = Vec::new();
    while v.len() < n {
        v.push([0u32; 4]);
    }
    v
}

/// `n` zero pairs (the output buffer of the second pass).
pub fn ix_zeros2(n: usize) -> Vec<[u32; 2]> {
    let mut v: Vec<[u32; 2]> = Vec::new();
    while v.len() < n {
        v.push([0u32; 2]);
    }
    v
}

/// Build the index. `nf2` holds `[a, b, c]` for `a ⊓ b ⊑ c`, `nf3`
/// `[a, r, f]` for `a ⊑ ∃r.f`, `nf4` `[r, f, e]` for `∃r.f ⊑ e`, `nf5` the
/// `a ⊑ ⊥`; every id is below `width`.
pub fn ix_build(
    nf1: &[[u32; 2]],
    nf2: &[[u32; 3]],
    nf3: &[[u32; 3]],
    nf4: &[[u32; 3]],
    nf5: &[u32],
    width: usize,
) -> IxCore {
    // NF2/NF3/NF4: by the sort column, then (stably) by the key
    let items = ix_items(nf2, nf3, nf4);
    let off_s = ix_offsets(&items, 1, width);
    let mut sorted: Vec<[u32; 4]> = ix_zeros4(items.len());
    ix_fill(&items, 1, &off_s, &mut sorted);
    let off = ix_offsets(&sorted, 0, 3 * width);
    let mut pairs: Vec<[u32; 2]> = ix_zeros2(sorted.len());
    ix_fill(&sorted, 0, &off, &mut pairs);
    // NF1
    let items1 = ix_items1(nf1);
    let off1 = ix_offsets(&items1, 0, width);
    let mut sups: Vec<u32> = vec![0u32; items1.len()];
    ix_fill(&items1, 0, &off1, &mut sups);
    // NF5
    let mut bottom: Vec<bool> = vec![false; width];
    let mut i = 0;
    while i < nf5.len() {
        bottom[nf5[i] as usize] = true;
        i += 1;
    }
    IxCore {
        off,
        pairs,
        off1,
        sups,
        bottom,
        has_nf4: nf4.len() > 0,
    }
}

/// The segment `off[k]..off[k + 1]` of `data`, empty for `k` beyond the table.
pub fn ix_seg2<'a>(off: &[u32], data: &'a [[u32; 2]], k: usize) -> &'a [[u32; 2]] {
    if k + 1 < off.len() {
        &data[off[k] as usize..off[k + 1] as usize]
    } else {
        &data[0..0]
    }
}

/// The NF1 conclusions of `d`.
pub fn ix_nf1_sups(ix: &IxCore, d: u32) -> &[u32] {
    let k = d as usize;
    if k < ix.bottom.len() {
        &ix.sups[ix.off1[k] as usize..ix.off1[k + 1] as usize]
    } else {
        &ix.sups[0..0]
    }
}

/// The NF2 candidates `[partner, sup]` of `d`, sorted by partner.
pub fn ix_nf2_cands(ix: &IxCore, d: u32) -> &[[u32; 2]] {
    let k = d as usize;
    if k < ix.bottom.len() {
        ix_seg2(&ix.off, &ix.pairs, 3 * k)
    } else {
        &ix.pairs[0..0]
    }
}

/// The NF3 edges `[role, filler]` of `d`.
pub fn ix_nf3_edges(ix: &IxCore, d: u32) -> &[[u32; 2]] {
    let k = d as usize;
    if k < ix.bottom.len() {
        ix_seg2(&ix.off, &ix.pairs, 3 * k + 1)
    } else {
        &ix.pairs[0..0]
    }
}

/// The NF4 axioms `[role, sup]` with filler `d`, sorted by role.
pub fn ix_nf4_axioms(ix: &IxCore, d: u32) -> &[[u32; 2]] {
    let k = d as usize;
    if k < ix.bottom.len() {
        ix_seg2(&ix.off, &ix.pairs, 3 * k + 2)
    } else {
        &ix.pairs[0..0]
    }
}

/// Whether `d ⊑ ⊥` is an axiom.
pub fn ix_nf5(ix: &IxCore, d: u32) -> bool {
    let k = d as usize;
    if k < ix.bottom.len() {
        ix.bottom[k]
    } else {
        false
    }
}

/// The NF7 chains `r1 ∘ r2 ⊑ t`, keyed by `r1`: the segment
/// `off[r1]..off[r1 + 1]` of `keys`/`sups` holds the `(r2, t)` of the chains
/// with first role `r1`, sorted by `r2`.
pub struct Ix7 {
    pub off: Vec<u32>,
    pub keys: Vec<u32>,
    pub sups: Vec<u32>,
    pub any: bool,
}

/// The NF7 items `[r1, r2, t, r2]` of the chains `[r1, r2, t]`.
pub fn ix7_items(nf7: &[[u32; 3]]) -> Vec<[u32; 4]> {
    let mut items: Vec<[u32; 4]> = Vec::new();
    let mut i = 0;
    while i < nf7.len() {
        let a = nf7[i];
        items.push([a[0], a[1], a[2], a[1]]);
        i += 1;
    }
    items
}

/// Split the placed pairs `[t, r2]` into the two columns.
pub fn ix7_split(pairs: &[[u32; 2]]) -> (Vec<u32>, Vec<u32>) {
    let mut sups: Vec<u32> = Vec::new();
    let mut keys: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < pairs.len() {
        let x = pairs[i];
        sups.push(x[0]);
        keys.push(x[1]);
        i += 1;
    }
    (sups, keys)
}

/// Build the NF7 table. Every id is below `width`.
pub fn ix7_build(nf7: &[[u32; 3]], width: usize) -> Ix7 {
    let items = ix7_items(nf7);
    let off_s = ix_offsets(&items, 1, width);
    let mut sorted: Vec<[u32; 4]> = ix_zeros4(items.len());
    ix_fill(&items, 1, &off_s, &mut sorted);
    let off = ix_offsets(&sorted, 0, width);
    let mut pairs: Vec<[u32; 2]> = ix_zeros2(sorted.len());
    ix_fill(&sorted, 0, &off, &mut pairs);
    let (sups, keys) = ix7_split(&pairs);
    Ix7 {
        off,
        keys,
        sups,
        any: nf7.len() > 0,
    }
}

/// The conclusions `t` of the chains `r1 ∘ r2 ⊑ t`.
pub fn ix7_sups(ix: &Ix7, r1: u32, r2: u32) -> &[u32] {
    let k = r1 as usize;
    if k < ix.off.len() - 1 {
        let end = ix.off[k + 1] as usize;
        let mut lo = ix.off[k] as usize;
        while lo < end && ix.keys[lo] < r2 {
            lo += 1;
        }
        let mut hi = lo;
        while hi < end && ix.keys[hi] == r2 {
            hi += 1;
        }
        &ix.sups[lo..hi]
    } else {
        &ix.sups[0..0]
    }
}
