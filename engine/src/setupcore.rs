//! The width and the context list of the bare EL route
//! (`elcomplete::classify_inner_mode_dense`), computed from the normal forms
//! of [`crate::nfcore::nf_all`] in the Rust subset that Charon and Aeneas
//! translate to Lean (`lean-aeneas/Join/Setup.lean`; Charon compiles this
//! file in `verify/setupcore-charon/`).
//!
//! [`sc_setup`] answers `(true, w, cs)` only when `w` and `cs` meet every
//! hypothesis of the joined theorem (`Join.RouteHyp`): every id of the
//! normal forms below `w`, the size bounds of the index, every NF3 filler a
//! context other than `⊥`, `⊤` a context. The contexts are the concept names
//! `cn` of `nf_all`, `⊤` and the NF3 fillers, each once, in that order.
//!
//! Keep this file inside the translatable subset: no closures, no iterators,
//! plain `while` loops.

/// `⊤` and `⊥` (as `nfcore::NF_TOP`, `nfcore::NF_BOTTOM`).
pub const SC_TOP: u32 = 0;
pub const SC_BOTTOM: u32 = 1;

/// The largest of `m` and every id of `a`.
pub fn sc_max1(a: &[u32], m: u32) -> u32 {
    let mut m = m;
    let mut i = 0;
    while i < a.len() {
        if a[i] > m {
            m = a[i];
        }
        i += 1;
    }
    m
}

/// The largest of `m` and every id of the rows `a`.
pub fn sc_max2(a: &[[u32; 2]], m: u32) -> u32 {
    let mut m = m;
    let mut i = 0;
    while i < a.len() {
        let r = a[i];
        if r[0] > m {
            m = r[0];
        }
        if r[1] > m {
            m = r[1];
        }
        i += 1;
    }
    m
}

/// The largest of `m` and every id of the rows `a`.
pub fn sc_max3(a: &[[u32; 3]], m: u32) -> u32 {
    let mut m = m;
    let mut i = 0;
    while i < a.len() {
        let r = a[i];
        if r[0] > m {
            m = r[0];
        }
        if r[1] > m {
            m = r[1];
        }
        if r[2] > m {
            m = r[2];
        }
        i += 1;
    }
    m
}

/// Append `x` to `cs` unless `seen[x]` is set; then set it. `x < seen.len()`.
pub fn sc_add(cs: &mut Vec<u32>, seen: &mut [u32], x: u32) {
    let i = x as usize;
    if seen[i] == 0 {
        seen[i] = 1;
        cs.push(x);
    }
}

/// [`sc_add`] for every id of `a`.
pub fn sc_add_all(cs: &mut Vec<u32>, seen: &mut [u32], a: &[u32]) {
    let mut i = 0;
    while i < a.len() {
        sc_add(cs, seen, a[i]);
        i += 1;
    }
}

/// [`sc_add`] for the filler of every NF3 row of `a`; `false` (and stop)
/// at a `⊥` filler.
pub fn sc_add_fillers(cs: &mut Vec<u32>, seen: &mut [u32], a: &[[u32; 3]]) -> bool {
    let mut i = 0;
    while i < a.len() {
        let f = a[i][2];
        if f == SC_BOTTOM {
            return false;
        }
        sc_add(cs, seen, f);
        i += 1;
    }
    true
}

/// `n` zeros.
pub fn sc_zeros(n: usize) -> Vec<u32> {
    let mut v: Vec<u32> = Vec::new();
    while v.len() < n {
        v.push(0);
    }
    v
}

/// The table width (the largest of `n`, 2 and every id plus one) and the
/// size bounds of the index; `(false, 0)` when a bound fails.
#[allow(clippy::too_many_arguments)]
pub fn sc_width(
    nf1: &[[u32; 2]],
    nf2: &[[u32; 3]],
    nf3: &[[u32; 3]],
    nf4: &[[u32; 3]],
    nf5: &[u32],
    nf6: &[[u32; 2]],
    nf7: &[[u32; 3]],
    refl: &[u32],
    cn: &[u32],
    n: usize,
) -> (bool, usize) {
    let mut m = sc_max2(nf1, 1);
    m = sc_max3(nf2, m);
    m = sc_max3(nf3, m);
    m = sc_max3(nf4, m);
    m = sc_max1(nf5, m);
    m = sc_max2(nf6, m);
    m = sc_max3(nf7, m);
    m = sc_max1(refl, m);
    m = sc_max1(cn, m);
    // 3 w + 3 within u32 (the keys of the index): w <= (u32::MAX - 3) / 3
    let lim: usize = 1_431_655_764;
    if m as usize >= lim {
        return (false, 0);
    }
    let mut w = m as usize + 1;
    if n > w {
        w = n;
    }
    if w > lim {
        return (false, 0);
    }
    // the entry counts of the index
    let h: usize = 2_147_483_647; // u32::MAX / 2
    if nf1.len() > h || nf2.len() > h || nf3.len() > h - nf2.len() || nf4.len() > h - nf2.len() - nf3.len() {
        return (false, 0);
    }
    if nf7.len() > h {
        return (false, 0);
    }
    // the role closure's table and lists
    if w > (usize::MAX - 1) / w || nf6.len() >= usize::MAX - w || refl.len() > usize::MAX / w {
        return (false, 0);
    }
    (true, w)
}

/// The width and the context list of the route: `(true, w, cs)` with
/// `cs` = the ids of `cn`, `⊤`, the NF3 fillers, each once; `false` when a
/// bound of [`sc_width`] fails or an NF3 filler is `⊥`.
#[allow(clippy::too_many_arguments)]
pub fn sc_setup(
    nf1: &[[u32; 2]],
    nf2: &[[u32; 3]],
    nf3: &[[u32; 3]],
    nf4: &[[u32; 3]],
    nf5: &[u32],
    nf6: &[[u32; 2]],
    nf7: &[[u32; 3]],
    refl: &[u32],
    cn: &[u32],
    n: usize,
) -> (bool, usize, Vec<u32>) {
    let (ok, w) = sc_width(nf1, nf2, nf3, nf4, nf5, nf6, nf7, refl, cn, n);
    let mut cs: Vec<u32> = Vec::new();
    if !ok {
        return (false, 0, cs);
    }
    let mut seen = sc_zeros(w);
    sc_add_all(&mut cs, &mut seen, cn);
    sc_add(&mut cs, &mut seen, SC_TOP);
    let ok = sc_add_fillers(&mut cs, &mut seen, nf3);
    (ok, w, cs)
}
