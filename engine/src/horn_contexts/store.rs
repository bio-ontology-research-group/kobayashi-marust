//! Containers of the Horn-context engine: a chunked arena (millions of nodes,
//! no copying on growth), a small open-addressing atom set and a bit set.

use thin_vec::ThinVec;

const CHUNK: usize = 1 << 12;

pub struct Arena<T> {
    chunks: Vec<Vec<T>>,
    len: usize,
}
impl<T> Arena<T> {
    pub fn new() -> Self {
        Arena { chunks: Vec::new(), len: 0 }
    }
    pub fn len(&self) -> usize {
        self.len
    }
    pub fn push(&mut self, t: T) -> u32 {
        if self.len % CHUNK == 0 {
            self.chunks.push(Vec::with_capacity(CHUNK));
        }
        self.chunks.last_mut().unwrap().push(t);
        self.len += 1;
        self.len as u32 - 1
    }
}
impl<T> std::ops::Index<u32> for Arena<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: u32) -> &T {
        &self.chunks[i as usize / CHUNK][i as usize % CHUNK]
    }
}
impl<T> std::ops::IndexMut<u32> for Arena<T> {
    #[inline]
    fn index_mut(&mut self, i: u32) -> &mut T {
        &mut self.chunks[i as usize / CHUNK][i as usize % CHUNK]
    }
}

/// Set of atoms; 0 marks a free slot, atom `a` is stored as `a + 1`.
#[derive(Clone, Default)]
pub struct AtomSet {
    slots: ThinVec<u32>,
    len: u32,
}
impl AtomSet {
    #[inline]
    fn slot(a: u32, mask: usize) -> usize {
        (a.wrapping_mul(2_654_435_761) >> 7) as usize & mask
    }
    pub fn len(&self) -> usize {
        self.len as usize
    }
    #[inline]
    pub fn has(&self, a: u32) -> bool {
        if self.slots.is_empty() {
            return false;
        }
        let mask = self.slots.len() - 1;
        let mut i = Self::slot(a, mask);
        loop {
            match self.slots[i] {
                0 => return false,
                v if v == a + 1 => return true,
                _ => i = (i + 1) & mask,
            }
        }
    }
    #[inline]
    pub fn insert(&mut self, a: u32) -> bool {
        if self.has(a) {
            return false;
        }
        if (self.len as usize + 1) * 4 > self.slots.len() * 3 {
            let old = std::mem::take(&mut self.slots);
            let size = (old.len() * 2).max(4);
            self.slots = ThinVec::with_capacity(size);
            self.slots.resize(size, 0);
            for v in old {
                if v != 0 {
                    self.place(v - 1);
                }
            }
        }
        self.place(a);
        self.len += 1;
        true
    }
    #[inline]
    fn place(&mut self, a: u32) {
        let mask = self.slots.len() - 1;
        let mut i = Self::slot(a, mask);
        while self.slots[i] != 0 {
            i = (i + 1) & mask;
        }
        self.slots[i] = a + 1;
    }
    pub fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        self.slots.iter().filter(|v| **v != 0).map(|v| v - 1)
    }
    /// The slots as they are, and the number of atoms (`snapshot`).
    pub(super) fn parts(&self) -> (&ThinVec<u32>, u32) {
        let AtomSet { slots, len } = self;
        (slots, *len)
    }
    /// A set with these slots, if they are the slots of a set: a power of
    /// two of them, `len` in use and room left as `insert` keeps it.
    pub(super) fn from_parts(slots: ThinVec<u32>, len: u32) -> Option<AtomSet> {
        let used = slots.iter().filter(|v| **v != 0).count();
        let sized = slots.is_empty() || (slots.len().is_power_of_two() && slots.len() >= 4);
        (sized && used == len as usize && used * 4 <= slots.len() * 3).then_some(AtomSet { slots, len })
    }
}

#[derive(Clone, Default)]
pub struct Bits(pub Vec<u64>);
impl Bits {
    pub fn new(atoms: usize) -> Self {
        Bits(vec![0; atoms.div_ceil(64)])
    }
    #[inline]
    pub fn has(&self, a: u32) -> bool {
        self.0[a as usize / 64] >> (a % 64) & 1 != 0
    }
    #[inline]
    pub fn insert(&mut self, a: u32) -> bool {
        let (w, m) = (&mut self.0[a as usize / 64], 1u64 << (a % 64));
        let new = *w & m == 0;
        *w |= m;
        new
    }
    pub fn count(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }
    pub fn iter(&self) -> impl Iterator<Item = u32> + '_ {
        self.0.iter().enumerate().flat_map(|(i, w)| ones(i, *w))
    }
    /// Atoms in both sets.
    pub fn common<'a>(&'a self, other: &'a Bits) -> impl Iterator<Item = u32> + 'a {
        self.0.iter().zip(&other.0).enumerate().flat_map(|(i, (a, b))| ones(i, a & b))
    }
}
fn ones(i: usize, mut w: u64) -> impl Iterator<Item = u32> {
    std::iter::from_fn(move || {
        (w != 0).then(|| {
            let b = w.trailing_zeros();
            w &= w - 1;
            i as u32 * 64 + b
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn sets_hold_what_was_put_in() {
        let (mut s, mut b, mut a) = (AtomSet::default(), Bits::new(5000), Arena::new());
        let want: std::collections::BTreeSet<u32> = (0..3000u32).map(|i| i.wrapping_mul(7919) % 5000).collect();
        for i in 0..3000u32 {
            let x = i.wrapping_mul(7919) % 5000;
            assert_eq!(s.insert(x), b.insert(x));
        }
        assert_eq!(s.iter().collect::<std::collections::BTreeSet<_>>(), want);
        assert_eq!(b.iter().collect::<std::collections::BTreeSet<_>>(), want);
        assert_eq!((s.len(), b.count()), (want.len(), want.len()));
        assert!((0..5000).all(|x| s.has(x) == want.contains(&x) && b.has(x) == want.contains(&x)));
        for i in 0..10_000u32 {
            assert_eq!(a.push(i), i);
        }
        assert!((0..10_000).all(|i| a[i] == i) && a.len() == 10_000);
    }
}
