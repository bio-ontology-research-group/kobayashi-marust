//! The proved state of the engine in a file, for systems without `fork`.
//!
//! A model run changes the engine beyond repair: it makes choices and derives
//! what follows from them. Where the process can be forked, the run happens in
//! a copy and the proved state stays untouched (`search::in_copy`). Elsewhere
//! the state is written to a file before the run, the run happens in place,
//! and the state is read back afterwards whatever the run did
//! (`search::Engine::trial`).
//!
//! What is read back is the state that was written, value for value. Every
//! type lists all its fields in [`Snap::put`] and builds itself from all of
//! them in [`Snap::get`] (a struct pattern and a struct literal without `..`),
//! so a field added later cannot be forgotten: the code does not compile
//! until it is written and read. Hash tables come back with the same entries;
//! their inner order is not kept, as it is not kept from one start of the
//! program to the next either.
//!
//! A file that cannot be written or read in full is an error, and the method
//! then gives no answer.

use super::store::{Arena, AtomSet, Bits};
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasher, Hash};
use std::io::{BufReader, BufWriter, Read, Write};
use std::path::Path;
use std::rc::Rc;
use thin_vec::ThinVec;

const BUFFER: usize = 1 << 20;
/// Last word of a complete file.
const COMPLETE: u64 = 0x4b4d_5f53_5441_5445;

pub struct Out {
    file: BufWriter<std::fs::File>,
    error: Option<std::io::Error>,
}
impl Out {
    pub fn create(path: &Path) -> std::io::Result<Out> {
        Ok(Out { file: BufWriter::with_capacity(BUFFER, std::fs::File::create(path)?), error: None })
    }
    #[inline]
    fn bytes(&mut self, bytes: &[u8]) {
        if self.error.is_none() {
            self.error = self.file.write_all(bytes).err();
        }
    }
    #[inline]
    pub fn u32(&mut self, x: u32) {
        self.bytes(&x.to_le_bytes());
    }
    #[inline]
    pub fn u64(&mut self, x: u64) {
        self.bytes(&x.to_le_bytes());
    }
    /// Ends the file; `Err` if any part of it was not written.
    pub fn finish(mut self) -> std::io::Result<()> {
        self.u64(COMPLETE);
        if let Some(error) = self.error {
            return Err(error);
        }
        self.file.flush()
    }
}

pub struct In {
    file: BufReader<std::fs::File>,
    /// Bytes not read yet: no length in the file may promise more.
    left: u64,
}
impl In {
    pub fn open(path: &Path) -> std::io::Result<In> {
        let file = std::fs::File::open(path)?;
        let left = file.metadata()?.len();
        Ok(In { file: BufReader::with_capacity(BUFFER, file), left })
    }
    #[inline]
    fn bytes<const N: usize>(&mut self) -> Option<[u8; N]> {
        let mut b = [0; N];
        self.left = self.left.checked_sub(N as u64)?;
        self.file.read_exact(&mut b).ok()?;
        Some(b)
    }
    #[inline]
    pub fn u32(&mut self) -> Option<u32> {
        self.bytes().map(u32::from_le_bytes)
    }
    #[inline]
    pub fn u64(&mut self) -> Option<u64> {
        self.bytes().map(u64::from_le_bytes)
    }
    /// A number of items that follow, each of at least `least` bytes.
    fn len(&mut self, least: u64) -> Option<usize> {
        let n = self.u64()?;
        (n.checked_mul(least.max(1))? <= self.left).then_some(n as usize)
    }
    /// `Some` if the file ends here, with its end mark.
    pub fn finish(mut self) -> Option<()> {
        (self.u64()? == COMPLETE && self.left == 0).then_some(())
    }
}

/// Do the two files hold the same bytes?
pub fn same_files(a: &Path, b: &Path) -> std::io::Result<bool> {
    let (mut a, mut b) = (std::fs::File::open(a)?, std::fs::File::open(b)?);
    if a.metadata()?.len() != b.metadata()?.len() {
        return Ok(false);
    }
    let (mut x, mut y) = (vec![0; BUFFER], vec![0; BUFFER]);
    loop {
        let n = a.read(&mut x)?;
        if n == 0 {
            return Ok(true);
        }
        b.read_exact(&mut y[..n])?;
        if x[..n] != y[..n] {
            return Ok(false);
        }
    }
}

pub trait Snap: Sized {
    /// Bytes every value takes at least (to tell a damaged length from a real one).
    const LEAST: u64;
    fn put(&self, w: &mut Out);
    fn get(r: &mut In) -> Option<Self>;
}

impl Snap for u32 {
    const LEAST: u64 = 4;
    #[inline]
    fn put(&self, w: &mut Out) {
        w.u32(*self);
    }
    #[inline]
    fn get(r: &mut In) -> Option<Self> {
        r.u32()
    }
}
impl Snap for u64 {
    const LEAST: u64 = 8;
    #[inline]
    fn put(&self, w: &mut Out) {
        w.u64(*self);
    }
    #[inline]
    fn get(r: &mut In) -> Option<Self> {
        r.u64()
    }
}
impl Snap for usize {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        w.u64(*self as u64);
    }
    fn get(r: &mut In) -> Option<Self> {
        usize::try_from(r.u64()?).ok()
    }
}
impl Snap for bool {
    const LEAST: u64 = 1;
    #[inline]
    fn put(&self, w: &mut Out) {
        w.bytes(&[*self as u8]);
    }
    #[inline]
    fn get(r: &mut In) -> Option<Self> {
        match r.bytes::<1>()? {
            [0] => Some(false),
            [1] => Some(true),
            _ => None,
        }
    }
}
impl Snap for String {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        w.u64(self.len() as u64);
        w.bytes(self.as_bytes());
    }
    fn get(r: &mut In) -> Option<Self> {
        let n = r.len(1)?;
        let mut v = vec![0; n];
        r.left = r.left.checked_sub(n as u64)?;
        r.file.read_exact(&mut v).ok()?;
        String::from_utf8(v).ok()
    }
}
impl<A: Snap, B: Snap> Snap for (A, B) {
    const LEAST: u64 = A::LEAST + B::LEAST;
    #[inline]
    fn put(&self, w: &mut Out) {
        self.0.put(w);
        self.1.put(w);
    }
    #[inline]
    fn get(r: &mut In) -> Option<Self> {
        Some((A::get(r)?, B::get(r)?))
    }
}
impl<A: Snap, B: Snap, C: Snap> Snap for (A, B, C) {
    const LEAST: u64 = A::LEAST + B::LEAST + C::LEAST;
    #[inline]
    fn put(&self, w: &mut Out) {
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
    }
    #[inline]
    fn get(r: &mut In) -> Option<Self> {
        Some((A::get(r)?, B::get(r)?, C::get(r)?))
    }
}
impl<A: Snap, B: Snap, C: Snap, D: Snap> Snap for (A, B, C, D) {
    const LEAST: u64 = A::LEAST + B::LEAST + C::LEAST + D::LEAST;
    fn put(&self, w: &mut Out) {
        self.0.put(w);
        self.1.put(w);
        self.2.put(w);
        self.3.put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        Some((A::get(r)?, B::get(r)?, C::get(r)?, D::get(r)?))
    }
}
impl<T: Snap> Snap for Option<T> {
    const LEAST: u64 = 1;
    fn put(&self, w: &mut Out) {
        self.is_some().put(w);
        if let Some(t) = self {
            t.put(w);
        }
    }
    fn get(r: &mut In) -> Option<Self> {
        Some(if bool::get(r)? { Some(T::get(r)?) } else { None })
    }
}

/// The items of a sequence, after their number.
fn put_all<'a, T: Snap + 'a>(w: &mut Out, len: usize, items: impl Iterator<Item = &'a T>) {
    w.u64(len as u64);
    let mut written = 0;
    for t in items {
        t.put(w);
        written += 1;
    }
    if written != len && w.error.is_none() {
        w.error = Some(std::io::Error::other("a sequence of another length than it says"));
    }
}
/// Calls `add` for each item of a sequence; returns their number.
fn get_all<T: Snap>(r: &mut In, mut add: impl FnMut(usize, T) -> Option<()>) -> Option<usize> {
    let n = r.len(T::LEAST)?;
    for _ in 0..n {
        add(n, T::get(r)?)?;
    }
    Some(n)
}

impl<T: Snap> Snap for Vec<T> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        put_all(w, self.len(), self.iter());
    }
    fn get(r: &mut In) -> Option<Self> {
        let mut v = Vec::new();
        get_all(r, |n, t| {
            if v.capacity() == 0 {
                v.reserve_exact(n);
            }
            v.push(t);
            Some(())
        })?;
        Some(v)
    }
}
impl<T: Snap> Snap for ThinVec<T> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        put_all(w, self.len(), self.iter());
    }
    fn get(r: &mut In) -> Option<Self> {
        let mut v = ThinVec::new();
        get_all(r, |n, t| {
            if v.capacity() == 0 {
                v.reserve_exact(n);
            }
            v.push(t);
            Some(())
        })?;
        Some(v)
    }
}
impl<T: Snap> Snap for VecDeque<T> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        put_all(w, self.len(), self.iter());
    }
    fn get(r: &mut In) -> Option<Self> {
        Vec::get(r).map(VecDeque::from)
    }
}
impl Snap for Rc<[u32]> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        put_all(w, self.len(), self.iter());
    }
    fn get(r: &mut In) -> Option<Self> {
        Vec::<u32>::get(r).map(Rc::from)
    }
}
/// A table is written in the order of its keys, so that the same state gives
/// the same file whatever the inner order of its tables is.
impl<K: Snap + Eq + Hash + Ord, V: Snap, S: BuildHasher + Default> Snap for HashMap<K, V, S> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let mut entries: Vec<(&K, &V)> = self.iter().collect();
        entries.sort_unstable_by(|a, b| a.0.cmp(b.0));
        w.u64(entries.len() as u64);
        for (k, v) in entries {
            k.put(w);
            v.put(w);
        }
    }
    fn get(r: &mut In) -> Option<Self> {
        let mut m = HashMap::default();
        get_all(r, |n, (k, v): (K, V)| {
            if m.capacity() == 0 {
                m.reserve(n);
            }
            // A key twice is not a table that was written.
            m.insert(k, v).is_none().then_some(())
        })?;
        Some(m)
    }
}
impl<K: Snap + Eq + Hash + Ord, S: BuildHasher + Default> Snap for HashSet<K, S> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let mut keys: Vec<&K> = self.iter().collect();
        keys.sort_unstable();
        put_all(w, keys.len(), keys.into_iter());
    }
    fn get(r: &mut In) -> Option<Self> {
        let mut s = HashSet::default();
        get_all(r, |n, k: K| {
            if s.capacity() == 0 {
                s.reserve(n);
            }
            s.insert(k).then_some(())
        })?;
        Some(s)
    }
}

impl Snap for Bits {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        let Bits(words) = self;
        words.put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        Some(Bits(Vec::get(r)?))
    }
}
impl Snap for AtomSet {
    const LEAST: u64 = 12;
    fn put(&self, w: &mut Out) {
        let (slots, len) = self.parts();
        slots.put(w);
        len.put(w);
    }
    fn get(r: &mut In) -> Option<Self> {
        let (slots, len) = (ThinVec::<u32>::get(r)?, u32::get(r)?);
        AtomSet::from_parts(slots, len)
    }
}
impl<T: Snap> Snap for Arena<T> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        put_all(w, self.len(), (0..self.len() as u32).map(|i| &self[i]));
    }
    fn get(r: &mut In) -> Option<Self> {
        let mut a = Arena::new();
        get_all(r, |_, t| {
            a.push(t);
            Some(())
        })?;
        Some(a)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fxhash::{FxHashMap, FxHashSet};

    fn path(name: &str) -> std::path::PathBuf {
        std::env::temp_dir().join(format!("km-snapshot-test-{}-{name}", std::process::id()))
    }
    type All = (
        Vec<(u32, u64, bool)>,
        ThinVec<u32>,
        VecDeque<usize>,
        (FxHashMap<(u32, u32), Vec<u32>>, FxHashSet<u64>, Option<String>, Option<(u32, u64)>),
    );
    fn value() -> (All, AtomSet, Bits, Arena<Rc<[u32]>>) {
        let mut map = FxHashMap::default();
        let mut set = FxHashSet::default();
        let (mut atoms, mut bits, mut arena) = (AtomSet::default(), Bits::new(9000), Arena::new());
        for i in 0..7000u32 {
            map.insert((i, i * 3), vec![i; (i % 5) as usize]);
            set.insert(u64::from(i) << 33);
            atoms.insert(i.wrapping_mul(7919) % 9000);
            bits.insert(i.wrapping_mul(31) % 9000);
            arena.push(Rc::from(vec![i, i + 1]));
        }
        let list = (0..100).map(|i| (i, u64::MAX - u64::from(i), i % 3 == 0)).collect();
        let all = (list, ThinVec::from(vec![4, 5, 6]), VecDeque::from(vec![7usize, 8]), (map, set, Some("é".into()), None));
        (all, atoms, bits, arena)
    }

    #[test]
    fn what_is_read_is_what_was_written() {
        let file = path("whole");
        let (all, atoms, bits, arena) = value();
        let mut w = Out::create(&file).unwrap();
        all.put(&mut w);
        atoms.put(&mut w);
        bits.put(&mut w);
        arena.put(&mut w);
        w.finish().unwrap();
        let mut r = In::open(&file).unwrap();
        let back = All::get(&mut r).unwrap();
        assert!(back == all);
        let (atoms2, bits2, arena2) = (AtomSet::get(&mut r).unwrap(), Bits::get(&mut r).unwrap(), Arena::<Rc<[u32]>>::get(&mut r).unwrap());
        r.finish().unwrap();
        // The same slots, so the same order of iteration.
        assert_eq!(atoms.iter().collect::<Vec<_>>(), atoms2.iter().collect::<Vec<_>>());
        assert_eq!(atoms.len(), atoms2.len());
        assert_eq!(bits.0, bits2.0);
        assert!(arena.len() == arena2.len() && (0..arena.len() as u32).all(|i| arena[i] == arena2[i]));
        let _ = std::fs::remove_file(&file);
    }

    /// Every cut of the file, and every single damaged byte that changes a
    /// length or the end mark, is noticed; nothing is returned as a state.
    #[test]
    fn a_cut_or_longer_file_is_refused() {
        let file = path("cut");
        let (all, ..) = value();
        let mut w = Out::create(&file).unwrap();
        all.put(&mut w);
        w.finish().unwrap();
        let whole = std::fs::read(&file).unwrap();
        let read = |bytes: &[u8]| {
            std::fs::write(&file, bytes).unwrap();
            let mut r = In::open(&file).unwrap();
            All::get(&mut r).and_then(|v| r.finish().map(|_| v))
        };
        assert!(read(&whole).is_some());
        for cut in [0, 1, 7, 8, 9, whole.len() / 2, whole.len() - 9, whole.len() - 8, whole.len() - 1] {
            assert!(read(&whole[..cut]).is_none(), "cut at {cut}");
        }
        let mut longer = whole.clone();
        longer.push(0);
        assert!(read(&longer).is_none());
        // The first length, made larger than the file can hold.
        let mut damaged = whole.clone();
        damaged[6] = 1;
        assert!(read(&damaged).is_none());
        let _ = std::fs::remove_file(&file);
    }
}
