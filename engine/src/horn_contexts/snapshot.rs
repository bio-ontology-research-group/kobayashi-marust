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
//!
//! # The file is not trusted
//!
//! The file is the only copy of the proved state while a model run is made,
//! and it can be as large as the memory of the process. Nothing in it is
//! believed on its own word:
//!
//! * The file is made anew for every state ([`Out::create`]): under a name
//!   with a random part, only if no file of that name exists, readable and
//!   writable by this user alone. On Unix the name is removed at once, on
//!   Windows no other program may open the file and the system deletes it
//!   when this process ends, however it ends. The state is read back through
//!   the handle it was written with, never by name, so that no other file can
//!   take its place.
//! * The writer keeps in memory ([`Saved`]) the length of the file, a random
//!   key made for this one file, and one keyed check sum (SipHash, the
//!   standard library's keyed hash) for every block of [`BLOCK`] bytes, which
//!   also covers the number of the block. The reader compares the length
//!   first and the sum of every block before a single byte of that block is
//!   used. Neither the key nor the sums are ever written anywhere.
//!
//! A file with a changed, missing, added, moved or foreign byte is therefore
//! refused, except with a chance of 1 in 2^64 for each changed block; the
//! method then ends without an answer, and the ordinary route gives it.

use super::store::{Arena, AtomSet, Bits};
use std::collections::hash_map::RandomState;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs::File;
use std::hash::{BuildHasher, Hash, Hasher};
use std::io::{Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use thin_vec::ThinVec;

/// Bytes that are written, checked and read together.
const BLOCK: usize = if cfg!(test) { 1 << 12 } else { 1 << 20 };
/// Last word of a complete file.
const COMPLETE: u64 = 0x4b4d_5f53_5441_5445;
/// In the error of a file that was changed after it was written.
pub const CHANGED: &str = "its content is not what was written";

/// The check sum of block number `index` under `key`.
fn sum(key: &RandomState, index: usize, block: &[u8]) -> u64 {
    let mut hasher = key.build_hasher();
    hasher.write_u64(index as u64);
    hasher.write_u64(block.len() as u64);
    hasher.write(block);
    hasher.finish()
}

/// A new file for this process alone, named `base` with a random ending.
fn private_file(base: &Path) -> std::io::Result<(File, PathBuf)> {
    let mut name = base.as_os_str().to_owned();
    name.push(format!(".{:016x}", RandomState::new().hash_one(std::process::id())));
    let path = PathBuf::from(name);
    let mut options = std::fs::OpenOptions::new();
    options.read(true).write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::OpenOptionsExt;
        // No sharing: no other program can open the file while it is in use.
        // FILE_FLAG_DELETE_ON_CLOSE: the system deletes it with the last
        // handle, also when this process is killed.
        options.share_mode(0).custom_flags(0x0400_0000);
    }
    let file = options.open(&path)?;
    // The open file needs no name on Unix: nothing is left behind however the
    // process ends, and nobody can find the file by its name.
    #[cfg(unix)]
    let _ = std::fs::remove_file(&path);
    Ok((file, path))
}

/// A state that was written: the open file, and what this process remembers
/// of it to tell whether the file still holds what was written. Dropping it
/// removes the file.
pub struct Saved {
    file: File,
    path: PathBuf,
    key: RandomState,
    sums: Vec<u64>,
    len: u64,
}
impl Saved {
    /// Bytes in the file.
    pub fn len(&self) -> u64 {
        self.len
    }
    /// Do the two files hold the same bytes?
    pub fn same(&self, other: &Saved) -> std::io::Result<bool> {
        let (mut a, mut b) = (&self.file, &other.file);
        if a.metadata()?.len() != b.metadata()?.len() {
            return Ok(false);
        }
        a.seek(SeekFrom::Start(0))?;
        b.seek(SeekFrom::Start(0))?;
        let (mut x, mut y) = (vec![0; BLOCK], vec![0; BLOCK]);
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
    /// Changes one bit of the byte at `at` in the file, as a fault of the disk
    /// would (tests, and the test switch `KM_HC_TEST_RUN=<n>:damage`).
    pub fn flip(&self, at: u64, bit: u8) -> std::io::Result<()> {
        let mut file = &self.file;
        let mut byte = [0];
        file.seek(SeekFrom::Start(at))?;
        file.read_exact(&mut byte)?;
        byte[0] ^= 1 << (bit % 8);
        file.seek(SeekFrom::Start(at))?;
        file.write_all(&byte)?;
        file.flush()
    }
}
impl Drop for Saved {
    fn drop(&mut self) {
        // Gone already on Unix; on Windows it goes when the handle closes.
        let _ = std::fs::remove_file(&self.path);
    }
}

pub struct Out {
    saved: Saved,
    block: Vec<u8>,
    error: Option<std::io::Error>,
}
impl Out {
    /// A new file for one state; `base` is its name without the random ending.
    pub fn create(base: &Path) -> std::io::Result<Out> {
        let (file, path) = private_file(base)?;
        let saved = Saved { file, path, key: RandomState::new(), sums: Vec::new(), len: 0 };
        Ok(Out { saved, block: Vec::with_capacity(BLOCK), error: None })
    }
    fn block_out(&mut self) {
        let saved = &mut self.saved;
        saved.sums.push(sum(&saved.key, saved.sums.len(), &self.block));
        saved.len += self.block.len() as u64;
        if self.error.is_none() {
            self.error = saved.file.write_all(&self.block).err();
        }
        self.block.clear();
    }
    #[inline]
    fn bytes(&mut self, mut bytes: &[u8]) {
        while !bytes.is_empty() {
            let n = (BLOCK - self.block.len()).min(bytes.len());
            self.block.extend_from_slice(&bytes[..n]);
            bytes = &bytes[n..];
            if self.block.len() == BLOCK {
                self.block_out();
            }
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
    pub fn finish(mut self) -> std::io::Result<Saved> {
        self.u64(COMPLETE);
        if !self.block.is_empty() {
            self.block_out();
        }
        if let Some(error) = self.error {
            return Err(error);
        }
        self.saved.file.flush()?;
        Ok(self.saved)
    }
}

pub struct In<'a> {
    saved: &'a Saved,
    /// The block in use: its check sum was compared before it got here.
    block: Vec<u8>,
    /// Bytes of `block` already given out.
    at: usize,
    /// Blocks read from the file.
    blocks: usize,
    /// Bytes not given out yet: no length in the file may promise more.
    left: u64,
    /// Did a block differ from what was written?
    changed: bool,
}
impl<'a> In<'a> {
    pub fn open(saved: &'a Saved) -> std::io::Result<In<'a>> {
        let mut file = &saved.file;
        if file.metadata()?.len() != saved.len {
            return Err(std::io::Error::other("the file has another length than was written"));
        }
        file.seek(SeekFrom::Start(0))?;
        Ok(In { saved, block: Vec::new(), at: 0, blocks: 0, left: saved.len, changed: false })
    }
    /// Was the file refused because its content is not what was written?
    pub fn changed(&self) -> bool {
        self.changed
    }
    /// The next block of the file, if it is the block that was written.
    #[cold]
    fn block_in(&mut self) -> Option<()> {
        let read = (self.blocks as u64).checked_mul(BLOCK as u64)?;
        let n = self.saved.len.checked_sub(read)?.min(BLOCK as u64) as usize;
        let expected = *self.saved.sums.get(self.blocks)?;
        if n == 0 {
            return None;
        }
        self.block.clear();
        self.block.resize(n, 0);
        self.at = n;
        (&self.saved.file).read_exact(&mut self.block).ok()?;
        if sum(&self.saved.key, self.blocks, &self.block) != expected {
            self.changed = true;
            self.block.clear();
            self.at = 0;
            return None;
        }
        self.at = 0;
        self.blocks += 1;
        Some(())
    }
    fn fill(&mut self, mut into: &mut [u8]) -> Option<()> {
        self.left = self.left.checked_sub(into.len() as u64)?;
        while !into.is_empty() {
            if self.at == self.block.len() {
                self.block_in()?;
            }
            let n = (self.block.len() - self.at).min(into.len());
            let (now, later) = into.split_at_mut(n);
            now.copy_from_slice(&self.block[self.at..self.at + n]);
            self.at += n;
            into = later;
        }
        Some(())
    }
    #[inline]
    fn bytes<const N: usize>(&mut self) -> Option<[u8; N]> {
        let mut b = [0; N];
        if self.block.len() - self.at >= N {
            b.copy_from_slice(&self.block[self.at..self.at + N]);
            self.at += N;
            self.left -= N as u64;
        } else {
            self.fill(&mut b)?;
        }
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
    pub fn finish(&mut self) -> Option<()> {
        (self.u64()? == COMPLETE && self.left == 0 && self.blocks == self.saved.sums.len()).then_some(())
    }
}

pub trait Snap: Sized {
    /// Bytes every value takes at least (to tell a damaged length from a real one).
    const LEAST: u64;
    fn put(&self, w: &mut Out);
    fn get(r: &mut In<'_>) -> Option<Self>;
}

impl Snap for u32 {
    const LEAST: u64 = 4;
    #[inline]
    fn put(&self, w: &mut Out) {
        w.u32(*self);
    }
    #[inline]
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
        r.u64()
    }
}
impl Snap for usize {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        w.u64(*self as u64);
    }
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
        let n = r.len(1)?;
        let mut v = vec![0; n];
        r.fill(&mut v)?;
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
fn get_all<T: Snap>(r: &mut In<'_>, mut add: impl FnMut(usize, T) -> Option<()>) -> Option<usize> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
        Vec::get(r).map(VecDeque::from)
    }
}
impl Snap for Rc<[u32]> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        put_all(w, self.len(), self.iter());
    }
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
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
    fn get(r: &mut In<'_>) -> Option<Self> {
        let (slots, len) = (ThinVec::<u32>::get(r)?, u32::get(r)?);
        AtomSet::from_parts(slots, len)
    }
}
impl<T: Snap> Snap for Arena<T> {
    const LEAST: u64 = 8;
    fn put(&self, w: &mut Out) {
        put_all(w, self.len(), (0..self.len() as u32).map(|i| &self[i]));
    }
    fn get(r: &mut In<'_>) -> Option<Self> {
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

    fn written(file: &std::path::Path, value: &impl Snap) -> Saved {
        let mut w = Out::create(file).unwrap();
        value.put(&mut w);
        w.finish().unwrap()
    }
    fn read<T: Snap>(saved: &Saved) -> Option<T> {
        let mut r = In::open(saved).ok()?;
        T::get(&mut r).filter(|_| r.finish().is_some())
    }
    /// The bytes of the file, and the file with these bytes in their place.
    fn content(saved: &Saved) -> Vec<u8> {
        let mut bytes = Vec::new();
        (&saved.file).seek(SeekFrom::Start(0)).unwrap();
        (&saved.file).read_to_end(&mut bytes).unwrap();
        bytes
    }
    fn replace(saved: &Saved, bytes: &[u8]) {
        saved.file.set_len(0).unwrap();
        (&saved.file).seek(SeekFrom::Start(0)).unwrap();
        (&saved.file).write_all(bytes).unwrap();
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
        let saved = w.finish().unwrap();
        assert!(saved.len() > 20 * BLOCK as u64, "the test is to cross many blocks");
        // Twice: the file can be read as often as there are model runs.
        for _ in 0..2 {
            let mut r = In::open(&saved).unwrap();
            let back = All::get(&mut r).unwrap();
            assert!(back == all);
            let (atoms2, bits2, arena2) =
                (AtomSet::get(&mut r).unwrap(), Bits::get(&mut r).unwrap(), Arena::<Rc<[u32]>>::get(&mut r).unwrap());
            r.finish().unwrap();
            // The same slots, so the same order of iteration.
            assert_eq!(atoms.iter().collect::<Vec<_>>(), atoms2.iter().collect::<Vec<_>>());
            assert_eq!(atoms.len(), atoms2.len());
            assert_eq!(bits.0, bits2.0);
            assert!(arena.len() == arena2.len() && (0..arena.len() as u32).all(|i| arena[i] == arena2[i]));
        }
    }

    /// The file is private and has no name that another program could use,
    /// and nothing is left of it when the state is dropped.
    #[test]
    fn the_file_is_private_and_leaves_nothing() {
        let file = path("private");
        let named = |file: &std::path::Path| {
            let name = file.file_name().unwrap().to_string_lossy().into_owned();
            let all = std::fs::read_dir(file.parent().unwrap()).unwrap().flatten();
            all.map(|e| e.path()).filter(|p| p.file_name().unwrap().to_string_lossy().starts_with(&name)).collect::<Vec<_>>()
        };
        // A file with the plain name is neither used nor touched.
        std::fs::write(&file, b"another program's").unwrap();
        let (first, second) = (written(&file, &7u64), written(&file, &8u64));
        assert_ne!(first.path, second.path, "every state has a file name of its own");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(first.file.metadata().unwrap().permissions().mode() & 0o777, 0o600);
            assert_eq!(named(&file), vec![file.clone()], "the open file has no name");
        }
        // Windows: nobody else can open the file while it is in use.
        #[cfg(windows)]
        assert!(std::fs::File::open(&first.path).is_err() && std::fs::OpenOptions::new().write(true).open(&first.path).is_err());
        assert_eq!((read::<u64>(&first), read::<u64>(&second)), (Some(7), Some(8)));
        drop((first, second));
        assert_eq!(named(&file), vec![file.clone()]);
        assert_eq!(std::fs::read(&file).unwrap(), b"another program's");
        let _ = std::fs::remove_file(&file);
    }

    /// Every cut of the file and every longer file is refused; nothing is
    /// returned as a state.
    #[test]
    fn a_cut_or_longer_file_is_refused() {
        let file = path("cut");
        let (all, ..) = value();
        let saved = written(&file, &all);
        let whole = content(&saved);
        let read = |bytes: &[u8]| {
            replace(&saved, bytes);
            read::<All>(&saved)
        };
        assert!(read(&whole).is_some());
        for cut in [0, 1, 7, 8, 9, BLOCK, whole.len() / 2, whole.len() - BLOCK, whole.len() - 9, whole.len() - 8, whole.len() - 1] {
            assert!(read(&whole[..cut]).is_none(), "cut at {cut}");
        }
        let mut longer = whole.clone();
        longer.push(0);
        assert!(read(&longer).is_none());
        assert!(read(&whole).is_some());
    }

    /// One changed bit anywhere in the file is noticed: at every bit of a
    /// small state, and at every 61st byte of a state of many blocks.
    #[test]
    fn a_changed_bit_is_refused() {
        let file = path("bit");
        let small: (Vec<(u32, u64, bool)>, Option<String>) = ((0..40).map(|i| (i, 1 << i, i % 2 == 0)).collect(), Some("state".into()));
        let saved = written(&file, &small);
        for at in 0..saved.len() {
            for bit in 0..8 {
                saved.flip(at, bit).unwrap();
                let mut r = In::open(&saved).unwrap();
                let back = <(Vec<(u32, u64, bool)>, Option<String>)>::get(&mut r);
                assert!(back.is_none() && r.changed(), "bit {bit} of byte {at} of {}", saved.len());
                saved.flip(at, bit).unwrap();
            }
        }
        assert!(read::<(Vec<(u32, u64, bool)>, Option<String>)>(&saved) == Some(small));
        let (all, ..) = value();
        let saved = written(&file, &all);
        for at in (0..saved.len()).step_by(61) {
            saved.flip(at, (at % 8) as u8).unwrap();
            assert!(read::<All>(&saved).is_none(), "byte {at} of {}", saved.len());
            saved.flip(at, (at % 8) as u8).unwrap();
        }
        assert!(read::<All>(&saved).is_some());
    }

    /// The complete, well-formed state of another run is refused, and so is
    /// the own state with two of its blocks exchanged, or an older state of
    /// the same run: a file is read only as the file this process wrote last
    /// under that handle.
    #[test]
    fn a_complete_file_of_another_run_is_refused() {
        let file = path("foreign");
        let mine: Vec<u64> = (0..5000).collect();
        let theirs: Vec<u64> = (0..5000).map(|i| i ^ 1).collect();
        let (saved, other) = (written(&file, &mine), written(&file, &theirs));
        let (own, foreign) = (content(&saved), content(&other));
        assert_eq!(own.len(), foreign.len());
        assert!(read::<Vec<u64>>(&other) == Some(theirs));
        replace(&saved, &foreign);
        let mut r = In::open(&saved).unwrap();
        assert!(Vec::<u64>::get(&mut r).is_none() && r.changed());
        // Blocks 2 and 3 of the own file, exchanged.
        let mut moved = own.clone();
        let (a, b) = moved[2 * BLOCK..4 * BLOCK].split_at_mut(BLOCK);
        a.swap_with_slice(b);
        replace(&saved, &moved);
        assert!(read::<Vec<u64>>(&saved).is_none());
        // The same values written again have another key: the sums of one do
        // not open the other.
        let again = written(&file, &mine);
        assert_eq!(content(&again), own);
        assert_ne!(again.sums, saved.sums);
        replace(&saved, &own);
        assert!(read::<Vec<u64>>(&saved) == Some(mine));
    }
}
