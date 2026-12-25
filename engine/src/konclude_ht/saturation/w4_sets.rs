//! Hash-consed sets of automaton states with memoised union and transition.
//!
//! Prototype kernel for a factored treatment of role-chain automaton states
//! (see the w4 design note). A set of state ids is a radix trie over the id,
//! 64 ids per leaf; equal sets have equal references, sets that differ in a
//! few states share all other subtrees. `union` and `image` are memoised per
//! subtree, so the image of a set under a role costs time proportional to the
//! part of the set that was not seen before.
//!
//! Used only by the opt-in `KM_SAT_W4_CENSUS` measurement; no reasoning path
//! calls it.

use crate::fxhash::FxHashMap;

/// Reference to a set. `EMPTY` is the empty set; equal sets are equal references.
pub type SetRef = u32;
pub const EMPTY: SetRef = 0;

#[derive(Clone, Copy)]
struct Inner {
    /// One block number of the subtree (all agree above `bit`).
    key: u32,
    /// Branching bit of the block number: left has it clear, right has it set.
    bit: u32,
    left: SetRef,
    right: SetRef,
}

#[derive(Default)]
pub struct StateSets {
    leaves: Vec<(u32, u64)>,
    leaf_index: FxHashMap<(u32, u64), u32>,
    inner: Vec<Inner>,
    inner_index: FxHashMap<(SetRef, SetRef), u32>,
    union_memo: FxHashMap<(SetRef, SetRef), SetRef>,
    image_memo: FxHashMap<(SetRef, u32), SetRef>,
    size_memo: FxHashMap<SetRef, u64>,
    pub union_calls: u64,
    pub image_calls: u64,
    pub image_leaf_misses: u64,
}

#[inline]
fn is_leaf(reference: SetRef) -> bool {
    reference != EMPTY && reference & 1 == 0
}

impl StateSets {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn leaf_count(&self) -> usize {
        self.leaves.len()
    }
    pub fn inner_count(&self) -> usize {
        self.inner.len()
    }
    pub fn union_memo_len(&self) -> usize {
        self.union_memo.len()
    }
    pub fn image_memo_len(&self) -> usize {
        self.image_memo.len()
    }

    fn leaf(&mut self, block: u32, word: u64) -> SetRef {
        if word == 0 {
            return EMPTY;
        }
        let next = self.leaves.len() as u32;
        let index = *self.leaf_index.entry((block, word)).or_insert(next);
        if index == next {
            self.leaves.push((block, word));
        }
        (index << 1) + 2
    }

    fn leaf_data(&self, reference: SetRef) -> (u32, u64) {
        self.leaves[((reference - 2) >> 1) as usize]
    }

    fn inner_data(&self, reference: SetRef) -> Inner {
        self.inner[((reference - 3) >> 1) as usize]
    }

    fn key(&self, reference: SetRef) -> u32 {
        if is_leaf(reference) {
            self.leaf_data(reference).0
        } else {
            self.inner_data(reference).key
        }
    }

    /// Node over two non-empty subtrees that differ first at `bit`.
    fn make(&mut self, bit: u32, left: SetRef, right: SetRef) -> SetRef {
        if left == EMPTY {
            return right;
        }
        if right == EMPTY {
            return left;
        }
        let next = self.inner.len() as u32;
        let index = *self.inner_index.entry((left, right)).or_insert(next);
        if index == next {
            let key = self.key(left);
            self.inner.push(Inner { key, bit, left, right });
        }
        (index << 1) + 3
    }

    /// Two subtrees whose block numbers share no common node.
    fn join(&mut self, a: SetRef, b: SetRef) -> SetRef {
        let key_a = self.key(a);
        let key_b = self.key(b);
        let bit = 31 - (key_a ^ key_b).leading_zeros();
        if (key_a >> bit) & 1 == 0 {
            self.make(bit, a, b)
        } else {
            self.make(bit, b, a)
        }
    }

    /// Set of the given ids (any order, duplicates allowed).
    pub fn from_ids(&mut self, ids: &mut Vec<u32>) -> SetRef {
        ids.sort_unstable();
        let mut blocks: Vec<(u32, SetRef)> = Vec::new();
        let mut position = 0usize;
        while position < ids.len() {
            let block = ids[position] >> 6;
            let mut word = 0u64;
            while position < ids.len() && ids[position] >> 6 == block {
                word |= 1u64 << (ids[position] & 63);
                position += 1;
            }
            let leaf = self.leaf(block, word);
            blocks.push((block, leaf));
        }
        self.build(&blocks)
    }

    fn build(&mut self, blocks: &[(u32, SetRef)]) -> SetRef {
        match blocks.len() {
            0 => EMPTY,
            1 => blocks[0].1,
            _ => {
                let difference = blocks[0].0 ^ blocks[blocks.len() - 1].0;
                let bit = 31 - difference.leading_zeros();
                let split = blocks.partition_point(|item| (item.0 >> bit) & 1 == 0);
                let left = self.build(&blocks[..split]);
                let right = self.build(&blocks[split..]);
                self.make(bit, left, right)
            }
        }
    }

    pub fn union(&mut self, a: SetRef, b: SetRef) -> SetRef {
        if a == EMPTY || a == b {
            return b;
        }
        if b == EMPTY {
            return a;
        }
        let memo_key = if a < b { (a, b) } else { (b, a) };
        if let Some(&found) = self.union_memo.get(&memo_key) {
            return found;
        }
        self.union_calls += 1;
        let result = match (is_leaf(a), is_leaf(b)) {
            (true, true) => {
                let (block_a, word_a) = self.leaf_data(a);
                let (block_b, word_b) = self.leaf_data(b);
                if block_a == block_b {
                    self.leaf(block_a, word_a | word_b)
                } else {
                    self.join(a, b)
                }
            }
            (true, false) => self.union_into(a, b),
            (false, true) => self.union_into(b, a),
            (false, false) => {
                let node_a = self.inner_data(a);
                let node_b = self.inner_data(b);
                if node_a.bit == node_b.bit {
                    if (node_a.key ^ node_b.key) >> node_a.bit >> 1 == 0 {
                        let left = self.union(node_a.left, node_b.left);
                        let right = self.union(node_a.right, node_b.right);
                        self.make(node_a.bit, left, right)
                    } else {
                        self.join(a, b)
                    }
                } else if node_a.bit > node_b.bit {
                    self.union_into(b, a)
                } else {
                    self.union_into(a, b)
                }
            }
        };
        self.union_memo.insert(memo_key, result);
        result
    }

    /// `small` lies below one child of the inner node `big`, or beside it.
    fn union_into(&mut self, small: SetRef, big: SetRef) -> SetRef {
        let node = self.inner_data(big);
        let key = self.key(small);
        if (key ^ node.key) >> node.bit >> 1 != 0 {
            return self.join(small, big);
        }
        if (key >> node.bit) & 1 == 0 {
            let left = self.union(small, node.left);
            self.make(node.bit, left, node.right)
        } else {
            let right = self.union(small, node.right);
            self.make(node.bit, node.left, right)
        }
    }

    /// Union over the members q of `set` of `step(q, label)`. `step` must be a
    /// function of its two arguments only; it appends the target ids.
    pub fn image(
        &mut self,
        set: SetRef,
        label: u32,
        step: &mut dyn FnMut(u32, u32, &mut Vec<u32>),
    ) -> SetRef {
        if set == EMPTY {
            return EMPTY;
        }
        if let Some(&found) = self.image_memo.get(&(set, label)) {
            return found;
        }
        self.image_calls += 1;
        let result = if is_leaf(set) {
            self.image_leaf_misses += 1;
            let (block, mut word) = self.leaf_data(set);
            let mut targets: Vec<u32> = Vec::new();
            while word != 0 {
                let offset = word.trailing_zeros();
                word &= word - 1;
                step((block << 6) | offset, label, &mut targets);
            }
            self.from_ids(&mut targets)
        } else {
            let node = self.inner_data(set);
            let left = self.image(node.left, label, step);
            let right = self.image(node.right, label, step);
            self.union(left, right)
        };
        self.image_memo.insert((set, label), result);
        result
    }

    pub fn size(&mut self, set: SetRef) -> u64 {
        if set == EMPTY {
            return 0;
        }
        if is_leaf(set) {
            return u64::from(self.leaf_data(set).1.count_ones());
        }
        if let Some(&found) = self.size_memo.get(&set) {
            return found;
        }
        let node = self.inner_data(set);
        let result = self.size(node.left) + self.size(node.right);
        self.size_memo.insert(set, result);
        result
    }

    /// Members in ascending order (tests and checks only).
    pub fn members(&self, set: SetRef, out: &mut Vec<u32>) {
        if set == EMPTY {
            return;
        }
        if is_leaf(set) {
            let (block, mut word) = self.leaf_data(set);
            while word != 0 {
                let offset = word.trailing_zeros();
                word &= word - 1;
                out.push((block << 6) | offset);
            }
            return;
        }
        let node = self.inner_data(set);
        self.members(node.left, out);
        self.members(node.right, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    fn next(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    fn random_set(state: &mut u64, max_len: u64, range: u64) -> BTreeSet<u32> {
        let len = next(state) % (max_len + 1);
        (0..len).map(|_| (next(state) % range) as u32).collect()
    }

    fn members(sets: &StateSets, set: SetRef) -> Vec<u32> {
        let mut out = Vec::new();
        sets.members(set, &mut out);
        out
    }

    #[test]
    fn w4_sets_equal_sets_have_equal_references() {
        let mut sets = StateSets::new();
        let mut state = 0x9e3779b97f4a7c15u64;
        for _ in 0..500 {
            let model = random_set(&mut state, 40, 5_000);
            let mut forward: Vec<u32> = model.iter().copied().collect();
            let mut backward: Vec<u32> = model.iter().rev().copied().collect();
            backward.extend(model.iter().take(3).copied());
            let a = sets.from_ids(&mut forward);
            let b = sets.from_ids(&mut backward);
            assert_eq!(a, b);
            assert_eq!(members(&sets, a), model.iter().copied().collect::<Vec<_>>());
            assert_eq!(sets.size(a), model.len() as u64);
        }
        let mut none = Vec::new();
        assert_eq!(sets.from_ids(&mut none), EMPTY);
    }

    #[test]
    fn w4_sets_union_agrees_with_set_union() {
        let mut sets = StateSets::new();
        let mut state = 0x2545f4914f6cdd1du64;
        for round in 0..2_000 {
            let range = if round % 3 == 0 { 200 } else { 100_000 };
            let model_a = random_set(&mut state, 60, range);
            let model_b = random_set(&mut state, 60, range);
            let a = sets.from_ids(&mut model_a.iter().copied().collect());
            let b = sets.from_ids(&mut model_b.iter().copied().collect());
            let expected: BTreeSet<u32> = model_a.union(&model_b).copied().collect();
            let direct = sets.from_ids(&mut expected.iter().copied().collect());
            assert_eq!(sets.union(a, b), direct);
            assert_eq!(sets.union(b, a), direct);
            assert_eq!(sets.union(direct, a), direct);
        }
    }

    #[test]
    fn w4_sets_image_agrees_with_per_state_steps() {
        // step(q, label): a fixed pseudo-random transition table.
        fn table(q: u32, label: u32, out: &mut Vec<u32>) {
            let mut state = (u64::from(q) << 8 | u64::from(label)) ^ 0x51ed270b0f1a2c3d;
            let count = next(&mut state) % 4;
            for _ in 0..count {
                out.push((next(&mut state) % 3_000) as u32);
            }
        }
        let mut sets = StateSets::new();
        let mut state = 0x6a09e667f3bcc909u64;
        for _ in 0..1_000 {
            let model = random_set(&mut state, 80, 3_000);
            let label = (next(&mut state) % 5) as u32;
            let set = sets.from_ids(&mut model.iter().copied().collect());
            let mut expected: BTreeSet<u32> = BTreeSet::new();
            for &q in &model {
                let mut out = Vec::new();
                table(q, label, &mut out);
                expected.extend(out);
            }
            let got = sets.image(set, label, &mut table);
            assert_eq!(members(&sets, got), expected.iter().copied().collect::<Vec<_>>());
            // memoised second call
            assert_eq!(sets.image(set, label, &mut table), got);
        }
    }
}
