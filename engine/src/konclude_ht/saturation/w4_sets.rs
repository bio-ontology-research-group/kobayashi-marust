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

#[derive(Default, Clone)]
pub struct StateSets {
    leaves: Vec<(u32, u64)>,
    leaf_index: FxHashMap<(u32, u64), u32>,
    inner: Vec<Inner>,
    inner_index: FxHashMap<(SetRef, SetRef), u32>,
    union_memo: FxHashMap<(SetRef, SetRef), SetRef>,
    image_memo: FxHashMap<(SetRef, u32), SetRef>,
    difference_memo: FxHashMap<(SetRef, SetRef), SetRef>,
    /// (set, id) -> set with id added. Cleared on collection and when large.
    insert_memo: FxHashMap<(SetRef, u32), SetRef>,
    size_memo: FxHashMap<SetRef, u64>,
    /// set -> its members split by group (see `groups`).
    group_memo: FxHashMap<SetRef, std::sync::Arc<[(u32, SetRef)]>>,
    pub union_calls: u64,
    pub image_calls: u64,
    pub image_leaf_misses: u64,
    /// Slots released by `collect_garbage`, reused before the vectors grow.
    leaf_free: Vec<u32>,
    inner_free: Vec<u32>,
    /// Leaf and inner nodes ever created (not reduced by collection).
    pub created: u64,
    pub collections: u64,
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
        if let Some(&index) = self.leaf_index.get(&(block, word)) {
            return (index << 1) + 2;
        }
        self.created += 1;
        let index = if let Some(index) = self.leaf_free.pop() {
            self.leaves[index as usize] = (block, word);
            index
        } else {
            self.leaves.push((block, word));
            (self.leaves.len() - 1) as u32
        };
        self.leaf_index.insert((block, word), index);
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
        if let Some(&index) = self.inner_index.get(&(left, right)) {
            return (index << 1) + 3;
        }
        self.created += 1;
        let key = self.key(left);
        let node = Inner { key, bit, left, right };
        let index = if let Some(index) = self.inner_free.pop() {
            self.inner[index as usize] = node;
            index
        } else {
            self.inner.push(node);
            (self.inner.len() - 1) as u32
        };
        self.inner_index.insert((left, right), index);
        (index << 1) + 3
    }

    /// Live leaf and inner nodes (slots in use).
    pub fn live_nodes(&self) -> usize {
        self.leaves.len() - self.leaf_free.len() + self.inner.len() - self.inner_free.len()
    }

    /// Bytes held by the node vectors and their indexes (estimate).
    pub fn storage_bytes(&self) -> usize {
        self.leaves.capacity() * 16
            + self.inner.capacity() * 16
            + self.leaf_index.capacity() * 21
            + self.inner_index.capacity() * 13
            + self.union_memo.capacity() * 13
            + self.image_memo.capacity() * 13
            + self.difference_memo.capacity() * 13
            + self.insert_memo.capacity() * 13
    }

    /// `set` with `id` added. Not memoised: one path of the trie is rebuilt.
    pub fn insert(&mut self, set: SetRef, id: u32) -> SetRef {
        if let Some(&found) = self.insert_memo.get(&(set, id)) {
            return found;
        }
        let result = self.insert_word(set, id >> 6, 1u64 << (id & 63));
        if self.insert_memo.len() >= (1 << 23) {
            self.insert_memo = FxHashMap::default();
        }
        self.insert_memo.insert((set, id), result);
        result
    }

    fn insert_word(&mut self, set: SetRef, block: u32, word: u64) -> SetRef {
        if set == EMPTY {
            return self.leaf(block, word);
        }
        if is_leaf(set) {
            let (set_block, set_word) = self.leaf_data(set);
            if set_block == block {
                if set_word & word == word {
                    return set;
                }
                return self.leaf(block, set_word | word);
            }
            let added = self.leaf(block, word);
            return self.join(set, added);
        }
        let node = self.inner_data(set);
        if (block ^ node.key) >> node.bit >> 1 != 0 {
            let added = self.leaf(block, word);
            return self.join(set, added);
        }
        if (block >> node.bit) & 1 == 0 {
            let left = self.insert_word(node.left, block, word);
            if left == node.left {
                set
            } else {
                self.make(node.bit, left, node.right)
            }
        } else {
            let right = self.insert_word(node.right, block, word);
            if right == node.right {
                set
            } else {
                self.make(node.bit, node.left, right)
            }
        }
    }

    pub fn contains(&self, mut set: SetRef, id: u32) -> bool {
        let block = id >> 6;
        loop {
            if set == EMPTY {
                return false;
            }
            if is_leaf(set) {
                let (set_block, set_word) = self.leaf_data(set);
                return set_block == block && (set_word >> (id & 63)) & 1 == 1;
            }
            let node = self.inner_data(set);
            if (block ^ node.key) >> node.bit >> 1 != 0 {
                return false;
            }
            set = if (block >> node.bit) & 1 == 0 {
                node.left
            } else {
                node.right
            };
        }
    }

    /// Members of `a` that are not in `b`. Memoised per pair of subtrees.
    pub fn difference(&mut self, a: SetRef, b: SetRef) -> SetRef {
        if a == EMPTY || a == b {
            return EMPTY;
        }
        if b == EMPTY {
            return a;
        }
        if let Some(&found) = self.difference_memo.get(&(a, b)) {
            return found;
        }
        let result = if is_leaf(a) {
            let (block, word) = self.leaf_data(a);
            let other = self.block_word(b, block);
            self.leaf(block, word & !other)
        } else {
            let node_a = self.inner_data(a);
            if is_leaf(b) {
                let (block, _) = self.leaf_data(b);
                if (block ^ node_a.key) >> node_a.bit >> 1 != 0 {
                    a
                } else if (block >> node_a.bit) & 1 == 0 {
                    let left = self.difference(node_a.left, b);
                    self.make(node_a.bit, left, node_a.right)
                } else {
                    let right = self.difference(node_a.right, b);
                    self.make(node_a.bit, node_a.left, right)
                }
            } else {
                let node_b = self.inner_data(b);
                if node_a.bit == node_b.bit {
                    if (node_a.key ^ node_b.key) >> node_a.bit >> 1 != 0 {
                        a
                    } else {
                        let left = self.difference(node_a.left, node_b.left);
                        let right = self.difference(node_a.right, node_b.right);
                        self.make(node_a.bit, left, right)
                    }
                } else if node_a.bit > node_b.bit {
                    // `b` lies below one child of `a`, or beside it.
                    if (node_b.key ^ node_a.key) >> node_a.bit >> 1 != 0 {
                        a
                    } else if (node_b.key >> node_a.bit) & 1 == 0 {
                        let left = self.difference(node_a.left, b);
                        self.make(node_a.bit, left, node_a.right)
                    } else {
                        let right = self.difference(node_a.right, b);
                        self.make(node_a.bit, node_a.left, right)
                    }
                } else {
                    // `a` lies below one child of `b`, or beside it.
                    if (node_a.key ^ node_b.key) >> node_b.bit >> 1 != 0 {
                        a
                    } else if (node_a.key >> node_b.bit) & 1 == 0 {
                        self.difference(a, node_b.left)
                    } else {
                        self.difference(a, node_b.right)
                    }
                }
            }
        };
        if self.difference_memo.len() >= (1 << 23) {
            self.difference_memo = FxHashMap::default();
        }
        self.difference_memo.insert((a, b), result);
        result
    }

    /// The 64-bit word of `block` in `set` (0 when the block is absent).
    fn block_word(&self, mut set: SetRef, block: u32) -> u64 {
        loop {
            if set == EMPTY {
                return 0;
            }
            if is_leaf(set) {
                let (set_block, set_word) = self.leaf_data(set);
                return if set_block == block { set_word } else { 0 };
            }
            let node = self.inner_data(set);
            if (block ^ node.key) >> node.bit >> 1 != 0 {
                return 0;
            }
            set = if (block >> node.bit) & 1 == 0 {
                node.left
            } else {
                node.right
            };
        }
    }

    pub fn is_subset(&mut self, a: SetRef, b: SetRef) -> bool {
        self.difference(a, b) == EMPTY
    }

    /// Releases every node that no root reaches and forgets all memoised
    /// results. References held outside `roots` are invalid afterwards.
    pub fn collect_garbage(&mut self, roots: &mut dyn Iterator<Item = SetRef>) {
        let mut leaf_live = vec![false; self.leaves.len()];
        let mut inner_live = vec![false; self.inner.len()];
        let mut stack: Vec<SetRef> = Vec::new();
        for root in roots {
            stack.push(root);
            while let Some(reference) = stack.pop() {
                if reference == EMPTY {
                    continue;
                }
                if is_leaf(reference) {
                    leaf_live[((reference - 2) >> 1) as usize] = true;
                } else {
                    let index = ((reference - 3) >> 1) as usize;
                    if !inner_live[index] {
                        inner_live[index] = true;
                        let node = self.inner[index];
                        stack.push(node.left);
                        stack.push(node.right);
                    }
                }
            }
        }
        for (index, live) in leaf_live.iter().enumerate() {
            let (block, word) = self.leaves[index];
            if !*live && word != 0 {
                self.leaf_index.remove(&(block, word));
                self.leaves[index] = (0, 0);
                self.leaf_free.push(index as u32);
            }
        }
        for (index, live) in inner_live.iter().enumerate() {
            let node = self.inner[index];
            if !*live && node.left != EMPTY {
                self.inner_index.remove(&(node.left, node.right));
                self.inner[index] = Inner { key: 0, bit: 0, left: EMPTY, right: EMPTY };
                self.inner_free.push(index as u32);
            }
        }
        self.union_memo = FxHashMap::default();
        self.image_memo = FxHashMap::default();
        self.difference_memo = FxHashMap::default();
        self.insert_memo = FxHashMap::default();
        self.size_memo = FxHashMap::default();
        self.group_memo = FxHashMap::default();
        if self.leaf_index.capacity() > 4 * self.leaf_index.len() + 1024 {
            self.leaf_index.shrink_to_fit();
        }
        if self.inner_index.capacity() > 4 * self.inner_index.len() + 1024 {
            self.inner_index.shrink_to_fit();
        }
        self.collections += 1;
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

    /// Union over the members q of `set` of `table[q]` (nothing for members
    /// outside the table). One table per store: the memo has no table key.
    pub fn image_of_table(&mut self, set: SetRef, table: &[SetRef]) -> SetRef {
        if set == EMPTY {
            return EMPTY;
        }
        if let Some(&found) = self.image_memo.get(&(set, u32::MAX)) {
            return found;
        }
        let result = if is_leaf(set) {
            let (block, mut word) = self.leaf_data(set);
            let mut result = EMPTY;
            while word != 0 {
                let id = (block << 6) | word.trailing_zeros();
                word &= word - 1;
                let target = table.get(id as usize).copied().unwrap_or(EMPTY);
                result = self.union(result, target);
            }
            result
        } else {
            let node = self.inner_data(set);
            let left = self.image_of_table(node.left, table);
            let right = self.image_of_table(node.right, table);
            self.union(left, right)
        };
        self.image_memo.insert((set, u32::MAX), result);
        result
    }

    /// The members q of `set` with `group_of[q] != 0`, split by that number:
    /// `(group, subset)` in ascending group order, no empty subset. One table
    /// per store: the memo has no table key.
    pub fn groups(&mut self, set: SetRef, group_of: &[u32]) -> std::sync::Arc<[(u32, SetRef)]> {
        if set == EMPTY {
            return std::sync::Arc::from(Vec::new());
        }
        if let Some(found) = self.group_memo.get(&set) {
            return std::sync::Arc::clone(found);
        }
        let mut result: Vec<(u32, SetRef)> = Vec::new();
        if is_leaf(set) {
            let (block, mut word) = self.leaf_data(set);
            let mut words: Vec<(u32, u64)> = Vec::new();
            while word != 0 {
                let offset = word.trailing_zeros();
                word &= word - 1;
                let group = group_of
                    .get(((block << 6) | offset) as usize)
                    .copied()
                    .unwrap_or(0);
                if group == 0 {
                    continue;
                }
                match words.iter_mut().find(|item| item.0 == group) {
                    Some(item) => item.1 |= 1u64 << offset,
                    None => words.push((group, 1u64 << offset)),
                }
            }
            words.sort_unstable_by_key(|item| item.0);
            for (group, word) in words {
                let leaf = self.leaf(block, word);
                result.push((group, leaf));
            }
        } else {
            let node = self.inner_data(set);
            let left = self.groups(node.left, group_of);
            let right = self.groups(node.right, group_of);
            let (mut i, mut j) = (0usize, 0usize);
            while i < left.len() || j < right.len() {
                if j >= right.len() || (i < left.len() && left[i].0 < right[j].0) {
                    result.push(left[i]);
                    i += 1;
                } else if i >= left.len() || right[j].0 < left[i].0 {
                    result.push(right[j]);
                    j += 1;
                } else {
                    let both = self.make(node.bit, left[i].1, right[j].1);
                    result.push((left[i].0, both));
                    i += 1;
                    j += 1;
                }
            }
        }
        let result: std::sync::Arc<[(u32, SetRef)]> = result.into();
        self.group_memo.insert(set, std::sync::Arc::clone(&result));
        result
    }

    /// Splits a set into its members below and from `1 << 30` on.
    pub fn split_high(&self, set: SetRef) -> (SetRef, SetRef) {
        const BIT: u32 = 30 - 6;
        if set == EMPTY {
            return (EMPTY, EMPTY);
        }
        if !is_leaf(set) {
            let node = self.inner_data(set);
            if node.bit == BIT {
                return (node.left, node.right);
            }
        }
        if (self.key(set) >> BIT) & 1 == 0 {
            (set, EMPTY)
        } else {
            (EMPTY, set)
        }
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
    #[test]
    fn w4_sets_insert_contains_difference_agree_with_sets() {
        let mut sets = StateSets::new();
        let mut state = 0x3c6ef372fe94f82bu64;
        for round in 0..2_000 {
            let range = if round % 3 == 0 { 300 } else { 200_000 };
            let model_a = random_set(&mut state, 70, range);
            let model_b = random_set(&mut state, 70, range);
            let direct = sets.from_ids(&mut model_a.iter().copied().collect());
            let mut built = EMPTY;
            for &id in model_a.iter().rev() {
                let before = built;
                built = sets.insert(built, id);
                assert_ne!(built, before);
                assert_eq!(sets.insert(built, id), built);
            }
            assert_eq!(built, direct);
            for probe in 0..40u64 {
                let id = (next(&mut state) % range) as u32;
                assert_eq!(sets.contains(direct, id), model_a.contains(&id), "{probe}");
            }
            for &id in &model_a {
                assert!(sets.contains(direct, id));
            }
            let b = sets.from_ids(&mut model_b.iter().copied().collect());
            let expected: BTreeSet<u32> = model_a.difference(&model_b).copied().collect();
            let expected_ref = sets.from_ids(&mut expected.iter().copied().collect());
            assert_eq!(sets.difference(direct, b), expected_ref);
            let both = sets.union(direct, b);
            assert_eq!(sets.difference(both, b), expected_ref);
            assert!(sets.is_subset(expected_ref, direct));
            assert_eq!(sets.is_subset(direct, b), model_a.is_subset(&model_b));
        }
    }

    #[test]
    fn w6_sets_table_image_groups_and_split_agree_with_members() {
        const HIGH: u32 = 1 << 30;
        let mut sets = StateSets::new();
        let mut state = 0xa54ff53a5f1d36f1u64;
        let range = 5_000u64;
        let mut models: Vec<BTreeSet<u32>> = Vec::new();
        let mut table: Vec<SetRef> = Vec::new();
        let mut group_of: Vec<u32> = Vec::new();
        for _ in 0..range {
            let mut model = random_set(&mut state, 4, range);
            for _ in 0..next(&mut state) % 3 {
                model.insert(HIGH + (next(&mut state) % 500) as u32);
            }
            table.push(sets.from_ids(&mut model.iter().copied().collect()));
            models.push(model);
            group_of.push((next(&mut state) % 7) as u32);
        }
        for round in 0..1_000 {
            if round % 100 == 99 {
                // forgets the memos; the table entries are the roots
                sets.collect_garbage(&mut table.iter().copied());
            }
            let model = random_set(&mut state, 90, range);
            let set = sets.from_ids(&mut model.iter().copied().collect());
            let expected: BTreeSet<u32> =
                model.iter().flat_map(|q| models[*q as usize].iter().copied()).collect();
            let image = sets.image_of_table(set, &table);
            assert_eq!(members(&sets, image), expected.iter().copied().collect::<Vec<_>>());
            let (low, high) = sets.split_high(image);
            assert_eq!(
                members(&sets, low),
                expected.iter().copied().filter(|id| *id < HIGH).collect::<Vec<_>>()
            );
            assert_eq!(
                members(&sets, high),
                expected.iter().copied().filter(|id| *id >= HIGH).collect::<Vec<_>>()
            );
            let groups = sets.groups(set, &group_of);
            let got: Vec<(u32, Vec<u32>)> =
                groups.iter().map(|(g, s)| (*g, members(&sets, *s))).collect();
            let mut want: Vec<(u32, Vec<u32>)> = Vec::new();
            for g in 1..7 {
                let part: Vec<u32> =
                    model.iter().copied().filter(|q| group_of[*q as usize] == g).collect();
                if !part.is_empty() {
                    want.push((g, part));
                }
            }
            assert_eq!(got, want);
        }
    }

    #[test]
    fn w4_sets_collect_garbage_keeps_roots_and_reuses_slots() {
        let mut sets = StateSets::new();
        let mut state = 0xbb67ae8584caa73bu64;
        let mut kept: Vec<(SetRef, BTreeSet<u32>)> = Vec::new();
        for round in 0..6 {
            for _ in 0..300 {
                let model = random_set(&mut state, 50, 20_000);
                let set = sets.from_ids(&mut model.iter().copied().collect());
                if next(&mut state) % 4 == 0 {
                    kept.push((set, model));
                }
            }
            let before = sets.live_nodes();
            sets.collect_garbage(&mut kept.iter().map(|item| item.0));
            assert!(sets.live_nodes() <= before, "round {round}");
            for (set, model) in &kept {
                assert_eq!(members(&sets, *set), model.iter().copied().collect::<Vec<_>>());
                // hash-consing still finds the kept nodes
                assert_eq!(sets.from_ids(&mut model.iter().copied().collect()), *set);
            }
            let a = kept[0].0;
            let b = kept[kept.len() - 1].0;
            let expected: BTreeSet<u32> = kept[0].1.union(&kept[kept.len() - 1].1).copied().collect();
            let union = sets.union(a, b);
            assert_eq!(members(&sets, union), expected.iter().copied().collect::<Vec<_>>());
        }
        let live = sets.live_nodes();
        sets.collect_garbage(&mut std::iter::empty());
        assert_eq!(sets.live_nodes(), 0);
        assert!(live > 0);
    }
}
