//! Regular languages of untagged XML strings: the value sets of
//! `xsd:pattern`, `xsd:length`, `xsd:minLength` and `xsd:maxLength` over
//! `xsd:string`, and their Boolean combinations (docs/DATATYPES.md,
//! "Pattern and length facets").
//!
//! Length constraints are represented arithmetically as canonical disjoint
//! intervals of character lengths (`LenSet`), never as linear automata of
//! `N` states. A general language is represented in length-partitioned form
//!
//! ```text
//! L = ⋃_i (dfa_i ∩ { w ∈ Σ_XML* : |w| ∈ lens_i })
//! ```
//!
//! where the `lens_i` are pairwise disjoint non-empty `LenSet`s and each
//! `dfa_i` is either `SliceDfa::All` (all XML strings of those lengths, zero
//! automaton states) or a minimal canonical complete DFA over Unicode code
//! points (state 0 = non-XML sink, state 1 = start). Emptiness, inclusion,
//! disjointness, witnesses, cardinality, and enumeration of a pattern DFA
//! restricted to an arbitrary length set are decided exactly via the DFA's
//! ultimately periodic length spectrum and saturating-semiring transition
//! counting, without ever materializing a length automaton.
//!
//! Everything here is exact or refuses: a pattern this module cannot compile
//! within its bounds, or whose automaton disagrees with the regex matcher on
//! a sample word, has no language (`None`), and the caller publishes the
//! range as not represented.
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::{Arc, Mutex, OnceLock};

/// Bound on the states of one nondeterministic automaton.
const MAX_NFA: usize = 60_000;
/// Bound on the states of one deterministic automaton or product.
const MAX_DFA: usize = 30_000;
/// Bound on steps of unary-NFA length-spectrum determinization.
const MAX_LEN_STEPS: usize = 65_536;
/// Bound on materialized witness / enumeration word length.
const MAX_WITNESS_LEN: u64 = 100_000;
/// Sentinel upper endpoint representing `+∞` in `LenSet`.
const INF: u64 = u64::MAX;

/// Sorted, disjoint, non-adjacent inclusive ranges of code points.
type Set = Vec<(u32, u32)>;

const XML_CHARS: [(u32, u32); 5] = [
    (0x9, 0xA),
    (0xD, 0xD),
    (0x20, 0xD7FF),
    (0xE000, 0xFFFD),
    (0x10000, 0x10FFFF),
];

const fn xml_alpha_size() -> u128 {
    let mut total = 0u128;
    let mut i = 0;
    while i < XML_CHARS.len() {
        let (lo, hi) = XML_CHARS[i];
        total += (hi - lo + 1) as u128;
        i += 1;
    }
    total
}

const XML_ALPHA: u128 = xml_alpha_size();

fn pow_u128_sat(mut base: u128, mut exp: u32) -> u128 {
    let mut acc = 1u128;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = acc.saturating_mul(base);
            if acc == u128::MAX {
                return u128::MAX;
            }
        }
        exp >>= 1;
        if exp > 0 {
            base = base.saturating_mul(base);
        }
    }
    acc
}

fn normalize(mut set: Set) -> Set {
    set.sort();
    let mut out: Set = Vec::new();
    for (lo, hi) in set {
        match out.last_mut() {
            Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
            _ => out.push((lo, hi)),
        }
    }
    out
}

fn intersect(a: &Set, b: &[(u32, u32)]) -> Set {
    let mut out = Vec::new();
    for &(alo, ahi) in a {
        for &(blo, bhi) in b {
            let (lo, hi) = (alo.max(blo), ahi.min(bhi));
            if lo <= hi {
                out.push((lo, hi));
            }
        }
    }
    normalize(out)
}

/// The XML characters outside `set`.
fn negate(set: &Set) -> Set {
    let mut out = Vec::new();
    for &(lo, hi) in &XML_CHARS {
        let mut at = lo;
        for &(slo, shi) in set {
            if shi < at || slo > hi {
                continue;
            }
            if slo > at {
                out.push((at, slo - 1));
            }
            at = shi + 1;
            if at > hi {
                break;
            }
        }
        if at <= hi {
            out.push((at, hi));
        }
    }
    normalize(out)
}

#[derive(Clone, Debug)]
enum Re {
    Set(Set),
    Cat(Vec<Re>),
    Alt(Vec<Re>),
    Rep(Box<Re>, u32, Option<u32>),
}

/// The characters of a class atom (`[...]`, an escape, `.`), read off the
/// regex matcher itself so that the two cannot disagree. Cached per atom.
fn atom_set(atom: &str) -> Option<Set> {
    static CACHE: OnceLock<Mutex<HashMap<String, Option<Set>>>> = OnceLock::new();
    let cache = CACHE.get_or_init(Default::default);
    if let Some(found) = cache.lock().unwrap().get(atom) {
        return found.clone();
    }
    let computed = (|| {
        let regex = oxixml_regex::Regex::xsd(atom).ok()?;
        let mut set: Set = Vec::new();
        let mut buffer = [0u8; 4];
        for &(lo, hi) in &XML_CHARS {
            for code in lo..=hi {
                let Some(c) = char::from_u32(code) else { continue };
                if regex.try_is_match(c.encode_utf8(&mut buffer)).ok()? {
                    match set.last_mut() {
                        Some(last) if last.1 + 1 == code => last.1 = code,
                        _ => set.push((code, code)),
                    }
                }
            }
        }
        Some(set)
    })();
    cache.lock().unwrap().insert(atom.to_string(), computed.clone());
    computed
}

struct RegexParser<'a> {
    chars: Vec<char>,
    at: usize,
    source: &'a str,
}

impl RegexParser<'_> {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.at).copied()
    }

    fn text(&self, from: usize, to: usize) -> String {
        self.chars[from..to].iter().collect()
    }

    fn regexp(&mut self) -> Option<Re> {
        let mut branches = vec![self.branch()?];
        while self.peek() == Some('|') {
            self.at += 1;
            branches.push(self.branch()?);
        }
        Some(if branches.len() == 1 { branches.pop()? } else { Re::Alt(branches) })
    }

    fn branch(&mut self) -> Option<Re> {
        let mut pieces = Vec::new();
        while let Some(c) = self.peek() {
            if c == '|' || c == ')' {
                break;
            }
            let atom = self.atom()?;
            pieces.push(self.quantified(atom)?);
        }
        Some(Re::Cat(pieces))
    }

    fn quantified(&mut self, atom: Re) -> Option<Re> {
        let (min, max) = match self.peek() {
            Some('?') => (0, Some(1)),
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('{') => {
                let start = self.at + 1;
                let end = start + self.chars[start..].iter().position(|&c| c == '}')?;
                let text = self.text(start, end);
                self.at = end;
                let number = |s: &str| {
                    (!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                        .then(|| s.parse::<u32>().ok())
                        .flatten()
                };
                match text.split_once(',') {
                    None => {
                        let n = number(&text)?;
                        (n, Some(n))
                    }
                    Some((lo, "")) => (number(lo)?, None),
                    Some((lo, hi)) => (number(lo)?, Some(number(hi)?)),
                }
            }
            _ => return Some(atom),
        };
        self.at += 1;
        if max.is_some_and(|max| max < min) {
            return None;
        }
        Some(Re::Rep(Box::new(atom), min, max))
    }

    /// The end (exclusive) of the bracket expression that opens at `open`.
    fn bracket_end(&self, open: usize) -> Option<usize> {
        let mut depth = 0usize;
        let mut at = open;
        while at < self.chars.len() {
            match self.chars[at] {
                '\\' => at += 1,
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(at + 1);
                    }
                }
                _ => {}
            }
            at += 1;
        }
        None
    }

    fn atom(&mut self) -> Option<Re> {
        let start = self.at;
        let c = self.peek()?;
        match c {
            '(' => {
                self.at += 1;
                if self.peek() == Some('?') {
                    return None; // not XSD
                }
                let inner = self.regexp()?;
                if self.peek() != Some(')') {
                    return None;
                }
                self.at += 1;
                Some(inner)
            }
            '[' => {
                self.at = self.bracket_end(start)?;
                Some(Re::Set(atom_set(&self.text(start, self.at))?))
            }
            '\\' => {
                let escaped = *self.chars.get(start + 1)?;
                self.at = start + 2;
                if matches!(escaped, 'p' | 'P') {
                    if self.peek() != Some('{') {
                        return None;
                    }
                    self.at += self.chars[self.at..].iter().position(|&c| c == '}')? + 1;
                }
                let single = match escaped {
                    'n' => Some('\n'),
                    'r' => Some('\r'),
                    't' => Some('\t'),
                    '\\' | '|' | '.' | '?' | '*' | '+' | '(' | ')' | '{' | '}' | '-' | '[' | ']' | '^' => {
                        Some(escaped)
                    }
                    _ => None,
                };
                match single {
                    Some(c) => Some(Re::Set(vec![(c as u32, c as u32)])),
                    None => Some(Re::Set(atom_set(&self.text(start, self.at))?)),
                }
            }
            '.' => {
                self.at += 1;
                Some(Re::Set(negate(&vec![(0xA, 0xA), (0xD, 0xD)])))
            }
            '?' | '*' | '+' | ')' | '|' | ']' | '{' | '}' => None,
            _ => {
                self.at += 1;
                Some(Re::Set(intersect(&vec![(c as u32, c as u32)], &XML_CHARS)))
            }
        }
    }
}

fn parse_regex(pattern: &str) -> Option<Re> {
    let mut parser = RegexParser { chars: pattern.chars().collect(), at: 0, source: pattern };
    let re = parser.regexp()?;
    let _ = parser.source;
    (parser.at == parser.chars.len()).then_some(re)
}

#[derive(Default)]
struct Nfa {
    eps: Vec<Vec<u32>>,
    edges: Vec<Vec<(Set, u32)>>,
}

impl Nfa {
    fn state(&mut self) -> Option<u32> {
        if self.eps.len() >= MAX_NFA {
            return None;
        }
        self.eps.push(Vec::new());
        self.edges.push(Vec::new());
        Some(self.eps.len() as u32 - 1)
    }

    /// Add `re` between `from` and a fresh end state, which is returned.
    fn add(&mut self, re: &Re, from: u32) -> Option<u32> {
        match re {
            Re::Set(set) => {
                let to = self.state()?;
                if !set.is_empty() {
                    self.edges[from as usize].push((set.clone(), to));
                }
                Some(to)
            }
            Re::Cat(parts) => {
                let mut at = from;
                for part in parts {
                    at = self.add(part, at)?;
                }
                Some(at)
            }
            Re::Alt(branches) => {
                let to = self.state()?;
                for branch in branches {
                    let start = self.state()?;
                    self.eps[from as usize].push(start);
                    let end = self.add(branch, start)?;
                    self.eps[end as usize].push(to);
                }
                Some(to)
            }
            Re::Rep(inner, min, max) => {
                let mut at = from;
                for _ in 0..*min {
                    at = self.add(inner, at)?;
                }
                match max {
                    None => {
                        let hub = self.state()?;
                        self.eps[at as usize].push(hub);
                        let end = self.add(inner, hub)?;
                        self.eps[end as usize].push(hub);
                        Some(hub)
                    }
                    Some(max) => {
                        let to = self.state()?;
                        self.eps[at as usize].push(to);
                        for _ in *min..*max {
                            at = self.add(inner, at)?;
                            self.eps[at as usize].push(to);
                        }
                        Some(to)
                    }
                }
            }
        }
    }
}

/// Canonical set of non-negative string lengths as sorted, disjoint,
/// non-adjacent inclusive intervals `[lo, hi]`. `hi == INF` is `+∞`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct LenSet(Vec<(u64, u64)>);

impl LenSet {
    fn empty() -> Self {
        LenSet(Vec::new())
    }

    fn all() -> Self {
        LenSet(vec![(0, INF)])
    }

    fn range(min: u32, max: Option<u32>) -> Self {
        if let Some(hi) = max {
            if hi < min {
                return Self::empty();
            }
        }
        LenSet(vec![(u64::from(min), max.map_or(INF, u64::from))])
    }

    fn from_intervals(mut ivs: Vec<(u64, u64)>) -> Self {
        ivs.retain(|&(lo, hi)| lo <= hi);
        ivs.sort_unstable();
        let mut out: Vec<(u64, u64)> = Vec::with_capacity(ivs.len());
        for (lo, hi) in ivs {
            match out.last_mut() {
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => out.push((lo, hi)),
            }
        }
        LenSet(out)
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn is_all(&self) -> bool {
        self.0.as_slice() == [(0, INF)]
    }

    fn is_unbounded(&self) -> bool {
        self.0.last().is_some_and(|&(_, hi)| hi == INF)
    }

    fn min_len(&self) -> Option<u64> {
        self.0.first().map(|&(lo, _)| lo)
    }

    fn max_len(&self) -> Option<u64> {
        self.0.last().map(|&(_, hi)| hi)
    }

    fn contains(&self, len: u64) -> bool {
        let idx = self.0.partition_point(|&(lo, _)| lo <= len);
        idx > 0 && len <= self.0[idx - 1].1
    }

    fn intersect(&self, other: &Self) -> Self {
        let mut out = Vec::new();
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.0.len() && j < other.0.len() {
            let (alo, ahi) = self.0[i];
            let (blo, bhi) = other.0[j];
            let lo = alo.max(blo);
            let hi = ahi.min(bhi);
            if lo <= hi {
                out.push((lo, hi));
            }
            if ahi < bhi {
                i += 1;
            } else {
                j += 1;
            }
        }
        LenSet(out)
    }

    fn union(&self, other: &Self) -> Self {
        let mut ivs = Vec::with_capacity(self.0.len() + other.0.len());
        ivs.extend_from_slice(&self.0);
        ivs.extend_from_slice(&other.0);
        Self::from_intervals(ivs)
    }

    fn is_subset_of(&self, other: &Self) -> bool {
        let mut j = 0usize;
        for &(alo, ahi) in &self.0 {
            while j < other.0.len() && other.0[j].1 < alo {
                j += 1;
            }
            if j >= other.0.len() || other.0[j].0 > alo || other.0[j].1 < ahi {
                return false;
            }
        }
        true
    }

    fn is_disjoint(&self, other: &Self) -> bool {
        let (mut i, mut j) = (0usize, 0usize);
        while i < self.0.len() && j < other.0.len() {
            let (alo, ahi) = self.0[i];
            let (blo, bhi) = other.0[j];
            if alo.max(blo) <= ahi.min(bhi) {
                return false;
            }
            if ahi < bhi {
                i += 1;
            } else {
                j += 1;
            }
        }
        true
    }

    /// Exact number of XML strings whose lengths lie in `self`, saturating at `u128::MAX`.
    fn size_xml_strings(&self) -> u128 {
        let mut total = 0u128;
        for &(lo, hi) in &self.0 {
            // XML_ALPHA > 10^6, so XML_ALPHA^7 > 10^42 > u128::MAX (~3.4e38).
            if hi >= 7 {
                return u128::MAX;
            }
            for len in lo..=hi {
                total = total.saturating_add(pow_u128_sat(XML_ALPHA, len as u32));
                if total == u128::MAX {
                    return u128::MAX;
                }
            }
        }
        total
    }
}

/// Ultimately periodic length spectrum `{ |w| : w ∈ L(D) }` of a DFA:
/// - for `len < mu`: `len` is accepted iff `accepted[len]`
/// - for `len >= mu`: `len` is accepted iff `accepted[mu + (len - mu) % period]`
#[derive(Clone, Debug)]
struct LengthSpectrum {
    mu: u64,
    period: u64,
    accepted: Vec<bool>,
    cycle_has_accept: bool,
}

impl LengthSpectrum {
    fn is_finite(&self) -> bool {
        !self.cycle_has_accept
    }

    fn finite_len_set(&self) -> Option<LenSet> {
        if !self.is_finite() {
            return None;
        }
        let mut ivs = Vec::new();
        let mut start: Option<u64> = None;
        for (i, &acc) in self.accepted.iter().take(self.mu as usize).enumerate() {
            let l = i as u64;
            match (start, acc) {
                (None, true) => start = Some(l),
                (Some(s), false) => {
                    ivs.push((s, l - 1));
                    start = None;
                }
                _ => {}
            }
        }
        if let Some(s) = start {
            ivs.push((s, self.mu - 1));
        }
        Some(LenSet(ivs))
    }

    fn min_len_in(&self, ls: &LenSet) -> Option<u64> {
        for &(lo, hi) in &ls.0 {
            if self.mu > 0 && lo < self.mu {
                let prefix_hi = hi.min(self.mu - 1);
                for l in lo..=prefix_hi {
                    if self.accepted[l as usize] {
                        return Some(l);
                    }
                }
            }
            if hi >= self.mu && self.cycle_has_accept {
                let start = lo.max(self.mu);
                let span = if hi == INF {
                    self.period
                } else {
                    (hi - start).saturating_add(1).min(self.period)
                };
                let base_rem = (start - self.mu) % self.period;
                for offset in 0..span {
                    let rem = (base_rem + offset) % self.period;
                    if self.accepted[(self.mu + rem) as usize] {
                        return start.checked_add(offset);
                    }
                }
            }
        }
        None
    }

    fn intersects(&self, ls: &LenSet) -> bool {
        self.min_len_in(ls).is_some()
    }
}

/// Complete deterministic automaton over XML code points, minimal and
/// canonically numbered (state 0 = non-XML sink, state 1 = start).
#[derive(Debug)]
struct Dfa {
    /// Class `i` holds the code points `starts[i] .. starts[i + 1]` (the
    /// last one ends at 0x110000). `starts[0]` is 0.
    starts: Vec<u32>,
    /// `states × classes`, row-major. State 0 is the sink, state 1 the start.
    trans: Vec<u32>,
    accept: Vec<bool>,
    /// Cached states from which an accepting state is reachable.
    live_cache: OnceLock<Vec<bool>>,
    /// Cached exact length spectrum of `L(self)`.
    spectrum: OnceLock<Option<LengthSpectrum>>,
    /// Cached exact length spectrum of `Σ_XML* \ L(self)`.
    comp_spectrum: OnceLock<Option<LengthSpectrum>>,
}

impl PartialEq for Dfa {
    fn eq(&self, other: &Self) -> bool {
        self.starts == other.starts && self.trans == other.trans && self.accept == other.accept
    }
}

impl Eq for Dfa {}

fn class_starts(points: impl IntoIterator<Item = u32>) -> Vec<u32> {
    let mut starts: BTreeSet<u32> = points.into_iter().filter(|&p| p < 0x110000).collect();
    starts.insert(0);
    for &(lo, hi) in &XML_CHARS {
        starts.insert(lo);
        starts.insert(hi + 1);
    }
    starts.remove(&0x110000);
    starts.into_iter().collect()
}

fn is_xml(code: u32) -> bool {
    XML_CHARS.iter().any(|&(lo, hi)| lo <= code && code <= hi)
}

impl Dfa {
    fn new(starts: Vec<u32>, trans: Vec<u32>, accept: Vec<bool>) -> Self {
        Dfa {
            starts,
            trans,
            accept,
            live_cache: OnceLock::new(),
            spectrum: OnceLock::new(),
            comp_spectrum: OnceLock::new(),
        }
    }

    fn classes(&self) -> usize {
        self.starts.len()
    }

    fn states(&self) -> usize {
        self.accept.len()
    }

    fn class_of(&self, code: u32) -> usize {
        self.starts.partition_point(|&start| start <= code) - 1
    }

    fn class_size(&self, class: usize) -> u128 {
        let end = self.starts.get(class + 1).copied().unwrap_or(0x110000);
        (end - self.starts[class]) as u128
    }

    fn step(&self, state: u32, class: usize) -> u32 {
        self.trans[state as usize * self.classes() + class]
    }

    fn contains(&self, word: &str) -> bool {
        let mut state = 1u32;
        for c in word.chars() {
            state = self.step(state, self.class_of(c as u32));
        }
        self.accept[state as usize]
    }

    /// Exact complement over `Σ_XML*`: preserves minimality and canonical numbering
    /// because sink 0 stays rejecting and Myhill-Nerode classes on `1..` are invariant.
    fn complement(&self) -> Dfa {
        let mut accept = self.accept.clone();
        for a in accept.iter_mut().skip(1) {
            *a = !*a;
        }
        Dfa::new(self.starts.clone(), self.trans.clone(), accept)
    }

    /// Determinize `nfa` from `start` to `end`.
    fn from_nfa(nfa: &Nfa, start: u32, end: u32) -> Option<Dfa> {
        let starts = class_starts(
            nfa.edges
                .iter()
                .flatten()
                .flat_map(|(set, _)| set.iter().flat_map(|&(lo, hi)| [lo, hi + 1])),
        );
        let closure = |seed: Vec<u32>| -> Vec<u32> {
            let mut seen: BTreeSet<u32> = seed.iter().copied().collect();
            let mut stack = seed;
            while let Some(state) = stack.pop() {
                for &next in &nfa.eps[state as usize] {
                    if seen.insert(next) {
                        stack.push(next);
                    }
                }
            }
            seen.into_iter().collect()
        };
        let mut ids: HashMap<Vec<u32>, u32> = HashMap::new();
        let mut subsets: Vec<Vec<u32>> = vec![Vec::new(), closure(vec![start])];
        ids.insert(subsets[1].clone(), 1);
        let mut trans: Vec<u32> = vec![0; starts.len()];
        let mut at = 1usize;
        while at < subsets.len() {
            let subset = subsets[at].clone();
            for (class, &code) in starts.iter().enumerate() {
                let target = if !is_xml(code) {
                    0
                } else {
                    let mut moved: Vec<u32> = Vec::new();
                    for &state in &subset {
                        for (set, to) in &nfa.edges[state as usize] {
                            if set.iter().any(|&(lo, hi)| lo <= code && code <= hi) {
                                moved.push(*to);
                            }
                        }
                    }
                    let moved = closure(moved);
                    match ids.get(&moved) {
                        Some(&id) => id,
                        None => {
                            if subsets.len() >= MAX_DFA {
                                return None;
                            }
                            let id = subsets.len() as u32;
                            ids.insert(moved.clone(), id);
                            subsets.push(moved);
                            id
                        }
                    }
                };
                if trans.len() < (at + 1) * starts.len() {
                    trans.resize((at + 1) * starts.len(), 0);
                }
                trans[at * starts.len() + class] = target;
            }
            at += 1;
        }
        trans.resize(subsets.len() * starts.len(), 0);
        let accept = subsets
            .iter()
            .enumerate()
            .map(|(id, subset)| id != 0 && subset.binary_search(&end).is_ok())
            .collect();
        Some(Dfa::new(starts, trans, accept).minimized())
    }

    /// Minimal canonical DFA of the same language using Hopcroft's O(c·n log n)
    /// partition refinement, keeping sink 0 in its own block.
    fn minimized(&self) -> Dfa {
        let n = self.states();
        let classes = self.classes();

        // Restrict to states reachable from start 1, plus sink 0.
        let mut reachable = vec![false; n];
        reachable[0] = true;
        reachable[1] = true;
        let mut bfs = VecDeque::from([1usize]);
        while let Some(s) = bfs.pop_front() {
            for c in 0..classes {
                let t = self.step(s as u32, c) as usize;
                if !reachable[t] {
                    reachable[t] = true;
                    bfs.push_back(t);
                }
            }
        }

        // Initial partition: {0}, reachable non-sink rejecting, reachable non-sink accepting.
        let mut blocks: Vec<Vec<u32>> = Vec::new();
        let mut block_of: Vec<usize> = vec![usize::MAX; n];
        blocks.push(vec![0]);
        block_of[0] = 0;

        let mut rej = Vec::new();
        let mut acc = Vec::new();
        for s in 1..n {
            if !reachable[s] {
                continue;
            }
            if self.accept[s] {
                acc.push(s as u32);
            } else {
                rej.push(s as u32);
            }
        }
        if !rej.is_empty() {
            let b = blocks.len();
            for &s in &rej {
                block_of[s as usize] = b;
            }
            blocks.push(rej);
        }
        if !acc.is_empty() {
            let b = blocks.len();
            for &s in &acc {
                block_of[s as usize] = b;
            }
            blocks.push(acc);
        }

        // Reverse transition table over reachable states: inv[class][target] -> sources.
        let mut inv: Vec<Vec<Vec<u32>>> = vec![vec![Vec::new(); n]; classes];
        for s in 0..n {
            if !reachable[s] {
                continue;
            }
            for c in 0..classes {
                let t = self.step(s as u32, c) as usize;
                inv[c][t].push(s as u32);
            }
        }

        // Hopcroft worklist: seed with all initial blocks (at most 3).
        let mut worklist: Vec<usize> = (0..blocks.len()).collect();
        let mut in_worklist: Vec<bool> = vec![true; blocks.len()];
        let mut split_buf: Vec<Vec<u32>> = vec![Vec::new(); blocks.len()];
        let mut touched: Vec<usize> = Vec::new();
        let mut in_hit: Vec<bool> = vec![false; n];

        while let Some(splitter) = worklist.pop() {
            in_worklist[splitter] = false;
            let splitter_states = blocks[splitter].clone();
            for c in 0..classes {
                for &t in &splitter_states {
                    for &u in &inv[c][t as usize] {
                        let b = block_of[u as usize];
                        if split_buf[b].is_empty() {
                            touched.push(b);
                        }
                        split_buf[b].push(u);
                    }
                }
                for b in touched.drain(..) {
                    let hit = std::mem::take(&mut split_buf[b]);
                    if hit.len() == blocks[b].len() {
                        continue;
                    }
                    for &u in &hit {
                        in_hit[u as usize] = true;
                    }
                    let mut stay = Vec::with_capacity(blocks[b].len() - hit.len());
                    for &u in &blocks[b] {
                        if !in_hit[u as usize] {
                            stay.push(u);
                        }
                    }
                    for &u in &hit {
                        in_hit[u as usize] = false;
                    }
                    // Keep the larger half in `b`, move the smaller half to `new_b`.
                    let (keep, moved) = if hit.len() <= stay.len() {
                        (stay, hit)
                    } else {
                        (hit, stay)
                    };
                    let new_b = blocks.len();
                    for &u in &moved {
                        block_of[u as usize] = new_b;
                    }
                    blocks[b] = keep;
                    blocks.push(moved);
                    split_buf.push(Vec::new());
                    // Whether `b` is already in worklist or not, adding the smaller
                    // half `new_b` preserves the Hopcroft invariant.
                    in_worklist.push(true);
                    worklist.push(new_b);
                }
            }
        }

        // Canonical numbering: sink 0, start 1, then breadth-first by class.
        let mut number: Vec<Option<u32>> = vec![None; blocks.len()];
        number[block_of[0]] = Some(0);
        let mut order: Vec<usize> = vec![0];
        let mut queue: VecDeque<usize> = VecDeque::new();
        if block_of[1] == block_of[0] {
            unreachable!("the start state accepts or rejects valid words; the sink has its own block");
        }
        number[block_of[1]] = Some(1);
        order.push(1);
        queue.push_back(1);
        while let Some(state) = queue.pop_front() {
            for class in 0..classes {
                let target = self.step(state as u32, class) as usize;
                let tb = block_of[target];
                if number[tb].is_none() {
                    number[tb] = Some(order.len() as u32);
                    order.push(target);
                    queue.push_back(target);
                }
            }
        }

        // Merge adjacent classes with equal columns.
        let column = |class: usize| -> Vec<u32> {
            order
                .iter()
                .map(|&state| number[block_of[self.step(state as u32, class) as usize]].unwrap())
                .collect()
        };
        let mut starts: Vec<u32> = Vec::new();
        let mut columns: Vec<Vec<u32>> = Vec::new();
        for class in 0..classes {
            let current = column(class);
            if columns.last() != Some(&current) {
                starts.push(self.starts[class]);
                columns.push(current);
            }
        }
        let mut trans = Vec::with_capacity(order.len() * starts.len());
        for row in 0..order.len() {
            for col in &columns {
                trans.push(col[row]);
            }
        }
        let accept = order.iter().map(|&state| self.accept[state]).collect();
        Dfa::new(starts, trans, accept)
    }

    /// States from which an accepting state is reachable (with an arbitrary accept vector).
    fn live_with(&self, accept: &[bool]) -> Vec<bool> {
        let classes = self.classes();
        let mut reverse: Vec<Vec<u32>> = vec![Vec::new(); self.states()];
        for state in 0..self.states() {
            for class in 0..classes {
                reverse[self.step(state as u32, class) as usize].push(state as u32);
            }
        }
        let mut live = accept.to_vec();
        let mut stack: Vec<u32> = (0..self.states() as u32)
            .filter(|&state| live[state as usize])
            .collect();
        while let Some(state) = stack.pop() {
            for &previous in &reverse[state as usize] {
                if !live[previous as usize] {
                    live[previous as usize] = true;
                    stack.push(previous);
                }
            }
        }
        live
    }

    fn live(&self) -> &[bool] {
        self.live_cache
            .get_or_init(|| self.live_with(&self.accept))
            .as_slice()
    }

    fn is_empty(&self) -> bool {
        !self.live()[1]
    }

    /// If this minimal canonical DFA depends ONLY on word length and its
    /// accepted lengths form a finite union of intervals (`LenSet`), return it.
    fn as_pure_length_set(&self) -> Option<LenSet> {
        if self.is_empty() {
            return Some(LenSet::empty());
        }
        if self.states() == 2 && self.accept[1] {
            return Some(LenSet::all());
        }
        // Check that all XML classes agree on every state >= 1.
        let xml_classes: Vec<usize> = (0..self.classes())
            .filter(|&c| is_xml(self.starts[c]))
            .collect();
        let first = *xml_classes.first()?;
        for state in 1..self.states() {
            let expected = self.step(state as u32, first);
            for &c in &xml_classes[1..] {
                if self.step(state as u32, c) != expected {
                    return None;
                }
            }
        }
        // Deterministic unary chain from state 1.
        let mut seen: Vec<Option<usize>> = vec![None; self.states()];
        let mut chain: Vec<u32> = Vec::new();
        let mut cur = 1u32;
        let mu = loop {
            if let Some(pos) = seen[cur as usize] {
                break pos;
            }
            seen[cur as usize] = Some(chain.len());
            chain.push(cur);
            cur = self.step(cur, first);
        };
        let period = chain.len() - mu;
        if period != 1 {
            // Periodic length language (period >= 2) is not a finite union of intervals.
            return None;
        }
        let mut ivs = Vec::new();
        for (i, &s) in chain.iter().take(mu).enumerate() {
            if self.accept[s as usize] {
                let l = i as u64;
                ivs.push((l, l));
            }
        }
        if self.accept[chain[mu] as usize] {
            ivs.push((mu as u64, INF));
        }
        Some(LenSet::from_intervals(ivs))
    }

    fn compute_spectrum(&self, inverted: bool) -> Option<LengthSpectrum> {
        let accept: Vec<bool> = if inverted {
            self.accept
                .iter()
                .enumerate()
                .map(|(i, &a)| i != 0 && !a)
                .collect()
        } else {
            self.accept.clone()
        };
        let live = self.live_with(&accept);
        if !live[1] {
            return Some(LengthSpectrum {
                mu: 0,
                period: 1,
                accepted: vec![false],
                cycle_has_accept: false,
            });
        }
        // Compact live states to 0..k, with live_id[1] = start.
        let mut live_id: Vec<usize> = vec![usize::MAX; self.states()];
        let mut live_states: Vec<usize> = Vec::new();
        for s in 1..self.states() {
            if live[s] {
                live_id[s] = live_states.len();
                live_states.push(s);
            }
        }
        let k = live_states.len();
        let words = k.div_ceil(64);
        let mut accept_bits = vec![0u64; words];
        for (idx, &s) in live_states.iter().enumerate() {
            if accept[s] {
                accept_bits[idx / 64] |= 1u64 << (idx % 64);
            }
        }
        let xml_classes: Vec<usize> = (0..self.classes())
            .filter(|&c| is_xml(self.starts[c]))
            .collect();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
        for (idx, &s) in live_states.iter().enumerate() {
            for &c in &xml_classes {
                let t = self.step(s as u32, c) as usize;
                let tid = live_id[t];
                if tid != usize::MAX {
                    adj[idx].push(tid);
                }
            }
            adj[idx].sort_unstable();
            adj[idx].dedup();
        }
        // Fast path: single live state with self-loop.
        if k == 1 && adj[0].as_slice() == [0] && (accept_bits[0] & 1) != 0 {
            return Some(LengthSpectrum {
                mu: 0,
                period: 1,
                accepted: vec![true],
                cycle_has_accept: true,
            });
        }

        let mut cur = vec![0u64; words];
        let start_idx = live_id[1];
        cur[start_idx / 64] |= 1u64 << (start_idx % 64);

        let mut seen: HashMap<Vec<u64>, usize> = HashMap::new();
        let mut acc_hist: Vec<bool> = Vec::new();
        for step in 0..=MAX_LEN_STEPS {
            if let Some(&mu) = seen.get(&cur) {
                let period = (step - mu) as u64;
                let cycle_has_accept = acc_hist[mu..step].iter().any(|&b| b);
                return Some(LengthSpectrum {
                    mu: mu as u64,
                    period,
                    accepted: acc_hist,
                    cycle_has_accept,
                });
            }
            if step == MAX_LEN_STEPS {
                return None;
            }
            seen.insert(cur.clone(), step);
            let is_acc = cur
                .iter()
                .zip(&accept_bits)
                .any(|(&a, &b)| (a & b) != 0);
            acc_hist.push(is_acc);
            let mut next = vec![0u64; words];
            for (wi, &w) in cur.iter().enumerate() {
                let mut bits = w;
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    let u = wi * 64 + tz;
                    for &v in &adj[u] {
                        next[v / 64] |= 1u64 << (v % 64);
                    }
                    bits &= bits - 1;
                }
            }
            cur = next;
        }
        None
    }

    fn length_spectrum(&self) -> Option<&LengthSpectrum> {
        self.spectrum
            .get_or_init(|| self.compute_spectrum(false))
            .as_ref()
    }

    fn complement_length_spectrum(&self) -> Option<&LengthSpectrum> {
        self.comp_spectrum
            .get_or_init(|| self.compute_spectrum(true))
            .as_ref()
    }

    /// Cross-check against the regex matcher on sample words: short words of
    /// the language, and their one-character edits.
    fn agrees_with_matcher(&self, pattern: &str) -> bool {
        let Ok(regex) = oxixml_regex::Regex::xsd(pattern) else { return false };
        let mut samples: Vec<String> = self.sample_words(64);
        let alphabet: Vec<char> = (0..self.classes())
            .filter(|&class| is_xml(self.starts[class]))
            .filter_map(|class| char::from_u32(self.starts[class]))
            .take(48)
            .collect();
        let base = samples.clone();
        for word in base.iter().take(24) {
            let chars: Vec<char> = word.chars().collect();
            for position in 0..=chars.len().min(12) {
                for &c in alphabet.iter().take(12) {
                    let mut edited = chars.clone();
                    edited.insert(position, c);
                    samples.push(edited.iter().collect());
                    if position < chars.len() {
                        let mut replaced = chars.clone();
                        replaced[position] = c;
                        samples.push(replaced.iter().collect());
                    }
                }
                if position < chars.len() {
                    let mut removed = chars.clone();
                    removed.remove(position);
                    samples.push(removed.iter().collect());
                }
            }
        }
        samples.push(String::new());
        samples.extend(alphabet.iter().map(|c| c.to_string()));
        samples
            .iter()
            .all(|word| regex.try_is_match(word).ok() == Some(self.contains(word)))
    }

    /// Up to `limit` words of the language, shortest first.
    fn sample_words(&self, limit: usize) -> Vec<String> {
        let mut out = Vec::new();
        let live = self.live();
        let mut queue: VecDeque<(u32, String)> = VecDeque::from([(1u32, String::new())]);
        let mut budget = 20_000usize;
        while let Some((state, word)) = queue.pop_front() {
            if self.accept[state as usize] {
                out.push(word.clone());
                if out.len() >= limit {
                    break;
                }
            }
            for class in 0..self.classes() {
                let target = self.step(state, class);
                if !live[target as usize] || budget == 0 {
                    continue;
                }
                budget -= 1;
                let Some(c) = char::from_u32(self.starts[class]) else { continue };
                let mut next = word.clone();
                next.push(c);
                queue.push_back((target, next));
            }
        }
        out
    }

    /// The product of `dfas`, with accepting signatures from `signature`.
    fn product(dfas: &[&Dfa], mut signature: impl FnMut(&[bool]) -> u32) -> Option<(Dfa, Vec<u32>)> {
        let starts = class_starts(dfas.iter().flat_map(|dfa| dfa.starts.iter().copied()));
        let maps: Vec<Vec<usize>> = dfas
            .iter()
            .map(|dfa| starts.iter().map(|&code| dfa.class_of(code)).collect())
            .collect();
        let mut ids: HashMap<Vec<u32>, u32> = HashMap::new();
        let mut tuples: Vec<Vec<u32>> = vec![vec![0; dfas.len()], vec![1; dfas.len()]];
        ids.insert(tuples[0].clone(), 0);
        ids.insert(tuples[1].clone(), 1);
        let mut trans: Vec<u32> = vec![0; starts.len()];
        let mut at = 1usize;
        while at < tuples.len() {
            let tuple = tuples[at].clone();
            for class in 0..starts.len() {
                let target: Vec<u32> = dfas
                    .iter()
                    .enumerate()
                    .map(|(index, dfa)| dfa.step(tuple[index], maps[index][class]))
                    .collect();
                let id = match ids.get(&target) {
                    Some(&id) => id,
                    None => {
                        if tuples.len() >= MAX_DFA {
                            if std::env::var_os("KM_DT_AUDIT").is_some() {
                                eprintln!(
                                    "KM_DT_AUDIT product of {} languages over {} states, {} classes: {:?}",
                                    dfas.len(),
                                    MAX_DFA,
                                    starts.len(),
                                    dfas.iter().map(|dfa| dfa.states()).collect::<Vec<_>>()
                                );
                            }
                            return None;
                        }
                        let id = tuples.len() as u32;
                        ids.insert(target.clone(), id);
                        tuples.push(target);
                        id
                    }
                };
                trans.push(id);
            }
            at += 1;
        }
        let mut verdicts = vec![false; dfas.len()];
        let signatures: Vec<u32> = tuples
            .iter()
            .enumerate()
            .map(|(id, tuple)| {
                if id == 0 {
                    return u32::MAX;
                }
                for (index, dfa) in dfas.iter().enumerate() {
                    verdicts[index] = dfa.accept[tuple[index] as usize];
                }
                signature(&verdicts)
            })
            .collect();
        let accept = vec![false; tuples.len()];
        Some((Dfa::new(starts, trans, accept), signatures))
    }

    fn combine(dfas: &[&Dfa], combine: impl Fn(&[bool]) -> bool) -> Option<Dfa> {
        let (mut product, signatures) = Dfa::product(dfas, |verdicts| combine(verdicts) as u32)?;
        product.accept = signatures.iter().map(|&sig| sig == 1).collect();
        Some(product.minimized())
    }

    /// Deduplicated XML character-class index pairs `(ca, cb)` over the
    /// refinement of `self.starts` and `other.starts` in O(|starts_a| + |starts_b|).
    fn merged_xml_classes(&self, other: &Dfa) -> Vec<(usize, usize)> {
        let mut pairs = Vec::with_capacity(self.starts.len() + other.starts.len());
        let (mut ia, mut ib) = (0usize, 0usize);
        let mut pos = 0u32;
        while pos < 0x110000 {
            while ia + 1 < self.starts.len() && self.starts[ia + 1] <= pos {
                ia += 1;
            }
            while ib + 1 < other.starts.len() && other.starts[ib + 1] <= pos {
                ib += 1;
            }
            let next_a = self.starts.get(ia + 1).copied().unwrap_or(0x110000);
            let next_b = other.starts.get(ib + 1).copied().unwrap_or(0x110000);
            let next = next_a.min(next_b);
            if is_xml(pos) {
                pairs.push((ia, ib));
            }
            pos = next;
        }
        pairs.sort_unstable();
        pairs.dedup();
        pairs
    }

    /// Exact length spectrum of a directed graph rooted at node `0` with
    /// accepting flags `accept`. Returns `None` if unary-NFA determinization
    /// exceeds `MAX_LEN_STEPS`.
    fn spectrum_of_graph(adj: &[Vec<usize>], accept: &[bool]) -> Option<LengthSpectrum> {
        let n = adj.len();
        if n == 0 {
            return Some(LengthSpectrum {
                mu: 0,
                period: 1,
                accepted: vec![false],
                cycle_has_accept: false,
            });
        }
        // Backward reachability from accepting nodes to drop dead nodes.
        let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (u, nbrs) in adj.iter().enumerate() {
            for &v in nbrs {
                rev[v].push(u);
            }
        }
        let mut live = accept.to_vec();
        let mut stack: Vec<usize> = (0..n).filter(|&u| live[u]).collect();
        while let Some(u) = stack.pop() {
            for &p in &rev[u] {
                if !live[p] {
                    live[p] = true;
                    stack.push(p);
                }
            }
        }
        if !live[0] {
            return Some(LengthSpectrum {
                mu: 0,
                period: 1,
                accepted: vec![false],
                cycle_has_accept: false,
            });
        }
        let mut live_id = vec![usize::MAX; n];
        let mut live_nodes = Vec::new();
        for u in 0..n {
            if live[u] {
                live_id[u] = live_nodes.len();
                live_nodes.push(u);
            }
        }
        let k = live_nodes.len();
        let words = k.div_ceil(64);
        let mut accept_bits = vec![0u64; words];
        let mut ladj: Vec<Vec<usize>> = vec![Vec::new(); k];
        for (idx, &u) in live_nodes.iter().enumerate() {
            if accept[u] {
                accept_bits[idx / 64] |= 1u64 << (idx % 64);
            }
            for &v in &adj[u] {
                let vid = live_id[v];
                if vid != usize::MAX {
                    ladj[idx].push(vid);
                }
            }
            ladj[idx].sort_unstable();
            ladj[idx].dedup();
        }
        let mut cur = vec![0u64; words];
        let start = live_id[0];
        cur[start / 64] |= 1u64 << (start % 64);
        let mut seen: HashMap<Vec<u64>, usize> = HashMap::new();
        let mut acc_hist: Vec<bool> = Vec::new();
        for step in 0..=MAX_LEN_STEPS {
            if let Some(&mu) = seen.get(&cur) {
                let period = (step - mu) as u64;
                let cycle_has_accept = acc_hist[mu..step].iter().any(|&b| b);
                return Some(LengthSpectrum {
                    mu: mu as u64,
                    period,
                    accepted: acc_hist,
                    cycle_has_accept,
                });
            }
            if step == MAX_LEN_STEPS {
                return None;
            }
            seen.insert(cur.clone(), step);
            let is_acc = cur.iter().zip(&accept_bits).any(|(&a, &b)| (a & b) != 0);
            acc_hist.push(is_acc);
            let mut next = vec![0u64; words];
            for (wi, &w) in cur.iter().enumerate() {
                let mut bits = w;
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    let u = wi * 64 + tz;
                    for &v in &ladj[u] {
                        next[v / 64] |= 1u64 << (v % 64);
                    }
                    bits &= bits - 1;
                }
            }
            cur = next;
        }
        None
    }

    /// Exact decision of `L(self) ∩ L(other) ∩ Σ^{ls} = ∅` using live-pruned
    /// on-the-fly BFS (never materializing dead product states).
    fn disjoint_on(&self, other: &Dfa, ls: &LenSet) -> Option<bool> {
        let live_a = self.live();
        let live_b = other.live();
        if !live_a[1] || !live_b[1] {
            return Some(true);
        }
        let all_lens = ls.is_all();
        if !all_lens
            && (!self.length_spectrum()?.intersects(ls)
                || !other.length_spectrum()?.intersects(ls))
        {
            return Some(true);
        }
        let start_acc = self.accept[1] && other.accept[1];
        if start_acc && ls.contains(0) {
            return Some(false);
        }
        let pairs = self.merged_xml_classes(other);
        let mut ids: HashMap<(u32, u32), usize> = HashMap::new();
        ids.insert((1, 1), 0);
        let mut queue: Vec<(u32, u32, u64)> = vec![(1, 1, 0)];
        let mut adj: Vec<Vec<usize>> = if all_lens { Vec::new() } else { vec![Vec::new()] };
        let mut acc: Vec<bool> = if all_lens { Vec::new() } else { vec![start_acc] };
        let mut any_acc = start_acc;
        let mut head = 0usize;
        while head < queue.len() {
            let (sa, sb, depth) = queue[head];
            let next_depth = depth.saturating_add(1);
            for &(ca, cb) in &pairs {
                let ta = self.step(sa, ca);
                if !live_a[ta as usize] {
                    continue;
                }
                let tb = other.step(sb, cb);
                if !live_b[tb as usize] {
                    continue;
                }
                let is_acc = self.accept[ta as usize] && other.accept[tb as usize];
                if is_acc && ls.contains(next_depth) {
                    return Some(false);
                }
                let nid = match ids.get(&(ta, tb)) {
                    Some(&id) => id,
                    None => {
                        if queue.len() >= MAX_DFA {
                            return None;
                        }
                        let id = queue.len();
                        ids.insert((ta, tb), id);
                        queue.push((ta, tb, next_depth));
                        if !all_lens {
                            adj.push(Vec::new());
                            acc.push(is_acc);
                            any_acc |= is_acc;
                        }
                        id
                    }
                };
                if !all_lens {
                    adj[head].push(nid);
                }
            }
            head += 1;
        }
        if all_lens || !any_acc {
            return Some(true);
        }
        let spec = Self::spectrum_of_graph(&adj, &acc)?;
        Some(!spec.intersects(ls))
    }

    /// Exact decision of `L(self) ∩ Σ^{ls} ⊆ L(other)` using live-pruned
    /// on-the-fly BFS (never materializing dead `self` states).
    fn subset_on(&self, other: &Dfa, ls: &LenSet) -> Option<bool> {
        let live_a = self.live();
        let live_b = other.live();
        if !live_a[1] {
            return Some(true);
        }
        let all_lens = ls.is_all();
        if all_lens {
            if !live_b[1] {
                return Some(false);
            }
        } else if !self.length_spectrum()?.intersects(ls)
            || !other.complement_length_spectrum()?.intersects(ls)
        {
            return Some(true);
        }
        let start_acc = self.accept[1] && !other.accept[1];
        if start_acc && ls.contains(0) {
            return Some(false);
        }
        let pairs = self.merged_xml_classes(other);
        let mut ids: HashMap<(u32, u32), usize> = HashMap::new();
        ids.insert((1, 1), 0);
        let mut queue: Vec<(u32, u32, u64)> = vec![(1, 1, 0)];
        let mut adj: Vec<Vec<usize>> = if all_lens { Vec::new() } else { vec![Vec::new()] };
        let mut acc: Vec<bool> = if all_lens { Vec::new() } else { vec![start_acc] };
        let mut any_acc = start_acc;
        let mut head = 0usize;
        while head < queue.len() {
            let (sa, sb, depth) = queue[head];
            let next_depth = depth.saturating_add(1);
            for &(ca, cb) in &pairs {
                let ta = self.step(sa, ca);
                if !live_a[ta as usize] {
                    continue;
                }
                let tb = other.step(sb, cb);
                if all_lens && !live_b[tb as usize] {
                    // `ta` can reach an accepting state of `self`, while `tb` can
                    // never reach an accepting state of `other` -> counterexample exists.
                    return Some(false);
                }
                let is_acc = self.accept[ta as usize] && !other.accept[tb as usize];
                if is_acc && ls.contains(next_depth) {
                    return Some(false);
                }
                let nid = match ids.get(&(ta, tb)) {
                    Some(&id) => id,
                    None => {
                        if queue.len() >= MAX_DFA {
                            return None;
                        }
                        let id = queue.len();
                        ids.insert((ta, tb), id);
                        queue.push((ta, tb, next_depth));
                        if !all_lens {
                            adj.push(Vec::new());
                            acc.push(is_acc);
                            any_acc |= is_acc;
                        }
                        id
                    }
                };
                if !all_lens {
                    adj[head].push(nid);
                }
            }
            head += 1;
        }
        if all_lens || !any_acc {
            return Some(true);
        }
        let spec = Self::spectrum_of_graph(&adj, &acc)?;
        Some(!spec.intersects(ls))
    }

    /// Number of words in `L(self)`, saturating at `u128::MAX` (infinite or overflow).
    fn size(&self) -> u128 {
        let live = self.live();
        if !live[1] {
            return 0;
        }
        let mut count: Vec<Option<u128>> = vec![None; self.states()];
        let mut on_path = vec![false; self.states()];
        let mut stack: Vec<(u32, usize, u128)> = vec![(1, 0, self.accept[1] as u128)];
        on_path[1] = true;
        while let Some(&mut (state, ref mut class, ref mut total)) = stack.last_mut() {
            if *class == self.classes() {
                let total = *total;
                count[state as usize] = Some(total);
                on_path[state as usize] = false;
                stack.pop();
                continue;
            }
            let current = *class;
            *class += 1;
            let target = self.step(state, current);
            if !live[target as usize] {
                continue;
            }
            if on_path[target as usize] {
                return u128::MAX;
            }
            match count[target as usize] {
                Some(known) => {
                    *total = total.saturating_add(known.saturating_mul(self.class_size(current)))
                }
                None => {
                    *class -= 1;
                    on_path[target as usize] = true;
                    stack.push((target, 0, self.accept[target as usize] as u128));
                }
            }
        }
        count[1].unwrap_or(u128::MAX)
    }

    /// Exact number of words in `L(self) ∩ Σ^{ls}`, saturating at `u128::MAX`.
    /// Returns `None` only if the spectrum exceeds bounds or a large DFA (>128 live
    /// states) is queried at length >100,000 without saturating.
    fn size_in(&self, ls: &LenSet) -> Option<u128> {
        if ls.is_empty() {
            return Some(0);
        }
        if ls.is_all() {
            return Some(self.size());
        }
        let spec = self.length_spectrum()?;
        let bounded: LenSet;
        let target = if ls.is_unbounded() {
            if spec.cycle_has_accept {
                return Some(u128::MAX);
            }
            if spec.mu == 0 {
                return Some(0);
            }
            bounded = ls.intersect(&LenSet(vec![(0, spec.mu - 1)]));
            &bounded
        } else {
            ls
        };
        if target.is_empty() {
            return Some(0);
        }
        let max_len = target.max_len()?;
        let live = self.live();
        if !live[1] {
            return Some(0);
        }
        let mut live_id = vec![usize::MAX; self.states()];
        let mut live_states = Vec::new();
        for s in 1..self.states() {
            if live[s] {
                live_id[s] = live_states.len();
                live_states.push(s);
            }
        }
        let k = live_states.len();
        let start = live_id[1];
        let is_acc: Vec<bool> = live_states.iter().map(|&s| self.accept[s]).collect();

        // Build sparse transition weights between live states.
        let mut edges: Vec<Vec<(usize, u128)>> = vec![Vec::new(); k];
        for (u, &s) in live_states.iter().enumerate() {
            let mut row: BTreeMap<usize, u128> = BTreeMap::new();
            for c in 0..self.classes() {
                if !is_xml(self.starts[c]) {
                    continue;
                }
                let t = self.step(s as u32, c) as usize;
                let v = live_id[t];
                if v != usize::MAX {
                    let entry = row.entry(v).or_insert(0);
                    *entry = entry.saturating_add(self.class_size(c));
                }
            }
            edges[u] = row.into_iter().collect();
        }

        // Fast sparse stepping for modest max_len or large state count.
        if max_len <= 4096 || k > 128 {
            let step_cap = max_len.min(100_000);
            let mut cur = vec![0u128; k];
            let mut next = vec![0u128; k];
            cur[start] = 1;
            let mut total = 0u128;
            for len in 0..=step_cap {
                if target.contains(len) {
                    for u in 0..k {
                        if is_acc[u] && cur[u] > 0 {
                            total = total.saturating_add(cur[u]);
                            if total == u128::MAX {
                                return Some(u128::MAX);
                            }
                        }
                    }
                }
                if len == step_cap {
                    break;
                }
                next.fill(0);
                let mut any = false;
                for u in 0..k {
                    let cu = cur[u];
                    if cu == 0 {
                        continue;
                    }
                    for &(v, w) in &edges[u] {
                        let prod = cu.saturating_mul(w);
                        if prod > 0 {
                            next[v] = next[v].saturating_add(prod);
                            any = true;
                        }
                    }
                }
                if !any {
                    return Some(total);
                }
                std::mem::swap(&mut cur, &mut next);
            }
            return if max_len <= 100_000 { Some(total) } else { None };
        }

        // Exact saturating-semiring matrix power + geometric sum for arbitrary `max_len`.
        let mut mat = vec![0u128; k * k];
        for (u, row) in edges.iter().enumerate() {
            for &(v, w) in row {
                mat[u * k + v] = w;
            }
        }
        let mat_mul = |a: &[u128], b: &[u128]| -> Vec<u128> {
            let mut out = vec![0u128; k * k];
            for i in 0..k {
                for p in 0..k {
                    let aip = a[i * k + p];
                    if aip == 0 {
                        continue;
                    }
                    let row_b = &b[p * k..(p + 1) * k];
                    let row_o = &mut out[i * k..(i + 1) * k];
                    for j in 0..k {
                        let bpj = row_b[j];
                        if bpj != 0 {
                            row_o[j] = row_o[j].saturating_add(aip.saturating_mul(bpj));
                        }
                    }
                }
            }
            out
        };
        let mat_add = |a: &[u128], b: &[u128]| -> Vec<u128> {
            a.iter()
                .zip(b)
                .map(|(&x, &y)| x.saturating_add(y))
                .collect()
        };
        let eye = || -> Vec<u128> {
            let mut id = vec![0u128; k * k];
            for i in 0..k {
                id[i * k + i] = 1;
            }
            id
        };
        // Returns `(M^m, I + M + ... + M^(m-1))` in O(k^3 log m).
        let pow_and_sum = |m: u64| -> (Vec<u128>, Vec<u128>) {
            let mut p = eye();
            let mut s = vec![0u128; k * k];
            let mut base_p = mat.clone();
            let mut base_s = eye();
            let mut exp = m;
            while exp > 0 {
                if exp & 1 == 1 {
                    let ps = mat_mul(&p, &base_s);
                    s = mat_add(&s, &ps);
                    p = mat_mul(&p, &base_p);
                }
                exp >>= 1;
                if exp > 0 {
                    let bs = mat_mul(&base_p, &base_s);
                    base_s = mat_add(&base_s, &bs);
                    base_p = mat_mul(&base_p, &base_p);
                }
            }
            (p, s)
        };
        let vec_mat = |v: &[u128], m: &[u128]| -> Vec<u128> {
            let mut out = vec![0u128; k];
            for i in 0..k {
                let vi = v[i];
                if vi == 0 {
                    continue;
                }
                let row = &m[i * k..(i + 1) * k];
                for j in 0..k {
                    if row[j] != 0 {
                        out[j] = out[j].saturating_add(vi.saturating_mul(row[j]));
                    }
                }
            }
            out
        };

        let mut e_start = vec![0u128; k];
        e_start[start] = 1;
        let mut total = 0u128;
        for &(lo, hi) in &target.0 {
            let (p_lo, _) = pow_and_sum(lo);
            let v_lo = vec_mat(&e_start, &p_lo);
            let span = (hi - lo).saturating_add(1);
            let (_, s_span) = pow_and_sum(span);
            let v_sum = vec_mat(&v_lo, &s_span);
            for u in 0..k {
                if is_acc[u] && v_sum[u] > 0 {
                    total = total.saturating_add(v_sum[u]);
                    if total == u128::MAX {
                        return Some(u128::MAX);
                    }
                }
            }
        }
        Some(total)
    }

    /// Construct a word in `L(self)` of exact length `target_len`.
    fn witness_of_length(&self, target_len: u64) -> Option<String> {
        if target_len > MAX_WITNESS_LEN {
            return None;
        }
        let target_len = target_len as usize;
        let live = self.live();
        if !live[1] {
            return None;
        }
        let mut live_id = vec![usize::MAX; self.states()];
        let mut live_states = Vec::new();
        for s in 1..self.states() {
            if live[s] {
                live_id[s] = live_states.len();
                live_states.push(s);
            }
        }
        let k = live_states.len();
        let words = k.div_ceil(64);
        let xml_classes: Vec<usize> = (0..self.classes())
            .filter(|&c| is_xml(self.starts[c]))
            .collect();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
        let mut rev: Vec<Vec<(usize, usize)>> = vec![Vec::new(); k];
        for (u, &s) in live_states.iter().enumerate() {
            for &c in &xml_classes {
                let t = self.step(s as u32, c) as usize;
                let v = live_id[t];
                if v != usize::MAX {
                    adj[u].push(v);
                    rev[v].push((u, c));
                }
            }
            adj[u].sort_unstable();
            adj[u].dedup();
        }
        // Forward reachability layers up to `target_len` (stop early on periodicity).
        let mut layers: Vec<Vec<u64>> = Vec::new();
        let mut seen: HashMap<Vec<u64>, usize> = HashMap::new();
        let mut cur = vec![0u64; words];
        let start = live_id[1];
        cur[start / 64] |= 1u64 << (start % 64);
        let mut cycle: Option<(usize, usize)> = None;
        for step in 0..=target_len {
            if let Some(&mu) = seen.get(&cur) {
                cycle = Some((mu, step - mu));
                break;
            }
            seen.insert(cur.clone(), step);
            layers.push(cur.clone());
            if step == target_len {
                break;
            }
            let mut next = vec![0u64; words];
            for (wi, &w) in cur.iter().enumerate() {
                let mut bits = w;
                while bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    let u = wi * 64 + tz;
                    for &v in &adj[u] {
                        next[v / 64] |= 1u64 << (v % 64);
                    }
                    bits &= bits - 1;
                }
            }
            cur = next;
        }
        let layer_at = |step: usize| -> &[u64] {
            match cycle {
                Some((mu, period)) if step >= mu => &layers[mu + (step - mu) % period],
                _ => &layers[step],
            }
        };
        let has_bit = |bits: &[u64], idx: usize| -> bool { (bits[idx / 64] & (1u64 << (idx % 64))) != 0 };
        let end_layer = layer_at(target_len);
        let mut cur_state = (0..k).find(|&u| has_bit(end_layer, u) && self.accept[live_states[u]])?;
        let mut chars: Vec<char> = Vec::with_capacity(target_len);
        for step in (1..=target_len).rev() {
            let prev_layer = layer_at(step - 1);
            let &(prev, class) = rev[cur_state]
                .iter()
                .find(|&&(u, _)| has_bit(prev_layer, u))?;
            chars.push(char::from_u32(self.starts[class])?);
            cur_state = prev;
        }
        let word: String = chars.into_iter().rev().collect();
        debug_assert!(self.contains(&word));
        Some(word)
    }

    /// Enumerate every word of `L(self) ∩ Σ^{ls}` (caller already verified total <= cap).
    fn enumerate_in(&self, ls: &LenSet, out: &mut Vec<String>) -> Option<()> {
        let spec = self.length_spectrum()?;
        let max_len = if ls.is_unbounded() {
            if spec.cycle_has_accept {
                return None;
            }
            if spec.mu == 0 {
                return Some(());
            }
            spec.mu - 1
        } else {
            ls.max_len()?
        };
        if max_len > MAX_WITNESS_LEN {
            return None;
        }
        let max_len = max_len as usize;
        let live = self.live();
        if !live[1] {
            return Some(());
        }
        let mut live_id = vec![usize::MAX; self.states()];
        let mut live_states = Vec::new();
        for s in 1..self.states() {
            if live[s] {
                live_id[s] = live_states.len();
                live_states.push(s);
            }
        }
        let k = live_states.len();
        let words = k.div_ceil(64);
        let xml_classes: Vec<usize> = (0..self.classes())
            .filter(|&c| is_xml(self.starts[c]))
            .collect();
        let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); k];
        for (u, &s) in live_states.iter().enumerate() {
            for &c in &xml_classes {
                let t = self.step(s as u32, c) as usize;
                let v = live_id[t];
                if v != usize::MAX {
                    adj[u].push((c, v));
                }
            }
        }
        // Backward DP: `can_finish[len]` holds live states that can reach an accepting
        // state at some total length `L ∈ ls` with `L >= len`. Guarantees zero dead branches.
        let mut can_finish: Vec<Vec<u64>> = vec![vec![0u64; words]; max_len + 1];
        for len in (0..=max_len).rev() {
            let in_ls = ls.contains(len as u64);
            for u in 0..k {
                let ok = (in_ls && self.accept[live_states[u]])
                    || (len < max_len
                        && adj[u]
                            .iter()
                            .any(|&(_, v)| (can_finish[len + 1][v / 64] & (1u64 << (v % 64))) != 0));
                if ok {
                    can_finish[len][u / 64] |= 1u64 << (u % 64);
                }
            }
        }
        let start = live_id[1];
        if (can_finish[0][start / 64] & (1u64 << (start % 64))) == 0 {
            return Some(());
        }
        let mut stack: Vec<(usize, usize, String)> = vec![(start, 0, String::new())];
        while let Some((u, len, word)) = stack.pop() {
            if ls.contains(len as u64) && self.accept[live_states[u]] {
                out.push(word.clone());
            }
            if len == max_len {
                continue;
            }
            let next_mask = &can_finish[len + 1];
            for &(class, v) in &adj[u] {
                if (next_mask[v / 64] & (1u64 << (v % 64))) == 0 {
                    continue;
                }
                let end = self.starts.get(class + 1).copied().unwrap_or(0x110000);
                for code in self.starts[class]..end {
                    let Some(c) = char::from_u32(code) else { continue };
                    let mut next_word = word.clone();
                    next_word.push(c);
                    stack.push((v, len + 1, next_word));
                }
            }
        }
        Some(())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SliceDfa {
    /// All XML strings (`Σ_XML*`).
    All,
    /// Minimal canonical DFA strictly between `∅` and `Σ_XML*`.
    Dfa(Arc<Dfa>),
}

/// A regular language of XML strings in length-partitioned form:
///   `L = ⋃_i (slice_i ∩ { w ∈ Σ_XML* : |w| ∈ lens_i })`
/// with pairwise disjoint non-empty `LenSet`s, every slice non-empty on its
/// `LenSet`, and equal slices merged.
#[derive(Debug)]
pub(crate) struct Lang {
    pieces: Vec<(LenSet, SliceDfa)>,
}

impl PartialEq for Lang {
    fn eq(&self, other: &Self) -> bool {
        if self.pieces == other.pieces {
            return true;
        }
        self.subset_of(other) == Some(true) && other.subset_of(self) == Some(true)
    }
}

impl Eq for Lang {}

fn elementary_intervals(langs: &[&Lang]) -> Vec<(u64, u64)> {
    let mut bounds: Vec<u64> = Vec::with_capacity(langs.len() * 4 + 1);
    bounds.push(0);
    for lang in langs {
        for (ls, _) in &lang.pieces {
            for &(lo, hi) in &ls.0 {
                bounds.push(lo);
                if hi < INF {
                    bounds.push(hi + 1);
                }
            }
        }
    }
    bounds.sort_unstable();
    bounds.dedup();
    let mut out = Vec::with_capacity(bounds.len());
    for i in 0..bounds.len() {
        let lo = bounds[i];
        let hi = if i + 1 < bounds.len() {
            bounds[i + 1] - 1
        } else {
            INF
        };
        out.push((lo, hi));
    }
    out
}

impl Lang {
    fn from_pieces(raw: Vec<(LenSet, SliceDfa)>) -> Lang {
        let mut all_lens: Vec<(u64, u64)> = Vec::new();
        let mut by_dfa: Vec<(Arc<Dfa>, Vec<(u64, u64)>)> = Vec::new();
        for (ls, sd) in raw {
            if ls.is_empty() {
                continue;
            }
            match sd {
                SliceDfa::All => all_lens.extend_from_slice(&ls.0),
                SliceDfa::Dfa(d) => {
                    if let Some((_, ivs)) = by_dfa.iter_mut().find(|(ex, _)| Arc::ptr_eq(ex, &d) || *ex == d) {
                        ivs.extend_from_slice(&ls.0);
                    } else {
                        by_dfa.push((d, ls.0));
                    }
                }
            }
        }
        let mut pieces: Vec<(LenSet, SliceDfa)> = Vec::new();
        let all_ls = LenSet::from_intervals(all_lens);
        if !all_ls.is_empty() {
            pieces.push((all_ls, SliceDfa::All));
        }
        for (d, ivs) in by_dfa {
            let ls = LenSet::from_intervals(ivs);
            if !ls.is_empty() {
                pieces.push((ls, SliceDfa::Dfa(d)));
            }
        }
        pieces.sort_by(|(a, _), (b, _)| a.min_len().cmp(&b.min_len()));
        Lang { pieces }
    }

    fn from_dfa(dfa: Dfa) -> Option<Lang> {
        if let Some(ls) = dfa.as_pure_length_set() {
            return Some(if ls.is_empty() {
                Lang { pieces: Vec::new() }
            } else {
                Lang { pieces: vec![(ls, SliceDfa::All)] }
            });
        }
        let spec = dfa.length_spectrum()?;
        let ls = match spec.finite_len_set() {
            Some(finite) => {
                if finite.is_empty() {
                    return Some(Lang { pieces: Vec::new() });
                }
                finite
            }
            None => LenSet::all(),
        };
        let dfa = Arc::new(dfa);
        // If every XML string of every length in `ls` is accepted, simplify to `All`.
        if !dfa.complement_length_spectrum()?.intersects(&ls) {
            return Some(Lang { pieces: vec![(ls, SliceDfa::All)] });
        }
        Some(Lang { pieces: vec![(ls, SliceDfa::Dfa(dfa))] })
    }

    /// Normalize `(ls, dfa)` by pruning emptiness and upgrading to `All` when universal on `ls`.
    fn slice_for_dfa(dfa: Arc<Dfa>, ls: LenSet) -> Option<Option<(LenSet, SliceDfa)>> {
        if ls.is_empty() {
            return Some(None);
        }
        if let Some(pure) = dfa.as_pure_length_set() {
            let common = ls.intersect(&pure);
            return Some((!common.is_empty()).then_some((common, SliceDfa::All)));
        }
        let spec = dfa.length_spectrum()?;
        let ls = match spec.finite_len_set() {
            Some(finite) => ls.intersect(&finite),
            None => ls,
        };
        if ls.is_empty() || !spec.intersects(&ls) {
            return Some(None);
        }
        if !dfa.complement_length_spectrum()?.intersects(&ls) {
            return Some(Some((ls, SliceDfa::All)));
        }
        Some(Some((ls, SliceDfa::Dfa(dfa))))
    }

    fn slice_at(&self, len: u64) -> Option<&SliceDfa> {
        for (ls, sd) in &self.pieces {
            if ls.contains(len) {
                return Some(sd);
            }
        }
        None
    }

    pub(crate) fn empty() -> Arc<Lang> {
        static EMPTY: OnceLock<Arc<Lang>> = OnceLock::new();
        EMPTY
            .get_or_init(|| Arc::new(Lang { pieces: Vec::new() }))
            .clone()
    }

    /// Every XML string.
    pub(crate) fn all() -> Arc<Lang> {
        static ALL: OnceLock<Arc<Lang>> = OnceLock::new();
        ALL.get_or_init(|| {
            Arc::new(Lang {
                pieces: vec![(LenSet::all(), SliceDfa::All)],
            })
        })
        .clone()
    }

    /// The words whose number of characters is between `min` and `max`.
    /// Represented arithmetically as a length interval (zero automaton states).
    pub(crate) fn length(min: u32, max: Option<u32>) -> Option<Arc<Lang>> {
        let ls = LenSet::range(min, max);
        if ls.is_empty() {
            return Some(Lang::empty());
        }
        if ls.is_all() {
            return Some(Lang::all());
        }
        Some(Arc::new(Lang {
            pieces: vec![(ls, SliceDfa::All)],
        }))
    }

    /// The language of an XSD regular expression (anchored at both ends, as
    /// the pattern facet is), or `None` (see the module comment).
    pub(crate) fn pattern(pattern: &str) -> Option<Arc<Lang>> {
        static CACHE: OnceLock<Mutex<HashMap<String, Option<Arc<Lang>>>>> = OnceLock::new();
        let cache = CACHE.get_or_init(Default::default);
        if let Some(found) = cache.lock().unwrap().get(pattern) {
            return found.clone();
        }
        let computed = (|| {
            let re = parse_regex(pattern)?;
            let mut nfa = Nfa::default();
            let start = nfa.state()?;
            let end = nfa.add(&re, start)?;
            let dfa = Dfa::from_nfa(&nfa, start, end)?;
            if !dfa.agrees_with_matcher(pattern) {
                return None;
            }
            Some(Arc::new(Lang::from_dfa(dfa)?))
        })();
        cache.lock().unwrap().insert(pattern.to_string(), computed.clone());
        computed
    }

    /// The finite language of `words`.
    pub(crate) fn words(words: &[&str]) -> Option<Arc<Lang>> {
        if words.is_empty() {
            return Some(Lang::empty());
        }
        if words.iter().any(|word| word.chars().any(|c| !is_xml(c as u32))) {
            return None;
        }
        let re = Re::Alt(
            words
                .iter()
                .map(|word| {
                    Re::Cat(
                        word.chars()
                            .map(|c| Re::Set(intersect(&vec![(c as u32, c as u32)], &XML_CHARS)))
                            .collect(),
                    )
                })
                .collect(),
        );
        let mut nfa = Nfa::default();
        let start = nfa.state()?;
        let end = nfa.add(&re, start)?;
        let dfa = Dfa::from_nfa(&nfa, start, end)?;
        Some(Arc::new(Lang::from_dfa(dfa)?))
    }

    pub(crate) fn contains(&self, word: &str) -> bool {
        if self.pieces.is_empty() {
            return false;
        }
        let mut len = 0u64;
        for c in word.chars() {
            if !is_xml(c as u32) {
                return false;
            }
            len += 1;
        }
        match self.slice_at(len) {
            None => false,
            Some(SliceDfa::All) => true,
            Some(SliceDfa::Dfa(d)) => d.contains(word),
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.pieces.is_empty()
    }

    /// The Boolean combination `combine` of `langs`.
    pub(crate) fn combine(langs: &[&Lang], combine: impl Fn(&[bool]) -> bool) -> Option<Arc<Lang>> {
        if langs.is_empty() {
            return Some(if combine(&[]) { Lang::all() } else { Lang::empty() });
        }
        // Group elementary intervals that share the exact same active slice tuple.
        // Key each slice as `0 = Empty, 1 = All, 2 + idx = distinct Dfa`.
        let mut distinct_dfas: Vec<Arc<Dfa>> = Vec::new();
        let mut dfa_index = |d: &Arc<Dfa>| -> usize {
            if let Some(pos) = distinct_dfas
                .iter()
                .position(|ex| Arc::ptr_eq(ex, d) || ex == d)
            {
                pos
            } else {
                distinct_dfas.push(d.clone());
                distinct_dfas.len() - 1
            }
        };
        let intervals = elementary_intervals(langs);
        let mut grouped: BTreeMap<Vec<usize>, Vec<(u64, u64)>> = BTreeMap::new();
        for (lo, hi) in intervals {
            let key: Vec<usize> = langs
                .iter()
                .map(|lang| match lang.slice_at(lo) {
                    None => 0,
                    Some(SliceDfa::All) => 1,
                    Some(SliceDfa::Dfa(d)) => 2 + dfa_index(d),
                })
                .collect();
            grouped.entry(key).or_default().push((lo, hi));
        }

        let mut out_pieces: Vec<(LenSet, SliceDfa)> = Vec::new();
        for (key, ivs) in grouped {
            let ls = LenSet::from_intervals(ivs);
            // Collect distinct DFA indices referenced in `key`.
            let mut local_dfas: Vec<usize> = Vec::new();
            for &code in &key {
                if code >= 2 {
                    let di = code - 2;
                    if !local_dfas.contains(&di) {
                        local_dfas.push(di);
                    }
                }
            }
            if local_dfas.is_empty() {
                let verdicts: Vec<bool> = key.iter().map(|&c| c == 1).collect();
                if combine(&verdicts) {
                    out_pieces.push((ls, SliceDfa::All));
                }
                continue;
            }
            let eval_sub = |sub: &[bool]| -> bool {
                let mut full = vec![false; key.len()];
                for (i, &code) in key.iter().enumerate() {
                    full[i] = match code {
                        0 => false,
                        1 => true,
                        c => {
                            let pos = local_dfas.iter().position(|&di| di == c - 2).unwrap();
                            sub[pos]
                        }
                    };
                }
                combine(&full)
            };
            if local_dfas.len() == 1 {
                let d = &distinct_dfas[local_dfas[0]];
                match (eval_sub(&[false]), eval_sub(&[true])) {
                    (false, false) => {}
                    (true, true) => out_pieces.push((ls, SliceDfa::All)),
                    (false, true) => {
                        if let Some(piece) = Lang::slice_for_dfa(d.clone(), ls)? {
                            out_pieces.push(piece);
                        }
                    }
                    (true, false) => {
                        let comp = Arc::new(d.complement());
                        if let Some(piece) = Lang::slice_for_dfa(comp, ls)? {
                            out_pieces.push(piece);
                        }
                    }
                }
                continue;
            }
            let members: Vec<&Dfa> = local_dfas.iter().map(|&di| distinct_dfas[di].as_ref()).collect();
            let combined = Dfa::combine(&members, eval_sub)?;
            if let Some(piece) = Lang::slice_for_dfa(Arc::new(combined), ls)? {
                out_pieces.push(piece);
            }
        }
        Some(Arc::new(Lang::from_pieces(out_pieces)))
    }

    /// The non-empty atoms of the Boolean algebra `langs` generate, each with
    /// the members that contain it. The atom outside every member is left out.
    pub(crate) fn atoms(langs: &[&Lang]) -> Option<Vec<(Vec<bool>, Arc<Lang>)>> {
        if langs.is_empty() {
            return Some(Vec::new());
        }
        let mut distinct_dfas: Vec<Arc<Dfa>> = Vec::new();
        let mut dfa_index = |d: &Arc<Dfa>| -> usize {
            if let Some(pos) = distinct_dfas
                .iter()
                .position(|ex| Arc::ptr_eq(ex, d) || ex == d)
            {
                pos
            } else {
                distinct_dfas.push(d.clone());
                distinct_dfas.len() - 1
            }
        };
        let intervals = elementary_intervals(langs);
        let mut grouped: BTreeMap<Vec<usize>, Vec<(u64, u64)>> = BTreeMap::new();
        for (lo, hi) in intervals {
            let key: Vec<usize> = langs
                .iter()
                .map(|lang| match lang.slice_at(lo) {
                    None => 0,
                    Some(SliceDfa::All) => 1,
                    Some(SliceDfa::Dfa(d)) => 2 + dfa_index(d),
                })
                .collect();
            grouped.entry(key).or_default().push((lo, hi));
        }

        let mut atom_pieces: BTreeMap<Vec<bool>, Vec<(LenSet, SliceDfa)>> = BTreeMap::new();
        for (key, ivs) in grouped {
            let ls = LenSet::from_intervals(ivs);
            let mut local_dfas: Vec<usize> = Vec::new();
            for &code in &key {
                if code >= 2 {
                    let di = code - 2;
                    if !local_dfas.contains(&di) {
                        local_dfas.push(di);
                    }
                }
            }
            if local_dfas.is_empty() {
                let verdicts: Vec<bool> = key.iter().map(|&c| c == 1).collect();
                if verdicts.iter().any(|&v| v) {
                    atom_pieces.entry(verdicts).or_default().push((ls, SliceDfa::All));
                }
                continue;
            }
            let expand = |sub: &[bool]| -> Vec<bool> {
                key.iter()
                    .map(|&code| match code {
                        0 => false,
                        1 => true,
                        c => {
                            let pos = local_dfas.iter().position(|&di| di == c - 2).unwrap();
                            sub[pos]
                        }
                    })
                    .collect()
            };
            if local_dfas.len() == 1 {
                let d = &distinct_dfas[local_dfas[0]];
                for (sub_val, cand_dfa) in [(false, Arc::new(d.complement())), (true, d.clone())] {
                    let full = expand(&[sub_val]);
                    if !full.iter().any(|&v| v) {
                        continue;
                    }
                    if let Some(piece) = Lang::slice_for_dfa(cand_dfa, ls.clone())? {
                        atom_pieces.entry(full).or_default().push(piece);
                    }
                }
                continue;
            }
            let members: Vec<&Dfa> = local_dfas.iter().map(|&di| distinct_dfas[di].as_ref()).collect();
            let mut table: BTreeMap<Vec<bool>, u32> = BTreeMap::new();
            let (product, signatures) = Dfa::product(&members, |verdicts| {
                let fresh = table.len() as u32;
                *table.entry(verdicts.to_vec()).or_insert(fresh)
            })?;
            for (sub_verdicts, id) in table {
                let full = expand(&sub_verdicts);
                if !full.iter().any(|&v| v) {
                    continue;
                }
                let atom_dfa = Dfa::new(
                    product.starts.clone(),
                    product.trans.clone(),
                    signatures.iter().map(|&sig| sig == id).collect(),
                )
                .minimized();
                if let Some(piece) = Lang::slice_for_dfa(Arc::new(atom_dfa), ls.clone())? {
                    atom_pieces.entry(full).or_default().push(piece);
                }
            }
        }

        let mut out = Vec::new();
        for (verdicts, pieces) in atom_pieces {
            let lang = Lang::from_pieces(pieces);
            if !lang.is_empty() {
                out.push((verdicts, Arc::new(lang)));
            }
        }
        Some(out)
    }

    /// Number of words; `Some(u128::MAX)` for an infinite language or count beyond `u128`.
    /// `None` only when a huge DFA exceeds exact-counting bounds.
    pub(crate) fn size(&self) -> Option<u128> {
        let mut total = 0u128;
        for (ls, sd) in &self.pieces {
            let piece = match sd {
                SliceDfa::All => ls.size_xml_strings(),
                SliceDfa::Dfa(d) => d.size_in(ls)?,
            };
            total = total.saturating_add(piece);
            if total == u128::MAX {
                return Some(u128::MAX);
            }
        }
        Some(total)
    }

    /// Every word, in a fixed order, when there are at most `cap`.
    pub(crate) fn enumerate(&self, cap: usize) -> Option<Vec<String>> {
        if self.size()? > cap as u128 {
            return None;
        }
        let mut out = Vec::new();
        for (ls, sd) in &self.pieces {
            match sd {
                SliceDfa::All => {
                    for &(lo, hi) in &ls.0 {
                        for len in lo..=hi {
                            enumerate_all_xml(len as usize, &mut String::new(), &mut out);
                        }
                    }
                }
                SliceDfa::Dfa(d) => d.enumerate_in(ls, &mut out)?,
            }
        }
        out.sort();
        Some(out)
    }

    /// A shortest word, if any.
    pub(crate) fn witness(&self) -> Option<String> {
        let mut best: Option<(u64, &SliceDfa)> = None;
        for (ls, sd) in &self.pieces {
            let min_l = match sd {
                SliceDfa::All => ls.min_len()?,
                SliceDfa::Dfa(d) => d.length_spectrum()?.min_len_in(ls)?,
            };
            if best.is_none_or(|(cur, _)| min_l < cur) {
                best = Some((min_l, sd));
            }
        }
        let (len, sd) = best?;
        if len > MAX_WITNESS_LEN {
            return None;
        }
        match sd {
            SliceDfa::All => {
                // Smallest XML code point is 0x9 ('\t').
                Some("\t".repeat(len as usize))
            }
            SliceDfa::Dfa(d) => d.witness_of_length(len),
        }
    }

    pub(crate) fn subset_of(&self, other: &Lang) -> Option<bool> {
        if self.is_empty() {
            return Some(true);
        }
        if other.is_empty() {
            return Some(false);
        }
        // Fast path: both pure length languages.
        if let ([(ls1, SliceDfa::All)], [(ls2, SliceDfa::All)]) =
            (self.pieces.as_slice(), other.pieces.as_slice())
        {
            return Some(ls1.is_subset_of(ls2));
        }
        // Group elementary intervals by `(self_slice, other_slice)` so any DFA pair
        // is inspected at most once.
        let mut distinct_dfas: Vec<Arc<Dfa>> = Vec::new();
        let mut dfa_index = |d: &Arc<Dfa>| -> usize {
            if let Some(pos) = distinct_dfas
                .iter()
                .position(|ex| Arc::ptr_eq(ex, d) || ex == d)
            {
                pos
            } else {
                distinct_dfas.push(d.clone());
                distinct_dfas.len() - 1
            }
        };
        let intervals = elementary_intervals(&[self, other]);
        let mut grouped: BTreeMap<(usize, usize), Vec<(u64, u64)>> = BTreeMap::new();
        for (lo, hi) in intervals {
            let a = match self.slice_at(lo) {
                None => 0,
                Some(SliceDfa::All) => 1,
                Some(SliceDfa::Dfa(d)) => 2 + dfa_index(d),
            };
            let b = match other.slice_at(lo) {
                None => 0,
                Some(SliceDfa::All) => 1,
                Some(SliceDfa::Dfa(d)) => 2 + dfa_index(d),
            };
            if a == 0 || b == 1 || a == b {
                continue;
            }
            if a == 1 && b == 0 {
                return Some(false);
            }
            grouped.entry((a, b)).or_default().push((lo, hi));
        }
        for ((a, b), ivs) in grouped {
            let ls = LenSet::from_intervals(ivs);
            match (a, b) {
                (1, c) => {
                    // All ⊆ Dfa(c) iff complement(Dfa(c)) has no word of length in ls.
                    let d = &distinct_dfas[c - 2];
                    if d.complement_length_spectrum()?.intersects(&ls) {
                        return Some(false);
                    }
                }
                (c, 0) => {
                    // Dfa(c) ⊆ Empty iff Dfa(c) has no word of length in ls.
                    let d = &distinct_dfas[c - 2];
                    if d.length_spectrum()?.intersects(&ls) {
                        return Some(false);
                    }
                }
                (ca, cb) => {
                    let da = &distinct_dfas[ca - 2];
                    let db = &distinct_dfas[cb - 2];
                    if !da.subset_on(db, &ls)? {
                        return Some(false);
                    }
                }
            }
        }
        Some(true)
    }

    pub(crate) fn disjoint_from(&self, other: &Lang) -> Option<bool> {
        if self.is_empty() || other.is_empty() {
            return Some(true);
        }
        // Fast path: both pure length languages.
        if let ([(ls1, SliceDfa::All)], [(ls2, SliceDfa::All)]) =
            (self.pieces.as_slice(), other.pieces.as_slice())
        {
            return Some(ls1.is_disjoint(ls2));
        }
        let mut distinct_dfas: Vec<Arc<Dfa>> = Vec::new();
        let mut dfa_index = |d: &Arc<Dfa>| -> usize {
            if let Some(pos) = distinct_dfas
                .iter()
                .position(|ex| Arc::ptr_eq(ex, d) || ex == d)
            {
                pos
            } else {
                distinct_dfas.push(d.clone());
                distinct_dfas.len() - 1
            }
        };
        let intervals = elementary_intervals(&[self, other]);
        let mut grouped: BTreeMap<(usize, usize), Vec<(u64, u64)>> = BTreeMap::new();
        for (lo, hi) in intervals {
            let a = match self.slice_at(lo) {
                None => 0,
                Some(SliceDfa::All) => 1,
                Some(SliceDfa::Dfa(d)) => 2 + dfa_index(d),
            };
            let b = match other.slice_at(lo) {
                None => 0,
                Some(SliceDfa::All) => 1,
                Some(SliceDfa::Dfa(d)) => 2 + dfa_index(d),
            };
            if a == 0 || b == 0 {
                continue;
            }
            if a == 1 && b == 1 {
                return Some(false);
            }
            let pair = if a <= b { (a, b) } else { (b, a) };
            grouped.entry(pair).or_default().push((lo, hi));
        }
        for ((a, b), ivs) in grouped {
            let ls = LenSet::from_intervals(ivs);
            match (a, b) {
                (1, c) => {
                    let d = &distinct_dfas[c - 2];
                    if d.length_spectrum()?.intersects(&ls) {
                        return Some(false);
                    }
                }
                (ca, cb) if ca == cb => {
                    let d = &distinct_dfas[ca - 2];
                    if d.length_spectrum()?.intersects(&ls) {
                        return Some(false);
                    }
                }
                (ca, cb) => {
                    let da = &distinct_dfas[ca - 2];
                    let db = &distinct_dfas[cb - 2];
                    if !da.disjoint_on(db, &ls)? {
                        return Some(false);
                    }
                }
            }
        }
        Some(true)
    }
}

fn enumerate_all_xml(remaining: usize, cur: &mut String, out: &mut Vec<String>) {
    if remaining == 0 {
        out.push(cur.clone());
        return;
    }
    for &(lo, hi) in &XML_CHARS {
        for code in lo..=hi {
            let Some(c) = char::from_u32(code) else { continue };
            cur.push(c);
            enumerate_all_xml(remaining - 1, cur, out);
            cur.pop();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lang(pattern: &str) -> Arc<Lang> {
        Lang::pattern(pattern).unwrap_or_else(|| panic!("{pattern} has no language"))
    }

    #[test]
    fn membership_follows_the_pattern() {
        let l = lang("K(1|2a|2ac|10)");
        for (word, inside) in [
            ("K1", true),
            ("K2a", true),
            ("K2ac", true),
            ("K10", true),
            ("K2", false),
            ("K", false),
            ("", false),
            ("K100", false),
        ] {
            assert_eq!(l.contains(word), inside, "{word}");
        }
        assert_eq!(l.size(), Some(4));
        assert_eq!(l.enumerate(10).unwrap(), ["K1", "K10", "K2a", "K2ac"]);
    }

    #[test]
    fn classes_escapes_and_quantities() {
        let l = lang("\\s*(\\d(.\\d{1,4})?|[1-8]\\d)\\s*[WEwe]");
        assert!(l.contains(" 5.1234 W"));
        assert!(l.contains("85e"));
        assert!(!l.contains("95e"));
        assert_eq!(l.size(), Some(u128::MAX));
        let l = lang("[a-z-[aeiou]]{2}");
        assert_eq!(l.size(), Some(21 * 21));
        assert!(l.contains("bc") && !l.contains("ba"));
        assert_eq!(lang("O([1-9][0-9][0-9])").size(), Some(900));
        assert_eq!(lang("\\p{Lu}").contains("A"), true);
        assert_eq!(lang("\\p{Lu}").contains("a"), false);
        assert!(lang("\\i\\c*").contains("a:b-c"));
    }

    #[test]
    fn dot_excludes_line_ends_and_complement_stays_in_xml() {
        let dot = lang(".");
        assert!(!dot.contains("\n") && dot.contains("x"));
        let not_dot = Lang::combine(&[&dot], |v| !v[0]).unwrap();
        assert!(not_dot.contains("\n") && not_dot.contains("") && not_dot.contains("xx"));
        assert!(!not_dot.contains("\u{0}") && !not_dot.contains("x\u{1}"));
        assert_eq!(Lang::all().size(), Some(u128::MAX));
    }

    #[test]
    fn length_languages_count_characters() {
        let l = Lang::length(0, Some(1)).unwrap();
        let chars: u128 = XML_CHARS.iter().map(|&(lo, hi)| (hi - lo + 1) as u128).sum();
        assert_eq!(l.size(), Some(1 + chars));
        assert!(l.contains("é") && !l.contains("ab"));
        assert!(Lang::length(2, None).unwrap().contains("abc"));
        assert!(!Lang::length(2, None).unwrap().contains("a"));
        assert!(Lang::length(2, Some(2)).unwrap().contains("ab"));
    }

    #[test]
    fn relations_and_atoms() {
        let a = lang("(1/2|1/2a|3a|1|7)");
        let b = lang("[0-9]");
        assert_eq!(a.subset_of(&b), Some(false));
        assert_eq!(a.disjoint_from(&b), Some(false));
        assert_eq!(lang("[0-4]").subset_of(&b), Some(true));
        assert_eq!(lang("[a-c]").disjoint_from(&b), Some(true));
        let atoms = Lang::atoms(&[&a, &b]).unwrap();
        let sizes: BTreeMap<Vec<bool>, u128> = atoms
            .iter()
            .map(|(inside, atom)| (inside.clone(), atom.size().unwrap()))
            .collect();
        assert_eq!(sizes[&vec![true, true]], 2);
        assert_eq!(sizes[&vec![true, false]], 3);
        assert_eq!(sizes[&vec![false, true]], 8);
        // Three pairwise-overlapping languages without a common word.
        let (x, y, z) = (lang("a|b"), lang("b|c"), lang("a|c"));
        let atoms = Lang::atoms(&[&x, &y, &z]).unwrap();
        assert!(atoms.iter().all(|(inside, _)| inside != &vec![true, true, true]));
        assert_eq!(atoms.len(), 3);
    }

    #[test]
    fn equal_languages_have_equal_automata() {
        assert_eq!(*lang("(a|b)c"), *lang("ac|bc"));
        assert_ne!(*lang("(a|b)c"), *lang("ac"));
        assert_eq!(*Lang::words(&["ac", "bc"]).unwrap(), *lang("(a|b)c"));
    }

    #[test]
    fn unsupported_or_invalid_patterns_have_no_language() {
        assert!(Lang::pattern("(?=a)").is_none());
        assert!(Lang::pattern("[").is_none());
        assert!(Lang::pattern("a{70000}").is_none());
    }

    #[test]
    fn huge_length_intervals_are_arithmetic_and_exact() {
        let l_small = Lang::length(1, Some(70)).unwrap();
        let l_10k = Lang::length(1, Some(10_000)).unwrap();
        let l_huge = Lang::length(5_000, Some(1_000_000_000)).unwrap();
        let l_empty = Lang::length(10, Some(5)).unwrap();
        assert!(l_empty.is_empty());
        assert_eq!(l_empty.size(), Some(0));
        assert_eq!(l_small.subset_of(&l_10k), Some(true));
        assert_eq!(l_10k.subset_of(&l_small), Some(false));
        assert_eq!(l_small.disjoint_from(&l_huge), Some(true));
        assert_eq!(l_10k.disjoint_from(&l_huge), Some(false));

        // Pattern + huge length interval interactions (zero length automaton states).
        let d8 = lang("\\d{8}");
        let d4 = lang("\\d{4}");
        assert_eq!(d8.subset_of(&l_10k), Some(true));
        assert_eq!(d8.disjoint_from(&Lang::length(1, Some(7)).unwrap()), Some(true));
        assert_eq!(d4.disjoint_from(&d8), Some(true));
        assert_eq!(l_small.subset_of(&d8), Some(false));

        // Periodic pattern (even lengths only) intersected with huge odd exact length -> empty!
        let even = lang("(ab)*");
        let odd_huge = Lang::length(10_001, Some(10_001)).unwrap();
        let even_huge = Lang::length(10_000, Some(10_000)).unwrap();
        assert_eq!(even.disjoint_from(&odd_huge), Some(true));
        assert_eq!(even.disjoint_from(&even_huge), Some(false));
        let inter_empty = Lang::combine(&[&even, &odd_huge], |v| v[0] && v[1]).unwrap();
        assert!(inter_empty.is_empty());
        let inter_one = Lang::combine(&[&even, &even_huge], |v| v[0] && v[1]).unwrap();
        assert_eq!(inter_one.size(), Some(1));
        assert_eq!(inter_one.witness().unwrap(), "ab".repeat(5_000));

        // Exact counting on unary/polynomial pattern with huge interval via matrix doubling.
        let a_plus = lang("a+");
        let a_star = lang("a*");
        let a_5k_10k = Lang::combine(&[&a_plus, &Lang::length(5_000, Some(10_000)).unwrap()], |v| v[0] && v[1]).unwrap();
        let a_star_5k_10k = Lang::combine(&[&a_star, &Lang::length(5_000, Some(10_000)).unwrap()], |v| v[0] && v[1]).unwrap();
        assert_eq!(a_5k_10k.size(), Some(5_001));
        assert_eq!(*a_5k_10k, *a_star_5k_10k);
        let a_1m = Lang::combine(&[&a_plus, &Lang::length(1, Some(1_000_000)).unwrap()], |v| v[0] && v[1]).unwrap();
        assert_eq!(a_1m.size(), Some(1_000_000));

        // Complement of `a*` at length 0 is empty, so `a* ∩ len(0,0)` simplifies to `len(0,0)`.
        let len0 = Lang::length(0, Some(0)).unwrap();
        assert_eq!(len0.subset_of(&a_star), Some(true));
        assert_eq!(len0.subset_of(&a_plus), Some(false));
        let a_star_0 = Lang::combine(&[&a_star, &len0], |v| v[0] && v[1]).unwrap();
        assert_eq!(*a_star_0, *len0);
        assert_eq!(a_star_0.size(), Some(1));
        assert_eq!(a_star_0.enumerate(10).unwrap(), vec![""]);

        // Atoms across many large length intervals + patterns.
        let atoms = Lang::atoms(&[&l_small, &l_10k, &d4, &d8]).unwrap();
        assert!(!atoms.is_empty());
        // Every atom must be non-empty and pairwise disjoint.
        for (i, (_, ai)) in atoms.iter().enumerate() {
            assert!(!ai.is_empty());
            assert!(ai.witness().is_some());
            for (_, aj) in &atoms[i + 1..] {
                assert_eq!(ai.disjoint_from(aj), Some(true));
            }
        }
    }
}
