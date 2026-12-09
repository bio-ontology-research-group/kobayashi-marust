//! Regular languages of untagged XML strings: the value sets of
//! `xsd:pattern`, `xsd:length`, `xsd:minLength` and `xsd:maxLength` over
//! `xsd:string`, and their Boolean combinations (docs/DATATYPES.md,
//! "Pattern and length facets").
//!
//! A language is a complete deterministic automaton over the Unicode code
//! points, kept minimal and in a canonical numbering, so that two equal
//! languages have equal automata. State 0 is the sink of the words that hold
//! a code point outside the XML `Char` production: no such word is a value
//! of `xsd:string`, and the sink stays rejecting under complement.
//!
//! Everything here is exact or refuses: a pattern this module cannot
//! compile within its bounds, or whose automaton disagrees with the regex
//! matcher on a sample word, has no language (`None`), and the caller
//! publishes the range as not represented.
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::sync::{Arc, Mutex, OnceLock};

/// Bound on the states of one nondeterministic automaton.
const MAX_NFA: usize = 60_000;
/// Bound on the states of one deterministic automaton or product.
const MAX_DFA: usize = 30_000;

/// Sorted, disjoint, non-adjacent inclusive ranges of code points.
type Set = Vec<(u32, u32)>;

const XML_CHARS: [(u32, u32); 5] = [(0x9, 0xA), (0xD, 0xD), (0x20, 0xD7FF), (0xE000, 0xFFFD), (0x10000, 0x10FFFF)];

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
                let number = |s: &str| (!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
                    .then(|| s.parse::<u32>().ok()).flatten();
                match text.split_once(',') {
                    None => { let n = number(&text)?; (n, Some(n)) }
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
                    '\\' | '|' | '.' | '?' | '*' | '+' | '(' | ')' | '{' | '}' | '-' | '[' | ']' | '^' => Some(escaped),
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

/// A regular language of XML strings (see the module comment).
#[derive(Debug, PartialEq, Eq, Hash)]
pub(crate) struct Lang {
    /// Class `i` holds the code points `starts[i] .. starts[i + 1]` (the
    /// last one ends at 0x110000). `starts[0]` is 0.
    starts: Vec<u32>,
    /// `states × classes`, row-major. State 0 is the sink, state 1 the start.
    trans: Vec<u32>,
    accept: Vec<bool>,
}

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

impl Lang {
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
        // The surrogates are not characters; a class never mixes XML and
        // non-XML code points, and only XML classes are counted.
        (end - self.starts[class]) as u128
    }

    fn step(&self, state: u32, class: usize) -> u32 {
        self.trans[state as usize * self.classes() + class]
    }

    pub(crate) fn contains(&self, word: &str) -> bool {
        let mut state = 1u32;
        for c in word.chars() {
            state = self.step(state, self.class_of(c as u32));
        }
        self.accept[state as usize]
    }

    /// Determinize `nfa` from `start` to `end`.
    fn from_nfa(nfa: &Nfa, start: u32, end: u32) -> Option<Lang> {
        let starts = class_starts(nfa.edges.iter().flatten()
            .flat_map(|(set, _)| set.iter().flat_map(|&(lo, hi)| [lo, hi + 1])));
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
        // The empty subset is the dead state of valid words; it is distinct
        // from the sink 0, so it gets its own id on first use.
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
        let accept = subsets.iter().enumerate()
            .map(|(id, subset)| id != 0 && subset.binary_search(&end).is_ok())
            .collect();
        Some(Lang { starts, trans, accept }.minimized())
    }

    /// The minimal automaton of the same language in canonical form.
    fn minimized(&self) -> Lang {
        let classes = self.classes();
        // Moore refinement; the sink keeps a block of its own.
        let mut block: Vec<u32> = (0..self.states())
            .map(|state| if state == 0 { 0 } else { 1 + self.accept[state] as u32 })
            .collect();
        loop {
            let mut ids: HashMap<(u32, Vec<u32>), u32> = HashMap::new();
            let mut next: Vec<u32> = Vec::with_capacity(self.states());
            for state in 0..self.states() {
                let signature: Vec<u32> = (0..classes).map(|class| block[self.step(state as u32, class) as usize]).collect();
                let fresh = ids.len() as u32;
                next.push(*ids.entry((block[state], signature)).or_insert(fresh));
            }
            let stable = ids.len() == block.iter().collect::<BTreeSet<_>>().len();
            block = next;
            if stable {
                break;
            }
        }
        // Canonical numbering: sink 0, start 1, then breadth-first by class.
        let mut number: HashMap<u32, u32> = HashMap::new();
        number.insert(block[0], 0);
        let mut order: Vec<usize> = vec![0];
        let mut queue: VecDeque<usize> = VecDeque::new();
        if block[1] == block[0] {
            unreachable!("the start state accepts or rejects valid words; the sink has its own block");
        }
        number.insert(block[1], 1);
        order.push(1);
        queue.push_back(1);
        while let Some(state) = queue.pop_front() {
            for class in 0..classes {
                let target = self.step(state as u32, class) as usize;
                if !number.contains_key(&block[target]) {
                    number.insert(block[target], order.len() as u32);
                    order.push(target);
                    queue.push_back(target);
                }
            }
        }
        // Merge adjacent classes with equal columns.
        let column = |class: usize| -> Vec<u32> {
            order.iter().map(|&state| number[&block[self.step(state as u32, class) as usize]]).collect()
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
            for column in &columns {
                trans.push(column[row]);
            }
        }
        let accept = order.iter().map(|&state| self.accept[state]).collect();
        Lang { starts, trans, accept }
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
            let lang = Lang::from_nfa(&nfa, start, end)?;
            lang.agrees_with_matcher(pattern).then(|| Arc::new(lang))
        })();
        cache.lock().unwrap().insert(pattern.to_string(), computed.clone());
        computed
    }

    /// Cross-check against the regex matcher on sample words: short words of
    /// the language, and their one-character edits. A disagreement means
    /// this module read the pattern differently from the matcher that
    /// validates it, and the pattern is then not decided.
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
        samples.iter().all(|word| regex.try_is_match(word).ok() == Some(self.contains(word)))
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

    /// States from which an accepting state is reachable.
    fn live(&self) -> Vec<bool> {
        let classes = self.classes();
        let mut reverse: Vec<Vec<u32>> = vec![Vec::new(); self.states()];
        for state in 0..self.states() {
            for class in 0..classes {
                reverse[self.step(state as u32, class) as usize].push(state as u32);
            }
        }
        let mut live = self.accept.clone();
        let mut stack: Vec<u32> = (0..self.states() as u32).filter(|&state| live[state as usize]).collect();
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

    /// The words whose number of characters is between `min` and `max`.
    pub(crate) fn length(min: u32, max: Option<u32>) -> Option<Arc<Lang>> {
        let bound = max.unwrap_or(min) as usize;
        if bound + 4 > MAX_DFA {
            return None;
        }
        // States: 0 sink, 1 + n = n characters read (n ≤ bound), then one
        // state for "more than bound".
        let starts = class_starts([]);
        let over = bound as u32 + 2;
        let mut trans = Vec::new();
        let mut accept = Vec::new();
        for state in 0..=over {
            for &code in &starts {
                trans.push(if state == 0 || !is_xml(code) { 0 } else if state == over { over } else { state + 1 });
            }
            let read = state.wrapping_sub(1);
            accept.push(state != 0 && if state == over { max.is_none() }
                else { read >= min && max.is_none_or(|max| read <= max) });
        }
        Some(Arc::new(Lang { starts, trans, accept }.minimized()))
    }

    /// Every XML string.
    pub(crate) fn all() -> Arc<Lang> {
        Lang::length(0, None).expect("two states")
    }

    /// The finite language of `words`.
    pub(crate) fn words(words: &[&str]) -> Option<Arc<Lang>> {
        let re = Re::Alt(words.iter().map(|word| Re::Cat(word.chars()
            .map(|c| Re::Set(intersect(&vec![(c as u32, c as u32)], &XML_CHARS))).collect())).collect());
        if words.iter().any(|word| word.chars().any(|c| !is_xml(c as u32))) {
            return None;
        }
        let mut nfa = Nfa::default();
        let start = nfa.state()?;
        let end = nfa.add(&re, start)?;
        Lang::from_nfa(&nfa, start, end).map(Arc::new)
    }

    /// The product of `langs`, with the accepting states chosen by `accept`
    /// from the members' verdicts. `None` when the product is too large.
    fn product(langs: &[&Lang], mut signature: impl FnMut(&[bool]) -> u32) -> Option<(Lang, Vec<u32>)> {
        let starts = class_starts(langs.iter().flat_map(|lang| lang.starts.iter().copied()));
        let maps: Vec<Vec<usize>> = langs.iter()
            .map(|lang| starts.iter().map(|&code| lang.class_of(code)).collect())
            .collect();
        let mut ids: HashMap<Vec<u32>, u32> = HashMap::new();
        let mut tuples: Vec<Vec<u32>> = vec![vec![0; langs.len()], vec![1; langs.len()]];
        ids.insert(tuples[0].clone(), 0);
        ids.insert(tuples[1].clone(), 1);
        let mut trans: Vec<u32> = vec![0; starts.len()];
        let mut at = 1usize;
        while at < tuples.len() {
            let tuple = tuples[at].clone();
            for class in 0..starts.len() {
                let target: Vec<u32> = langs.iter().enumerate()
                    .map(|(index, lang)| lang.step(tuple[index], maps[index][class]))
                    .collect();
                let id = match ids.get(&target) {
                    Some(&id) => id,
                    None => {
                        if tuples.len() >= MAX_DFA {
                            if std::env::var_os("KM_DT_AUDIT").is_some() {
                                eprintln!("KM_DT_AUDIT product of {} languages over {} states, {} classes: {:?}",
                                    langs.len(), MAX_DFA, starts.len(),
                                    langs.iter().map(|lang| lang.states()).collect::<Vec<_>>());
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
        let mut verdicts = vec![false; langs.len()];
        let signatures: Vec<u32> = tuples.iter().enumerate().map(|(id, tuple)| {
            if id == 0 {
                return u32::MAX;
            }
            for (index, lang) in langs.iter().enumerate() {
                verdicts[index] = lang.accept[tuple[index] as usize];
            }
            signature(&verdicts)
        }).collect();
        let accept = vec![false; tuples.len()];
        Some((Lang { starts, trans, accept }, signatures))
    }

    /// The Boolean combination `combine` of `langs`.
    pub(crate) fn combine(langs: &[&Lang], combine: impl Fn(&[bool]) -> bool) -> Option<Arc<Lang>> {
        let (mut product, signatures) = Lang::product(langs, |verdicts| combine(verdicts) as u32)?;
        product.accept = signatures.iter().map(|&signature| signature == 1).collect();
        Some(Arc::new(product.minimized()))
    }

    /// The non-empty atoms of the Boolean algebra `langs` generate, each with
    /// the members that contain it. The atom outside every member is left out.
    pub(crate) fn atoms(langs: &[&Lang]) -> Option<Vec<(Vec<bool>, Arc<Lang>)>> {
        let mut table: BTreeMap<Vec<bool>, u32> = BTreeMap::new();
        let (product, signatures) = Lang::product(langs, |verdicts| {
            let fresh = table.len() as u32;
            *table.entry(verdicts.to_vec()).or_insert(fresh)
        })?;
        let mut out = Vec::new();
        for (verdicts, id) in table {
            if !verdicts.iter().any(|&inside| inside) {
                continue;
            }
            let atom = Lang {
                starts: product.starts.clone(),
                trans: product.trans.clone(),
                accept: signatures.iter().map(|&signature| signature == id).collect(),
            }.minimized();
            if !atom.is_empty() {
                out.push((verdicts, Arc::new(atom)));
            }
        }
        Some(out)
    }

    pub(crate) fn is_empty(&self) -> bool {
        !self.live()[1]
    }

    /// The number of words; `u128::MAX` for an infinite language or a
    /// number beyond the arithmetic.
    pub(crate) fn size(&self) -> u128 {
        let live = self.live();
        if !live[1] {
            return 0;
        }
        // Depth-first over the live states: a back edge is a cycle through
        // live states, so the language is infinite.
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
                Some(known) => *total = total.saturating_add(known.saturating_mul(self.class_size(current))),
                None => {
                    // Revisit this class once the target is counted.
                    *class -= 1;
                    on_path[target as usize] = true;
                    stack.push((target, 0, self.accept[target as usize] as u128));
                }
            }
        }
        count[1].unwrap_or(u128::MAX)
    }

    /// Every word, in a fixed order, when there are at most `cap`.
    pub(crate) fn enumerate(&self, cap: usize) -> Option<Vec<String>> {
        if self.size() > cap as u128 {
            return None;
        }
        let live = self.live();
        let mut out = Vec::new();
        let mut stack: Vec<(u32, String)> = vec![(1, String::new())];
        while let Some((state, word)) = stack.pop() {
            if !live[state as usize] {
                continue;
            }
            if self.accept[state as usize] {
                out.push(word.clone());
            }
            for class in 0..self.classes() {
                let target = self.step(state, class);
                if !live[target as usize] {
                    continue;
                }
                let end = self.starts.get(class + 1).copied().unwrap_or(0x110000);
                for code in self.starts[class]..end {
                    let Some(c) = char::from_u32(code) else { continue };
                    let mut next = word.clone();
                    next.push(c);
                    stack.push((target, next));
                }
            }
        }
        out.sort();
        Some(out)
    }

    /// A shortest word, if any.
    pub(crate) fn witness(&self) -> Option<String> {
        let mut from: Vec<Option<(u32, usize)>> = vec![None; self.states()];
        let mut seen = vec![false; self.states()];
        seen[1] = true;
        let mut queue: VecDeque<u32> = VecDeque::from([1]);
        while let Some(state) = queue.pop_front() {
            if self.accept[state as usize] {
                let mut word: Vec<char> = Vec::new();
                let mut at = state;
                while let Some((previous, class)) = from[at as usize] {
                    word.push(char::from_u32(self.starts[class])?);
                    at = previous;
                }
                return Some(word.into_iter().rev().collect());
            }
            for class in 0..self.classes() {
                let target = self.step(state, class);
                if target != 0 && !seen[target as usize] {
                    seen[target as usize] = true;
                    from[target as usize] = Some((state, class));
                    queue.push_back(target);
                }
            }
        }
        None
    }

    pub(crate) fn subset_of(&self, other: &Lang) -> Option<bool> {
        Lang::combine(&[self, other], |v| v[0] && !v[1]).map(|difference| difference.is_empty())
    }

    pub(crate) fn disjoint_from(&self, other: &Lang) -> Option<bool> {
        Lang::combine(&[self, other], |v| v[0] && v[1]).map(|common| common.is_empty())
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
        for (word, inside) in [("K1", true), ("K2a", true), ("K2ac", true), ("K10", true), ("K2", false), ("K", false), ("", false), ("K100", false)] {
            assert_eq!(l.contains(word), inside, "{word}");
        }
        assert_eq!(l.size(), 4);
        assert_eq!(l.enumerate(10).unwrap(), ["K1", "K10", "K2a", "K2ac"]);
    }

    #[test]
    fn classes_escapes_and_quantities() {
        let l = lang("\\s*(\\d(.\\d{1,4})?|[1-8]\\d)\\s*[WEwe]");
        assert!(l.contains(" 5.1234 W"));
        assert!(l.contains("85e"));
        assert!(!l.contains("95e"));
        assert_eq!(l.size(), u128::MAX);
        let l = lang("[a-z-[aeiou]]{2}");
        assert_eq!(l.size(), 21 * 21);
        assert!(l.contains("bc") && !l.contains("ba"));
        assert_eq!(lang("O([1-9][0-9][0-9])").size(), 900);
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
        assert_eq!(Lang::all().size(), u128::MAX);
    }

    #[test]
    fn length_languages_count_characters() {
        let l = Lang::length(0, Some(1)).unwrap();
        let chars: u128 = XML_CHARS.iter().map(|&(lo, hi)| (hi - lo + 1) as u128).sum();
        assert_eq!(l.size(), 1 + chars);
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
        let sizes: BTreeMap<Vec<bool>, u128> = atoms.iter().map(|(inside, atom)| (inside.clone(), atom.size())).collect();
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
}
