//! The per-run EL frontend check (docs/EL-RUST-REFINEMENT.md section 17).
//!
//! Under `KM_ELFRONT_CHECKER=PATH` the bare EL route writes, after `to_nf`,
//! one dump file with the interner's names, the clause rows that `nf_all`
//! read, the source recorded by the frontend (`frontend::el_front`) as an EL
//! node table, and untrusted readings of every concept and Skolem function;
//! it runs the Lean checker `PATH DUMP` and appends `ACCEPT …` or `REFUSE …`
//! to `KM_ELFRONT_LOG`, which `km classify --el-front-checker` reads before
//! it publishes. Everything here is untrusted except the faithful writing of
//! the names, the rows and the source axioms: the readings are hints the
//! checker verifies.

use crate::frontend::el_front::{ElFrontSource, SrcAxiom};
use crate::frontend::syntax::{Concept, Role};
use std::collections::HashMap;
use std::fmt::Write as _;
use std::sync::Arc;

pub const CHECKER_ENV: &str = "KM_ELFRONT_CHECKER";
pub const LOG_ENV: &str = "KM_ELFRONT_LOG";

pub fn requested() -> bool {
    std::env::var_os(CHECKER_ENV).is_some()
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Node {
    Cls(u32),
    Top,
    Bot,
    And(Vec<usize>),
    Ex(u32, usize),
}

struct Dumper {
    names: Vec<String>,
    ids: HashMap<String, u32>,
    nodes: Vec<Node>,
    node_ids: HashMap<Node, usize>,
}

impl Dumper {
    fn id(&mut self, s: &str) -> u32 {
        if let Some(&i) = self.ids.get(s) {
            return i;
        }
        let i = self.names.len() as u32;
        self.names.push(s.to_string());
        self.ids.insert(s.to_string(), i);
        i
    }

    fn node(&mut self, n: Node) -> usize {
        if let Some(&i) = self.node_ids.get(&n) {
            return i;
        }
        let i = self.nodes.len();
        self.nodes.push(n.clone());
        self.node_ids.insert(n, i);
        i
    }

    fn concept(&mut self, c: &Concept) -> Result<usize, String> {
        Ok(match c {
            Concept::Name(n) => {
                let i = self.id(n);
                self.node(Node::Cls(i))
            }
            Concept::Top => self.node(Node::Top),
            Concept::Bottom => self.node(Node::Bot),
            Concept::And(cs) => {
                let mut kids = Vec::with_capacity(cs.len());
                for d in cs {
                    let k = self.concept(d)?;
                    if !kids.contains(&k) {
                        kids.push(k);
                    }
                }
                self.node(Node::And(kids))
            }
            Concept::Exists(Role::Name(r), f) => {
                let k = self.concept(f)?;
                let r = self.id(r);
                self.node(Node::Ex(r, k))
            }
            other => {
                let text = format!("{other:?}");
                return Err(format!("concept outside EL: {}", &text[..text.len().min(80)]));
            }
        })
    }
}

/// Whether a name is KM's own (mirror of `calc::is_internal_concept`).
fn internal(name: &str) -> bool {
    crate::calc::is_internal_concept(name)
}

/// Write the dump and run the checker. `Ok(line)` when it accepts.
pub fn check_run(
    names: &[Arc<str>],
    atoms: &[[u32; 8]],
    cls: &[[u32; 3]],
) -> Result<String, String> {
    let t0 = std::time::Instant::now();
    let src: ElFrontSource = crate::frontend::el_front::load()?;
    if !src.unsupported.is_empty() {
        return Err(format!("source outside the checked fragment: {}", src.unsupported.join(", ")));
    }
    let mut d = Dumper {
        names: names.iter().map(|s| s.to_string()).collect(),
        ids: HashMap::new(),
        nodes: Vec::new(),
        node_ids: HashMap::new(),
    };
    for (i, s) in d.names.iter().enumerate() {
        if s.contains('\n') {
            return Err("a name contains a line break".into());
        }
        d.ids.insert(s.clone(), i as u32);
    }
    let n_clause_names = d.names.len();
    // the source axioms
    let mut axs: Vec<String> = Vec::new();
    let mut chain_list: Vec<(u32, u32, u32)> = Vec::new();
    let mut supers: HashMap<u32, Vec<u32>> = HashMap::new();
    for a in &src.axioms {
        let line = match a {
            SrcAxiom::Sub(c, e) => format!("s {} {}", d.concept(c)?, d.concept(e)?),
            SrcAxiom::Equiv(c, e) => format!("q {} {}", d.concept(c)?, d.concept(e)?),
            SrcAxiom::Disj(c, e) => format!("d {} {}", d.concept(c)?, d.concept(e)?),
            SrcAxiom::Dom(r, c) => {
                let r = d.id(r);
                format!("o {} {}", r, d.concept(c)?)
            }
            SrcAxiom::RSub(r, s) => {
                let (a, b) = (d.id(r), d.id(s));
                supers.entry(a).or_default().push(b);
                format!("i {a} {b}")
            }
            SrcAxiom::Chain(r1, r2, s) => {
                let (a1, a2, b) = (d.id(r1), d.id(r2), d.id(s));
                chain_list.push((a1, a2, b));
                format!("h {a1} {a2} {b}")
            }
            SrcAxiom::Trans(r) => {
                let r = d.id(r);
                chain_list.push((r, r, r));
                format!("T {r}")
            }
            SrcAxiom::Refl(r) => format!("F {}", d.id(r)),
            SrcAxiom::Sym(r) => format!("Y {}", d.id(r)),
        };
        axs.push(line);
    }
    // definer readings
    let mut reading: HashMap<u32, Vec<usize>> = HashMap::new();
    for (q, c) in &src.definers {
        if let Some(&k) = d.ids.get(q.as_str()) {
            if let Ok(n) = d.concept(c) {
                reading.insert(k, vec![n]);
            }
        }
    }
    // named classes (every non-internal name of the clauses)
    for k in 0..n_clause_names as u32 {
        if reading.contains_key(&k) {
            continue;
        }
        let name = d.names[k as usize].clone();
        if !internal(&name) && k >= 2 {
            let n = d.node(Node::Cls(k));
            reading.insert(k, vec![n]);
        }
    }
    let is_aux = |k: u32, reading: &HashMap<u32, Vec<usize>>| !reading.contains_key(&k);
    // the reflexive-transitive closure of the source role inclusions
    let mut up: HashMap<u32, Vec<u32>> = HashMap::new();
    for &r in supers.keys() {
        let mut seen: Vec<u32> = Vec::new();
        let mut todo = vec![r];
        while let Some(x) = todo.pop() {
            for &y in supers.get(&x).map(Vec::as_slice).unwrap_or(&[]) {
                if !seen.contains(&y) && seen.len() < 64 {
                    seen.push(y);
                    todo.push(y);
                }
            }
        }
        up.insert(r, seen);
    }
    // automaton states and other auxiliaries: the least readings that make
    // the clauses with them in the head true (normalised by the RBox)
    let mut aux: HashMap<u32, Vec<usize>> = HashMap::new();
    let top = d.node(Node::Top);
    for _round in 0..64 {
        let mut changed = false;
        for c in cls {
            let (b0, b1, h1) = (c[0] as usize, c[1] as usize, c[2] as usize);
            if h1 != b1 + 1 {
                continue;
            }
            let h = atoms[b1];
            if h[0] != 0 || h[2] != 0 || !is_aux(h[1], &reading) {
                continue;
            }
            let (q, hv) = (h[1], h[3]);
            let body = &atoms[b0..b1];
            let roles: Vec<&[u32; 8]> = body.iter().filter(|a| a[0] == 1).collect();
            let get = |k: u32, aux: &HashMap<u32, Vec<usize>>| -> Vec<usize> {
                reading.get(&k).cloned().or_else(|| aux.get(&k).cloned()).unwrap_or_default()
            };
            let mut new: Vec<usize> = Vec::new();
            if roles.is_empty() {
                if body.iter().any(|a| a[0] != 0 || a[2] != 0 || a[3] != hv) {
                    continue;
                }
                if body.len() == 1 {
                    new = get(body[0][1], &aux);
                } else {
                    let rs: Vec<Vec<usize>> = body.iter().map(|a| get(a[1], &aux)).collect();
                    if rs.iter().all(|r| r.len() == 1) {
                        let mut kids: Vec<usize> = rs.into_iter().map(|r| r[0]).collect();
                        kids.dedup();
                        new = vec![d.node(Node::And(kids))];
                    }
                }
            } else if roles.len() == 1 {
                let r = roles[0];
                if r[2] != 0 || r[5] != 0 || r[3] != hv || r[6] == hv {
                    continue;
                }
                let (s, yv) = (r[1], r[6]);
                let ys: Vec<&[u32; 8]> = body.iter().filter(|a| a[0] == 0).collect();
                if ys.iter().any(|a| a[2] != 0 || a[3] != yv) {
                    continue;
                }
                let fillers: Vec<usize> = if ys.is_empty() {
                    vec![top]
                } else if ys.len() == 1 {
                    get(ys[0][1], &aux)
                } else {
                    let rs: Vec<Vec<usize>> = ys.iter().map(|a| get(a[1], &aux)).collect();
                    if rs.iter().all(|r| r.len() == 1) {
                        let kids: Vec<usize> = rs.into_iter().map(|r| r[0]).collect();
                        vec![d.node(Node::And(kids))]
                    } else {
                        Vec::new()
                    }
                };
                let rs = |a: u32, b: u32| a == b || up.get(&a).is_some_and(|v| v.contains(&b));
                for f in fillers {
                    // `∃s.∃u.c` is `∃t.c` under a chain `a ∘ b ⊑ t` with `s ⊑ a`, `u ⊑ b`
                    // (the exact chain first: the most specific reading)
                    let n = match d.nodes[f].clone() {
                        Node::Ex(u, c) => {
                            let exact = chain_list.iter().find(|(a, b, _)| *a == s && *b == u);
                            match exact.or_else(|| chain_list.iter().find(|(a, b, _)| rs(s, *a) && rs(u, *b))) {
                                Some(&(_, _, t)) => d.node(Node::Ex(t, c)),
                                None => d.node(Node::Ex(s, f)),
                            }
                        }
                        _ => d.node(Node::Ex(s, f)),
                    };
                    new.push(n);
                }
            }
            let entry = aux.entry(q).or_default();
            for n in new {
                if !entry.contains(&n) && entry.len() < 16 {
                    entry.push(n);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (k, v) in aux {
        reading.entry(k).or_insert(v);
    }
    // Skolem functions: `f_Q` witnesses the existential of the definer `Q`
    let mut fr: Vec<usize> = vec![0; d.names.len()];
    for k in 0..n_clause_names {
        if let Some(q) = d.names[k].strip_prefix("f_") {
            if let Some(&qk) = d.ids.get(q) {
                if let Some(r) = reading.get(&qk) {
                    if r.len() == 1 {
                        fr[k] = r[0];
                    }
                }
            }
        }
    }
    // write the dump
    let mut out = String::with_capacity(64 * atoms.len() + 64 * d.names.len());
    out.push_str("KMELFRONT 1\n");
    let _ = writeln!(out, "N {}", d.names.len());
    for s in &d.names {
        out.push_str(s);
        out.push('\n');
    }
    let _ = writeln!(out, "A {}", atoms.len());
    for a in atoms {
        let _ = writeln!(out, "{} {} {} {} {} {} {} {}", a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
    }
    let _ = writeln!(out, "C {}", cls.len());
    for c in cls {
        let _ = writeln!(out, "{} {} {}", c[0], c[1], c[2]);
    }
    let _ = writeln!(out, "X {}", d.nodes.len());
    for n in &d.nodes {
        match n {
            Node::Cls(i) => {
                let _ = writeln!(out, "c {i}");
            }
            Node::Top => out.push_str("t\n"),
            Node::Bot => out.push_str("b\n"),
            Node::And(ks) => {
                let _ = write!(out, "a {}", ks.len());
                for k in ks {
                    let _ = write!(out, " {k}");
                }
                out.push('\n');
            }
            Node::Ex(r, c) => {
                let _ = writeln!(out, "e {r} {c}");
            }
        }
    }
    let _ = writeln!(out, "S {}", axs.len());
    for a in &axs {
        out.push_str(a);
        out.push('\n');
    }
    let _ = writeln!(out, "R {}", d.names.len());
    for k in 0..d.names.len() as u32 {
        let r = reading.get(&k).map(Vec::as_slice).unwrap_or(&[]);
        let _ = write!(out, "{}", r.len());
        for n in r {
            let _ = write!(out, " {n}");
        }
        out.push('\n');
    }
    let _ = writeln!(out, "F {}", fr.len());
    for f in &fr {
        let _ = writeln!(out, "{f}");
    }
    out.push_str("END\n");
    let dir = std::env::var_os("KM_ELFRONT_DIR")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(std::env::temp_dir);
    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let path = dir.join(format!("km-elfront-{}-{stamp}.dump", std::process::id()));
    std::fs::write(&path, out.as_bytes()).map_err(|e| format!("cannot write the dump: {e}"))?;
    let t1 = std::time::Instant::now();
    let checker = std::env::var_os(CHECKER_ENV).ok_or("no checker")?;
    let result = std::process::Command::new(&checker).arg(&path).output();
    let t2 = std::time::Instant::now();
    if std::env::var_os("KM_ELFRONT_KEEP").is_none() {
        let _ = std::fs::remove_file(&path);
    }
    if std::env::var_os("KM_ELC_TIMING").is_some() {
        eprintln!(
            "KM_ELC_TIMING elfront dump={:.3}s ({} MB) check={:.3}s",
            (t1 - t0).as_secs_f64(),
            out.len() >> 20,
            (t2 - t1).as_secs_f64()
        );
    }
    let output = result.map_err(|e| format!("cannot run the checker: {e}"))?;
    let text = String::from_utf8_lossy(&output.stdout);
    let line = text.lines().next().unwrap_or("").to_string();
    if output.status.success() && line.starts_with("ACCEPT el front checked true") {
        Ok(line)
    } else {
        Err(format!("checker: {}", line))
    }
}

static PENDING: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);

/// Record an accepted check until the route has produced its answer.
pub fn set_pending(line: String) {
    *PENDING.lock().unwrap_or_else(|e| e.into_inner()) = Some(line);
}

pub fn take_pending() -> Option<String> {
    PENDING.lock().unwrap_or_else(|e| e.into_inner()).take()
}

/// Append one line to the gate log; a log that cannot be written refuses.
pub fn log(line: &str) -> bool {
    let Some(path) = std::env::var_os(LOG_ENV) else { return true };
    use std::io::Write;
    std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
        .and_then(|mut f| writeln!(f, "{}", line.replace('\n', " ")))
        .is_ok()
}
