//! Source-preserving, bounded compilation of DL-safe object/constant-data rules.
//! Non-rule nodes survive at token level, except data assertions are expressed
//! as equivalent singleton-value class assertions. This is a development
//! compiler; its result still needs ordinary source admission and native reasoning.
use super::{data_rules, ground_rules, iri::IriRegistry, parse, profile::SourceProfileBuilder,
    sexpr::{Node, Parser}, syntax::{Axiom, Concept, Role, RuleAtom}};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

#[derive(Clone)]
pub struct GroundedRuleSource {
    pub text: String,
    pub source_rules: u64,
    pub instances: usize,
    pub private_classes: BTreeSet<String>,
    pub private_individuals: BTreeSet<String>,
    pub private_roles: BTreeSet<String>,
}

static CACHED_GROUNDED_SOURCE: Mutex<
    Option<(
        Arc<str>,
        usize,
        super::synthetic::SyntheticEntities,
        Result<GroundedRuleSource, String>,
    )>,
> = Mutex::new(None);
fn render(node: &Node<'_>) -> String {
    match node {
        Node::Atom(s) => s.to_string(),
        Node::List("Prefix", args) if args.iter().all(|a| a.as_atom().is_some()) => {
            format!(
                "Prefix({})",
                args.iter().filter_map(Node::as_atom).collect::<String>()
            )
        }
        Node::List(h, args) => {
            let refs: Vec<&Node<'_>> = args.iter().collect();
            let mut out = format!("{h}(");
            let mut i = 0;
            let mut first = true;
            while i < refs.len() {
                if !first {
                    out.push(' ');
                }
                first = false;
                if let Some((glued, used)) = super::parse::glue_literal(&refs, i) {
                    out.push_str(&glued);
                    i += used;
                } else {
                    out.push_str(&render(refs[i]));
                    i += 1;
                }
            }
            out.push(')');
            out
        }
    }
}

/// `text` with every `<iri>` that `source` spells as one prefixed name in
/// that spelling, and with the prefix declarations of `source` that `text`
/// lacks. Quoted literals are copied unchanged.
fn respell_as_source(text: &str, source: &str) -> String {
    let mut prefix_map: std::collections::BTreeMap<String, String> = Default::default();
    let mut prefixes: Vec<(String, String, String)> = Vec::new();
    let mut parser = Parser::new(source);
    while parser.peek() == Some("Prefix") {
        let Ok(node) = parser.parse() else { break };
        let declaration = render(&node);
        let Node::List(_, args) = node else { break };
        let parts: Option<Vec<&str>> = args.iter().map(Node::as_atom).collect();
        let Some(definition) = parts.map(|p| p.concat()) else { continue };
        if let Some((prefix, value)) = definition.split_once(":=") {
            if let Some(iri) = value.strip_prefix('<').and_then(|v| v.strip_suffix('>')) {
                prefix_map.insert(prefix.to_string(), iri.to_string());
                prefixes.push((prefix.to_string(), iri.to_string(), declaration));
            }
        }
    }
    let mut spelled: std::collections::HashMap<String, Option<String>> = Default::default();
    for token in super::sexpr::tokens(source) {
        if token.starts_with('"') || token.starts_with('<') { continue }
        let Some(full) = super::iri::resolve_token(token, &prefix_map) else { continue };
        let entry = spelled.entry(full.into_owned()).or_insert_with(|| Some(token.to_string()));
        if entry.as_deref() != Some(token) { *entry = None }
    }
    // An IRI the source also writes in full keeps its full form, and any
    // abbreviated spelling `p:x` that collides with a full IRI `<p:x>` keeps
    // its full form too.
    let mut full_iris: std::collections::HashSet<&str> = Default::default();
    for token in super::sexpr::tokens(source) {
        if let Some(iri) = token.strip_prefix('<').and_then(|t| t.strip_suffix('>')) {
            full_iris.insert(iri);
            if let Some(entry) = spelled.get_mut(iri) { *entry = None }
        }
    }
    for entry in spelled.values_mut() {
        if entry.as_deref().is_some_and(|tok| full_iris.contains(tok)) {
            *entry = None;
        }
    }
    let existing_prefixes = {
        let mut p = Parser::new(text);
        let mut declared: std::collections::HashSet<String> = Default::default();
        while p.peek() == Some("Prefix") {
            let Ok(Node::List(_, args)) = p.parse() else { break };
            let Some(parts): Option<Vec<&str>> = args.iter().map(Node::as_atom).collect() else { continue };
            if let Some((prefix, _)) = parts.concat().split_once(":=") {
                declared.insert(prefix.to_string());
            }
        }
        declared
    };
    let mut out = String::with_capacity(text.len());
    for (prefix, _, declaration) in &prefixes {
        if !existing_prefixes.contains(prefix.as_str()) {
            out.push_str(declaration);
            out.push('\n');
        }
    }
    let bytes = text.as_bytes();
    let (mut i, mut start) = (0usize, 0usize);
    while i < bytes.len() {
        match bytes[i] {
            b'"' => {
                i += 1;
                while i < bytes.len() && bytes[i] != b'"' {
                    if bytes[i] == b'\\' { i += 1 }
                    i += 1;
                }
                i += 1;
            }
            b'<' => match text[i + 1..].find('>') {
                Some(len) => {
                    let iri = &text[i + 1..i + 1 + len];
                    if let Some(Some(token)) = spelled.get(iri) {
                        out.push_str(&text[start..i]);
                        out.push_str(token);
                        start = i + len + 2;
                    }
                    i += len + 2;
                }
                None => i += 1,
            },
            _ => i += 1,
        }
    }
    out.push_str(&text[start.min(text.len())..]);
    out
}

fn retained_axiom(node: &Node<'_>, definitions:&mut BTreeMap<String,String>,
    occupied:&mut BTreeSet<String>, next_assertion: &mut usize) -> Result<String,String> {
    let Node::List(kind,args) = node else { return Ok(render(node)) };
    if !matches!(*kind,"DataPropertyAssertion"|"NegativeDataPropertyAssertion") {
        return Ok(render(node));
    }
    let logical=parse::strip_annotations(args);
    let property=logical.first().and_then(|n|n.as_atom()).ok_or("data assertion lacks property")?;
    let individual=logical.get(1).and_then(|n|n.as_atom()).ok_or("data assertion lacks individual")?;
    let (literal,used)=parse::glue_literal(&logical,2).ok_or("data assertion lacks literal")?;
    if logical.len()!=2+used {
        return Err("data assertion has no exact supported literal value".into());
    }
    if !data_rules::exact_rule_literal(&literal) {
        // A language-tagged string is one fixed value of rdf:PlainLiteral;
        // the assertion is the same axiom as the class assertion below.
        let tagged = literal.rfind('"').is_some_and(|close| {
            let tag = &literal[close + 1..];
            tag.len() > 1 && tag.starts_with('@') && tag[1..].chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
        });
        if !tagged { return Err("data assertion has no exact supported literal value".into()); }
    }
    let value=format!("DataHasValue({property} {literal})");
    let alias=definitions.entry(value).or_insert_with(|| {
        loop {
            let name=format!("__ground_assertion_{}", *next_assertion);
            *next_assertion += 1;
            if occupied.insert(name.clone()) {break format!("<urn:km:ground-rule#{name}>")}
        }
    }).clone();
    let concept=if *kind=="NegativeDataPropertyAssertion" {format!("ObjectComplementOf({alias})")} else {alias};
    let annotations=args.iter().filter(|n|n.head()==Some("Annotation")).map(render).collect::<Vec<_>>().join(" ");
    Ok(format!("ClassAssertion({annotations} {concept} {individual})"))
}

pub fn compile(text: &str, max_instances: usize) -> Result<GroundedRuleSource, String> {
    if text.len() > 1024 * 1024 * 1024 { return Err("ground-rule source exceeds its size bound".into()); }
    let active_synth = super::synthetic::current();
    if let Some((_, _, _, cached)) = CACHED_GROUNDED_SOURCE
        .lock()
        .unwrap_or_else(|e| e.into_inner())
        .as_ref()
        .filter(|(src, max_inst, synth, _)| {
            *max_inst == max_instances && synth == &active_synth && &**src == text
        })
    {
        return cached.clone();
    }
    let result = compile_uncached(text, max_instances);
    *CACHED_GROUNDED_SOURCE.lock().unwrap_or_else(|e| e.into_inner()) =
        Some((Arc::from(text), max_instances, active_synth, result.clone()));
    result
}

/// The finite concrete-rule gate (`finite_data_rules::Scan`) reads full IRIs
/// and the standard prefixes only. A source with its own prefixes (the W3C
/// OWL 2 key tests: `Prefix(:=<http://example.org/>)`, `HasKey(... (:hasSSN))`)
/// is expanded to full IRIs, and its other prefix declarations dropped, so
/// the gate sees the same ontology. `None` when no expansion is needed; an
/// error when a dropped prefix is still used (in an annotation, say).
fn expand_for_finite_scan(text: &str) -> Result<Option<String>, String> {
    const STANDARD: [&str; 5] = [
        "owl:=<http://www.w3.org/2002/07/owl#>",
        "rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>",
        "rdfs:=<http://www.w3.org/2000/01/rdf-schema#>",
        "xsd:=<http://www.w3.org/2001/XMLSchema#>",
        "xml:=<http://www.w3.org/XML/1998/namespace>",
    ];
    let full = super::builtin_aliases::canonicalize_full(text)?;
    let mut parser = super::sexpr::Parser::new(&full);
    let mut kept = String::new();
    let mut dropped: Vec<String> = Vec::new();
    while parser.peek() == Some("Prefix") {
        let Ok(super::sexpr::Node::List("Prefix", args)) = parser.parse() else {
            return Err("ground-rule source: malformed Prefix".into());
        };
        let Some(parts): Option<Vec<&str>> = args.iter().map(super::sexpr::Node::as_atom).collect() else {
            return Err("ground-rule source: malformed Prefix".into());
        };
        let decl = parts.concat();
        if STANDARD.contains(&decl.as_str()) {
            kept.push_str(&format!("Prefix({decl})\n"));
        } else {
            dropped.push(decl.split(":=").next().unwrap_or("").to_owned());
        }
    }
    if dropped.is_empty() {
        return Ok(None);
    }
    let start = full.find("Ontology").ok_or("ground-rule source: no Ontology")?;
    let body = &full[start..];
    for token in super::sexpr::tokens(body) {
        if token.starts_with('"') || token.starts_with('<') { continue; }
        if let Some((prefix, _)) = token.split_once(':') {
            if dropped.iter().any(|d| d == prefix) {
                return Err(format!("ground-rule source: prefixed name {token} outside logical positions"));
            }
        }
    }
    Ok(Some(kept + body))
}

fn compile_uncached(text: &str, max_instances: usize) -> Result<GroundedRuleSource, String> {
    if text.len() > 1024 * 1024 * 1024 { return Err("ground-rule source exceeds its size bound".into()); }
    let expanded = if text.contains("DLSafeRule") && text.contains("DataPropertyAtom") {
        expand_for_finite_scan(text)?
    } else {
        None
    };
    let text = expanded.as_deref().unwrap_or(text);
    // Prototype integration: guarded finite numeric profiles precede rule
    // compilation; every resulting source axiom still faces native admission.
    // A rule source the numeric step cannot treat is compiled as it is: the
    // step only prepares numeric ranges for the native route, and the rules
    // have no other exact route. A rule-free source keeps the refusal.
    let normalized = match super::numeric_source::normalize(text, 256) {
        Ok(normalized) => normalized,
        Err(_) if text.contains("DLSafeRule") => None,
        Err(reason) => return Err(reason),
    };
    let original = text;
    let text = normalized.as_deref().unwrap_or(text);
    let mut registry = IriRegistry::new();
    let mut profile = SourceProfileBuilder::new();
    let mut finite_scan = (text.contains("DLSafeRule") && text.contains("DataPropertyAtom"))
        .then(|| super::finite_data_rules::Scan::new(text));
    let ontology = parse::parse_axioms_observed(&mut registry,text,|node| {
        profile.observe(node);
        if let Some(scan) = &mut finite_scan {
            scan.observe(node);
        }
    }).map_err(|e|e.0)?;
    let active_skolems = super::synthetic::current().skolem_individuals;
    let source_prefixes = if !active_skolems.is_empty() {
        super::fresh_iri::parse_prefixes(text)
    } else {
        Vec::new()
    };
    let names = profile
        .rule_individual_names_excluding(&active_skolems, |raw| {
            super::fresh_iri::expand_token(raw, &source_prefixes)
                .unwrap_or_else(|| raw.trim_matches(['<', '>']).to_string())
        })
        .iter()
        .map(|n| registry.short(n))
        .collect::<BTreeSet<_>>();
    let source = profile.finish(text.len() as u64).source;
    if source.imports != 0 { return Err("ground-rule source imports require closure evidence".into()); }
    if source.rule_axioms == 0 && text.len() > 4 * 1024 * 1024 {
        return Err("ground-rule source exceeds development size bound".into());
    }
    let has_data_assertions = ["DataPropertyAssertion", "NegativeDataPropertyAssertion"]
        .iter().any(|kind| source.axiom_types.get(*kind).copied().unwrap_or(0) != 0);
    if source.rule_axioms == 0 && !has_data_assertions {
        return Err("source has neither rules nor data assertions to normalize".into());
    }
    let mut finite_values = finite_scan.as_ref().map(|s| s.values.clone()).unwrap_or_default();
    finite_values.sort();
    finite_values.dedup();
    let mut rules: Vec<Axiom> = ontology.rules().cloned().collect();
    let mut covered_rules = rules.len() as u64;
    for rule in ontology.datatype_rules() {
        if let Some(lowered) = data_rules::constant_data_rule_plan(rule) {
            rules.push(lowered);
            covered_rules += 1;
        } else if finite_scan.as_ref().is_some_and(super::finite_data_rules::Scan::certified) {
            let lowered = data_rules::finite_data_rule_plan(rule, &finite_values, 100_000)
                .ok_or("concrete rule requires exact nonconstant normalization")?;
            rules.extend(lowered);
            covered_rules += 1;
        } else {
            return Err("concrete rule requires exact nonconstant normalization".into());
        }
    }
    // A rule written twice is covered by its one parsed copy.
    covered_rules += ontology.duplicate_abox_axioms("DLSafeRule") + ontology.duplicate_abox_axioms("DataRule");
    if covered_rules != source.rule_axioms {
        return Err("ground-rule source/parsed rule coverage mismatch".into());
    }
    let role_bound = if source.rule_axioms > 0 && (names.len() >= 16 || rules.len() >= 16) {
        super::named_role_bound::NamedRoleBound::compute(text)
    } else {
        None
    };
    if let Some(bound) = &role_bound {
        rules.retain(|rule| bound.has_reachable_binding(rule));
    }
    let mut occupied: BTreeSet<_> = registry.owned_names().into_iter().collect();
    occupied.extend(super::sexpr::tokens(text).map(super::iri::short_base));
    for iri in super::fresh_iri::used_full_iris_with_prefix(text, "urn:km:ground-rule#") {
        if let Some(local) = iri.strip_prefix("urn:km:ground-rule#") {
            occupied.insert(local.to_string());
        }
    }
    // Keep concrete restrictions in independently checked source definitions.
    // The grounded object joins then refer to atomic classes, without moving a
    // datatype expression into an unsupported compound source-axiom position.
    let mut definitions: BTreeMap<Concept,String> = BTreeMap::new();
    let mut alias_definitions: BTreeMap<String, Concept> = BTreeMap::new();
    let mut next=0usize;
    for rule in &mut rules {
        let Axiom::Rule(body,head)=rule else {unreachable!()};
        for atom in body.iter_mut().chain(head.iter_mut()) {
            let RuleAtom::Class(c,_) = atom else {continue};
            if matches!(c,Concept::Name(_)) {continue}
            let alias=definitions.entry(c.clone()).or_insert_with(||loop {
                let name=format!("__ground_rule_atom_{next}");next+=1;
                if occupied.insert(name.clone()) {break name}
            }).clone();
            alias_definitions.insert(alias.clone(), c.clone());
            *c=Concept::Name(alias);
        }
    }
    // Every rule constant individual must belong to the named domain collected
    // by `SourceProfileBuilder`. Fail closed before `rule_chains` or any other
    // compiler can consume a rule that omits a constant from `ObjectOneOf`.
    for rule in &rules {
        if let Axiom::Rule(body, head) = rule {
            for atom in body.iter().chain(head.iter()) {
                let ind_terms: &[&super::syntax::RuleTerm] = match atom {
                    RuleAtom::Class(_, a) => &[a],
                    RuleAtom::Role(_, a, b) | RuleAtom::Same(a, b) | RuleAtom::Diff(a, b) => &[a, b],
                    _ => &[],
                };
                for term in ind_terms {
                    if let super::syntax::RuleTerm::Ind(ind) = term {
                        if !names.contains(ind) {
                            return Err("rule constant missing from named domain".into());
                        }
                    }
                }
            }
        }
    }
    // Rules with one object-property head atom and a tree-shaped body become
    // one property chain each (`rule_chains`), where the chains keep the
    // property hierarchy regular and the head property may be non-simple.
    // The other rules go to the grounding compilers below.
    let chain_guard = loop {
        let name = format!("__ground_chain_domain_{next}"); next += 1;
        if occupied.insert(name.clone()) { break name }
    };
    let mut chain_fresh: Vec<String> = Vec::new();
    let mut chain_rules: Vec<super::rule_chains::ChainRule> = Vec::new();
    // Not beside data properties: the chains use self restrictions, and the
    // native route's object guard for data values does not apply with those.
    if role_bound.is_none() && source.distinct_data_properties == 0
        && std::env::var_os("KM_NO_RULE_CHAINS").is_none() {
        let guard = Concept::Name(chain_guard.clone());
        let mut fresh = || loop {
            let name = format!("__ground_chain_loop_{next}"); next += 1;
            if occupied.insert(name.clone()) { chain_fresh.push(name.clone()); break name }
        };
        let mut candidates: Vec<(usize, super::rule_chains::ChainRule)> = Vec::new();
        for (index, rule) in rules.iter().enumerate() {
            let Axiom::Rule(body, head) = rule else { continue };
            if let Some(chain) = super::rule_chains::encode(body, head, &guard, &mut fresh) {
                candidates.push((index, chain));
            } else if std::env::var_os("KM_TIMING").is_some() {
                eprintln!("KM_TIMING rule not a chain: {body:?} -> {head:?}");
            }
        }
        if !candidates.is_empty() {
            let source_name = |n: &str| -> Option<String> {
                if n == chain_guard || chain_fresh.iter().any(|f| f == n) {
                    return Some(format!("<urn:km:ground-rule#{n}>"));
                }
                if !registry.is_named_iri(n) { return None }
                let iri = registry.full_iri(n);
                if iri.contains("://") || iri.starts_with("urn:") { Some(format!("<{iri}>")) }
                else if iri.contains(':') { Some(iri) } else { None }
            };
            fn collect_has_self<'a>(c: &'a Concept, out: &mut Vec<&'a Role>) {
                match c {
                    Concept::HasSelf(r) => out.push(r),
                    Concept::Not(inner)
                    | Concept::Exists(_, inner)
                    | Concept::Forall(_, inner)
                    | Concept::AtLeast(_, _, inner)
                    | Concept::AtMost(_, _, inner) => collect_has_self(inner, out),
                    Concept::And(cs) | Concept::Or(cs) => {
                        for d in cs {
                            collect_has_self(d, out);
                        }
                    }
                    Concept::Top | Concept::Bottom | Concept::Name(_) | Concept::Nominal(_) => {}
                }
            }
            let chain_text = |chain: &super::rule_chains::ChainRule| -> Option<String> {
                let steps: Option<Vec<String>> = chain.chain.iter().map(|r| match r {
                    Role::Name(n) => source_name(n),
                    Role::Inverse(n) => source_name(n).map(|n| format!("ObjectInverseOf({n})")),
                    Role::Universal => None,
                }).collect();
                let mut axioms = format!(
                    "SubObjectPropertyOf(ObjectPropertyChain({}) {})\n",
                    steps?.join(" "),
                    source_name(&chain.head)?
                );
                // `rule_chains` compiles `r(?x, ?x)` into `ObjectHasSelf(r)`
                // inside `chain.loops`; include every emitted `ObjectHasSelf`
                // in the role-conformance trial so non-simple roles (transitive,
                // property-chain targets, superproperties thereof, or targets
                // of other chain rules) are rejected cleanly and left to
                // `ground_rules`.
                let mut self_roles = Vec::new();
                for (_, class) in &chain.loops {
                    collect_has_self(class, &mut self_roles);
                }
                for r in self_roles {
                    let rendered = match r {
                        Role::Name(n) => source_name(n)?,
                        Role::Inverse(n) => format!("ObjectInverseOf({})", source_name(n)?),
                        Role::Universal => "<http://www.w3.org/2002/07/owl#topObjectProperty>".to_string(),
                    };
                    axioms.push_str(&format!("SubClassOf(<http://www.w3.org/2002/07/owl#Thing> ObjectHasSelf({rendered}))\n"));
                }
                Some(axioms)
            };
            // The source axioms that the role checks read.
            fn role_relevant(node: &Node<'_>) -> bool {
                let Node::List(head, args) = node else { return false };
                matches!(*head, "SubObjectPropertyOf" | "EquivalentObjectProperties" | "InverseObjectProperties"
                    | "SymmetricObjectProperty" | "TransitiveObjectProperty" | "ObjectMinCardinality"
                    | "ObjectMaxCardinality" | "ObjectExactCardinality" | "ObjectHasSelf" | "FunctionalObjectProperty"
                    | "InverseFunctionalObjectProperty" | "IrreflexiveObjectProperty" | "AsymmetricObjectProperty"
                    | "DisjointObjectProperties")
                    || (!matches!(*head, "Annotation" | "AnnotationAssertion") && args.iter().any(role_relevant))
            }
            let mut context = String::new();
            let base = text.as_ptr() as usize;
            let mut toks = super::sexpr::tokens(text).peekable();
            while let Some(tok) = toks.next() {
                if tok == "Ontology" && toks.peek() == Some(&"(") {
                    let at = tok.as_ptr() as usize - base;
                    context.push_str(&text[..at]);
                    break;
                }
            }
            context.push_str("Ontology(\n");
            let _ = parse::for_each_ontology_child(text, |node| {
                if role_relevant(node) { context.push_str(&render(node)); context.push('\n'); }
                Ok(())
            });
            let prefixes = super::conformance::prefixes(text).unwrap_or_default();
            let regular = |context: &str| super::conformance::check_roles(&format!("{context})\n"), &prefixes).is_ok();
            if regular(&context) {
                let mut accepted: BTreeSet<usize> = BTreeSet::new();
                for (index, chain) in candidates {
                    let Some(axioms) = chain_text(&chain) else { continue };
                    let trial = format!("{context}{axioms}");
                    if regular(&trial) {
                        context = trial;
                        accepted.insert(index);
                        chain_rules.push(chain);
                    } else if std::env::var_os("KM_TIMING").is_some() {
                        eprintln!("KM_TIMING rule chain not admitted: {}: {}",
                            super::conformance::check_roles(&format!("{trial})\n"), &prefixes).err().unwrap_or_default(),
                            axioms.trim());
                    }
                }
                let mut index = 0;
                rules.retain(|_| { index += 1; !accepted.contains(&(index - 1)) });
            }
        }
    }
    let (paths, plan) = if let Some((bound_axioms, bound_instances)) = role_bound
        .as_ref()
        .and_then(|bound| bound.compile_rules(&rules, &alias_definitions, max_instances))
    {
        (
            super::rule_paths::PathPlan {
                rules: Vec::new(),
                axioms: bound_axioms,
                domain: None,
                instances: bound_instances,
            },
            ground_rules::GroundRulePlan {
                anchor: String::new(),
                cover: None,
                links: BTreeMap::new(),
                axioms: Vec::new(),
                instances: 0,
            },
        )
    } else {
        let paths = super::rule_paths::plan(&rules, &names, &occupied, max_instances)
            .map_err(str::to_owned)?;
        occupied.extend(paths.domain.iter().cloned());
        let plan = if paths.rules.is_empty() {
            ground_rules::GroundRulePlan {
                anchor: String::new(),
                cover: None,
                links: BTreeMap::new(),
                axioms: Vec::new(),
                instances: 0,
            }
        } else {
            ground_rules::plan(&paths.rules,&names,&occupied,max_instances - paths.instances)
                .map_err(str::to_owned)?
        };
        (paths, plan)
    };
    let mut generated: BTreeMap<_,_> = (!plan.anchor.is_empty()).then_some(&plan.anchor).into_iter().chain(plan.links.values())
        .chain(plan.cover.iter()).chain(paths.domain.iter()).chain(definitions.values())
        .map(|name|(name.clone(),format!("<urn:km:ground-rule#{name}>"))).collect();
    for name in chain_fresh.iter().chain(std::iter::once(&chain_guard)) {
        generated.insert(name.clone(), format!("<urn:km:ground-rule#{name}>"));
    }
    let name = |n: &str| -> Result<String,String> {
        if let Some(iri)=generated.get(n) {return Ok(iri.clone())}
        if !registry.is_named_iri(n) {return Err(format!("unmapped source symbol {n}"))}
        let iri=registry.full_iri(n);
        if iri.contains("://") || iri.starts_with("urn:") {Ok(format!("<{iri}>"))}
        else if iri.contains(':') {Ok(iri)}
        else {Err(format!("source symbol has no absolute or prefixed IRI: {iri}"))}
    };
    let mut parser=Parser::new(text);
    let mut prefixes=Vec::new();
    let mut retained=None;
    // Reuse the same exact definition in assertions and rule atoms. Besides
    // avoiding redundant axioms, this keeps one source symbol per expression.
    let mut assertion_definitions: BTreeMap<String,String> = definitions.iter()
        .map(|(c,n)|Ok((concept(c,&name)?,name(n)?)))
        .collect::<Result<_,String>>()?;
    // Occupied names only grow. Every skipped index stays occupied, so the
    // next free index is exactly the one a fresh search from zero would find.
    let mut next_assertion = 0usize;
    while parser.peek().is_some() {
        let node=parser.parse()?;
        match node {
            Node::List("Prefix",_)=>prefixes.push(render(&node)),
            Node::List("Ontology",children) if retained.is_none()=> {
                retained=Some(children.into_iter().filter(|node|node.head()!=Some("DLSafeRule"))
                    .map(|node|retained_axiom(&node,&mut assertion_definitions,&mut occupied,&mut next_assertion)).collect::<Result<Vec<_>,_>>()?);
            }
            _=>return Err("ground-rule source requires one ontology and prefix declarations".into()),
        }
    }
    let mut axioms=retained.ok_or("ground-rule source has no ontology")?;
    for (expression,alias) in &assertion_definitions {
        if generated.values().any(|existing|existing==alias) {continue}
        axioms.push(format!("Declaration(Class({alias}))"));
        axioms.push(format!("EquivalentClasses({alias} {expression})"));
    }
    if !plan.anchor.is_empty() {
        if let Some(iri) = generated.get(&plan.anchor) {
            axioms.push(format!("Declaration(NamedIndividual({iri}))"));
        }
    }
    for link in plan.links.values().chain(plan.cover.iter()) {axioms.push(format!("Declaration(ObjectProperty({}))",name(link)?));}
    for (expression,alias) in &definitions {
        axioms.push(format!("Declaration(Class({}))",name(alias)?));
        axioms.push(format!("EquivalentClasses({} {})",name(alias)?,concept(expression,&name)?));
    }
    for domain in &paths.domain { axioms.push(format!("Declaration(Class({}))", name(domain)?)); }
    for axiom in plan.axioms.iter().chain(&paths.axioms) {
        axioms.push(match axiom {
            Axiom::SubClassOf(a,b)=>format!("SubClassOf({} {})",concept(a,&name)?,concept(b,&name)?),
            Axiom::ConceptAssertion(c,a)=>format!("ClassAssertion({} {})",concept(c,&name)?,name(a)?),
            Axiom::RoleAssertion(r,a,b)=>format!("ObjectPropertyAssertion({} {} {})",name(r)?,name(a)?,name(b)?),
            _=>return Err("unexpected ground-rule axiom".into()),
        });
    }
    // With no named individual no rule has a binding, and the chains are omitted.
    if !chain_rules.is_empty() && !names.is_empty() {
        let guard = name(&chain_guard)?;
        axioms.push(format!("Declaration(Class({guard}))"));
        axioms.push(format!("EquivalentClasses({guard} ObjectOneOf({}))",
            names.iter().map(|n| name(n)).collect::<Result<Vec<_>,_>>()?.join(" ")));
        let mut declared: BTreeSet<&str> = BTreeSet::new();
        for chain in &chain_rules {
            for (fresh, class) in &chain.loops {
                if declared.insert(fresh) {
                    axioms.push(format!("Declaration(ObjectProperty({}))", name(fresh)?));
                    axioms.push(format!("SubClassOf({} ObjectHasSelf({}))", concept(class,&name)?, name(fresh)?));
                }
            }
            let steps = chain.chain.iter().map(|r| Ok(match r {
                Role::Name(n) => name(n)?,
                Role::Inverse(n) => format!("ObjectInverseOf({})", name(n)?),
                Role::Universal => return Err("universal property in a rule chain".to_string()),
            })).collect::<Result<Vec<_>,String>>()?;
            axioms.push(format!("SubObjectPropertyOf(ObjectPropertyChain({}) {})", steps.join(" "), name(&chain.head)?));
        }
    }
    let chain_private = (!chain_rules.is_empty() && !names.is_empty())
        .then(|| generated[&chain_guard].trim_matches(['<','>']).to_owned());
    let compiled = format!("{}\nOntology(\n{}\n)\n",prefixes.join("\n"),axioms.join("\n"));
    // The numeric normalization writes every IRI in full and drops the prefix
    // declarations, so the classifier, and every row it publishes, spelled the
    // source's prefixed names as full IRIs. Spell them back as the source does.
    let compiled = if normalized.is_some() { respell_as_source(&compiled, original) } else { compiled };
    if let Some(path) = std::env::var_os("KM_GROUND_DUMP") { let _ = std::fs::write(path, &compiled); }
    let mut private_individuals: BTreeSet<String> = BTreeSet::new();
    if !plan.anchor.is_empty() {
        if let Some(iri) = generated.get(&plan.anchor) {
            private_individuals.insert(iri.trim_matches(['<', '>']).to_owned());
        }
    }
    let mut private_roles: BTreeSet<String> = plan
        .links
        .values()
        .chain(plan.cover.iter())
        .filter_map(|n| generated.get(n).map(|iri| iri.trim_matches(['<', '>']).to_owned()))
        .collect();
    if !chain_rules.is_empty() && !names.is_empty() {
        for chain in &chain_rules {
            for (fresh, _) in &chain.loops {
                if let Some(iri) = generated.get(fresh) {
                    private_roles.insert(iri.trim_matches(['<', '>']).to_owned());
                }
            }
        }
    }
    Ok(GroundedRuleSource{text:compiled,
        source_rules:source.rule_axioms,instances:plan.instances + paths.instances,
        private_classes:definitions.values().chain(paths.domain.iter()).map(|n|generated[n].trim_matches(['<','>']).to_owned())
            .chain(assertion_definitions.values().map(|n|n.trim_matches(['<','>']).to_owned()))
            .chain(chain_private).collect(),
        private_individuals,
        private_roles})
}
fn concept(c:&Concept,name:&impl Fn(&str)->Result<String,String>)->Result<String,String> {
    let role=|r:&Role| match r {
        Role::Name(n)=>name(n), Role::Inverse(n)=>Ok(format!("ObjectInverseOf({})",name(n)?)),
        Role::Universal=>Ok("<http://www.w3.org/2002/07/owl#topObjectProperty>".into()),
    };
    Ok(match c {
        Concept::Top=>"<http://www.w3.org/2002/07/owl#Thing>".into(), Concept::Bottom=>"<http://www.w3.org/2002/07/owl#Nothing>".into(),
        Concept::Name(n)=>name(n)?, Concept::Nominal(n)=>format!("ObjectOneOf({})",name(n)?),
        Concept::Not(c)=>format!("ObjectComplementOf({})",concept(c,name)?),
        Concept::And(cs) => match cs.len() {
            0 => "<http://www.w3.org/2002/07/owl#Thing>".into(),
            1 => concept(cs.iter().next().unwrap(), name)?,
            _ => format!(
                "ObjectIntersectionOf({})",
                cs.iter().map(|c| concept(c, name)).collect::<Result<Vec<_>, _>>()?.join(" ")
            ),
        },
        Concept::Or(cs) => match cs.len() {
            0 => "<http://www.w3.org/2002/07/owl#Nothing>".into(),
            1 => concept(cs.iter().next().unwrap(), name)?,
            _ => format!(
                "ObjectUnionOf({})",
                cs.iter().map(|c| concept(c, name)).collect::<Result<Vec<_>, _>>()?.join(" ")
            ),
        },
        Concept::Exists(Role::Name(r),f) if matches!(f.as_ref(),Concept::Name(n) if n.starts_with("__dt__val__"))=> {
            let Concept::Name(n)=f.as_ref() else {unreachable!()};
            let literal=n.strip_prefix("__dt__val__").unwrap();
            if !data_rules::exact_rule_literal(literal) {return Err("ground-rule literal has no exact value".into())}
            format!("DataHasValue({} {literal})",name(r)?)
        }
        Concept::Exists(r,c)=>format!("ObjectSomeValuesFrom({} {})",role(r)?,concept(c,name)?),
        Concept::Forall(r,c)=>format!("ObjectAllValuesFrom({} {})",role(r)?,concept(c,name)?),
        Concept::AtLeast(n,r,c)=>format!("ObjectMinCardinality({n} {} {})",role(r)?,concept(c,name)?),
        Concept::AtMost(n,r,c)=>format!("ObjectMaxCardinality({n} {} {})",role(r)?,concept(c,name)?),
        Concept::HasSelf(r)=>format!("ObjectHasSelf({})",role(r)?),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const SOURCE: &str = r#"Ontology(
      Declaration(Class(<http://km.test/C>)) Declaration(Class(<http://km.test/Bad>))
      SubClassOf(<http://km.test/C> ObjectOneOf(<http://km.test/b>))
      ObjectPropertyAssertion(<http://km.test/r> <http://km.test/a> <http://km.test/b>)
      DataPropertyAssertion(<http://km.test/p> <http://km.test/a> "NULL"^^xsd:string)
      DLSafeRule(Body(ClassAtom(<http://km.test/C> Variable(<http://km.test/y>))
        ObjectPropertyAtom(<http://km.test/r> Variable(<http://km.test/x>) Variable(<http://km.test/y>))
        DataPropertyAtom(<http://km.test/p> Variable(<http://km.test/x>) "NULL"^^xsd:string))
        Head(ClassAtom(<http://km.test/Bad> Variable(<http://km.test/y>)))))"#;
    #[test]
    fn a_rule_written_twice_is_one_covered_rule() {
        let rule = "DLSafeRule(Body(ObjectPropertyAtom(<http://km.test/r> Variable(<http://km.test/x>) \
            Variable(<http://km.test/y>))) Head(ClassAtom(<http://km.test/C> Variable(<http://km.test/y>))))";
        let source = format!("Ontology(Declaration(Class(<http://km.test/C>)) \
            ObjectPropertyAssertion(<http://km.test/r> <http://km.test/a> <http://km.test/b>) {rule} {rule})");
        let compiled = compile(&source, 1000).expect("the duplicate does not count as unsupported");
        assert_eq!(compiled.source_rules, 2);
    }

    #[test]
    fn source_translation_retains_non_rule_axioms_and_concrete_values() {
        let _test_env = crate::test_env::read();
        let compiled=compile(SOURCE,4).unwrap();
        assert_eq!(compiled.source_rules,1); assert_eq!(compiled.instances,2);
        assert!(!compiled.text.contains("DLSafeRule("));
        assert!(compiled.text.contains("DataHasValue(<http://km.test/p> \"NULL\"^^xsd:string)"));
        parse::for_each_ontology_child(SOURCE,|node| {
            if !matches!(node.head(),Some("DLSafeRule"|"DataPropertyAssertion")) {
                assert!(compiled.text.contains(&render(node)));
            }
            Ok(())
        }).unwrap();
        let mut registry=IriRegistry::new();
        let parsed=parse::parse_axioms(&mut registry,&compiled.text).unwrap();
        assert_eq!(parsed.rules().count(),0);
        assert_eq!(parsed.datatype_rules().count(),0);
    }
    #[test]
    fn source_translation_rejects_missing_coverage_and_nonexact_literals() {
        let _test_env = crate::test_env::read();
        assert!(compile(SOURCE,1).is_err());
        assert!(compile(&SOURCE.replace("^^xsd:string","^^rdfs:Literal"),4).is_err());
        assert!(compile(&SOURCE.replace("ObjectPropertyAtom(","UnknownAtom("),4).is_err());
        assert!(compile(&SOURCE.replace("Ontology(","Ontology(Import(<http://km.test/import>)"),4).is_err());
    }
    #[test]
    fn fresh_anchor_does_not_capture_source_names() {
        let _test_env = crate::test_env::read();
        let source=SOURCE.replace("Ontology(","Ontology(Declaration(NamedIndividual(<urn:km:ground-rule#__ground_rule_0>))");
        let compiled=compile(&source,9).unwrap();
        assert_eq!(compiled.instances,3);
        assert!(compiled.text.contains("Declaration(NamedIndividual(<urn:km:ground-rule#__ground_rule_1>))"));
    }
    #[test]
    fn negative_data_assertion_keeps_polarity_and_annotation() {
        let _test_env = crate::test_env::read();
        let text=r#"NegativeDataPropertyAssertion(Annotation(<http://km.test/note> "retained") <http://km.test/p> <http://km.test/a> "NULL"^^xsd:string)"#;
        let node=Parser::new(text).parse().unwrap();
        let mut definitions=BTreeMap::new(); let mut occupied=BTreeSet::new();
        let mut next = 0;
        let transformed=retained_axiom(&node,&mut definitions,&mut occupied,&mut next).unwrap();
        assert_eq!(transformed,r#"ClassAssertion(Annotation(<http://km.test/note> "retained") ObjectComplementOf(<urn:km:ground-rule#__ground_assertion_0>) <http://km.test/a>)"#);
        assert_eq!(definitions.keys().next().unwrap(),r#"DataHasValue(<http://km.test/p> "NULL"^^xsd:string)"#);
        assert!(retained_axiom(&Parser::new(&text.replace("xsd:string","rdfs:Literal")).parse().unwrap(),&mut definitions,&mut occupied,&mut next).is_err());
    }

    #[test]
    fn assertion_aliases_keep_lowest_free_names_and_reuse_duplicates() {
        let _test_env = crate::test_env::read();
        let mut definitions = BTreeMap::new();
        let mut occupied = [0, 2, 5].into_iter()
            .map(|i| format!("__ground_assertion_{i}")).collect();
        let mut next = 0;
        for (value, expected) in [("red",1),("blue",3),("red",1),("green",4),("yellow",6)] {
            let text = format!("DataPropertyAssertion(<urn:p> <urn:a> \"{value}\"^^xsd:string)");
            let node = Parser::new(&text).parse().unwrap();
            let actual = retained_axiom(&node, &mut definitions, &mut occupied, &mut next).unwrap();
            assert_eq!(actual, format!("ClassAssertion( <urn:km:ground-rule#__ground_assertion_{expected}> <urn:a>)"));
        }
        assert_eq!(definitions.len(), 4);
        assert_eq!(next, 7);
    }

    #[test]
    fn single_individual_rule_compiles_without_unary_object_union() {
        let _test_env = crate::test_env::read();
        let source = r#"Prefix(:=<http://ex.org/t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/t>
Declaration(Class(:Bad))
Declaration(ObjectProperty(:rf))
Declaration(NamedIndividual(:a))
ReflexiveObjectProperty(:rf)
SubClassOf(:Bad owl:Nothing)
DLSafeRule(Body(ObjectPropertyAtom(:rf Variable(:x) Variable(:y))) Head(ClassAtom(:Bad Variable(:x))))
)"#;
        let compiled = compile(source, 16).expect("single-individual rule compiles");
        assert!(!compiled.text.contains("DLSafeRule("));
        let mut reg = IriRegistry::new();
        let parsed = parse::parse_axioms(&mut reg, &compiled.text)
            .expect("compiled source must parse as valid OWL 2");
        assert_eq!(parsed.rules().count(), 0);
    }

    #[test]
    fn rule_chain_includes_rule_only_constant_in_domain_guard() {
        let _test_env = crate::test_env::read();
        let source = r#"Prefix(:=<http://ex.org/t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/t>
Declaration(Class(:Bad))
Declaration(ObjectProperty(:p))
Declaration(ObjectProperty(:q))
ReflexiveObjectProperty(:p)
SubClassOf(:Bad owl:Nothing)
SubClassOf(owl:Thing ObjectAllValuesFrom(:q :Bad))
DLSafeRule(Body(ObjectPropertyAtom(:p Variable(:x) Variable(:y)) ObjectPropertyAtom(:p Variable(:x) :c)) Head(ObjectPropertyAtom(:q Variable(:x) Variable(:y))))
)"#;
        let compiled = compile(source, 16).expect("rule-only constant chain rule compiles");
        assert!(!compiled.text.contains("DLSafeRule("));
        assert!(
            compiled.text.contains("ObjectOneOf(<http://ex.org/t#c>)"),
            "{}",
            compiled.text
        );
        assert!(compiled.text.contains("ObjectPropertyChain("), "{}", compiled.text);
        super::super::conformance::check_source(&compiled.text)
            .expect("compiled source must satisfy OWL 2 DL conformance");
    }

    #[test]
    fn rule_chain_rejects_has_self_on_non_simple_role_and_falls_back_to_grounding() {
        let _test_env = crate::test_env::read();
        let source = r#"Prefix(:=<http://ex.org/t#>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Ontology(<http://ex.org/t>
Declaration(ObjectProperty(:r))
Declaration(ObjectProperty(:p))
Declaration(ObjectProperty(:q))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
TransitiveObjectProperty(:r)
ObjectPropertyAssertion(:r :a :b)
ObjectPropertyAssertion(:r :b :a)
ObjectPropertyAssertion(:p :a :b)
NegativeObjectPropertyAssertion(:q :a :b)
DLSafeRule(Body(ObjectPropertyAtom(:r Variable(:x) Variable(:x)) ObjectPropertyAtom(:p Variable(:x) Variable(:y))) Head(ObjectPropertyAtom(:q Variable(:x) Variable(:y))))
)"#;
        let compiled = compile(source, 100).expect("non-simple self atom falls back to ground_rules");
        assert!(!compiled.text.contains("DLSafeRule("));
        assert!(!compiled.text.contains("ObjectHasSelf(:r)"), "{}", compiled.text);
        super::super::conformance::check_source(&compiled.text)
            .expect("compiled source must satisfy OWL 2 DL conformance");
    }
}
