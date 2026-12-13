//! Exact source rewrite of universal-role restrictions.
//!
//! `owl:topObjectProperty` (written `U` below) is interpreted as `ΔI × ΔI` in
//! every OWL 2 interpretation. KM has no universal-role object: the parser
//! maps the builtin to an ordinary named role, so `∃U.C` was clausified as an
//! ordinary existential and `∀U.C` as an ordinary universal. That is
//! incomplete (nothing makes every element a `U`-neighbour of every other,
//! so `A ⊑ F`, `F ⊑ ∀U.B` did not give `A ⊑ B`), and the ordinary
//! existential spawned role edges and successor contexts that made several
//! small inputs run for minutes.
//!
//! This pass rewrites every logical occurrence of `U` (or `U⁻ = U`) in the
//! source, before profiling and routing. A source whose only occurrences are
//! super-roles of `SubObjectPropertyOf(R U)` stays byte-identical (those
//! tautologies are removed later by `top_role`). Keys arrive here already
//! rewritten to DL-safe rules (`has_key` runs first). An occurrence this pass
//! cannot rewrite exactly rejects the input with an error; it is never read
//! as an ordinary role, which used to lose consequences silently.
//! Cardinalities, self restrictions, functionality, inverse functionality,
//! irreflexivity, asymmetry and disjointness on `U` or on a superproperty of
//! `U` are not OWL 2 DL (`U` is not simple) and the conformance check rejects
//! them before this pass.
//!
//! ## Rewrites
//!
//! Constant cases, exact in every interpretation because `ΔI` is non-empty:
//!
//! * `∃U.⊤ ≡ ⊤`, `∀U.⊤ ≡ ⊤`, `∃U.{a…} ≡ ⊤`, `U hasValue a ≡ ⊤`;
//! * `∃U.⊥ ≡ ⊥`, `∀U.⊥ ≡ ⊥`;
//! * `ObjectPropertyDomain(U C)` and `ObjectPropertyRange(U C)` are both
//!   `⊤ ⊑ C` (every element is its own U-successor and U-predecessor);
//! * tautologies are removed: `SubObjectPropertyOf(X U)` when `X` mentions
//!   `U`, `SubObjectPropertyOf(X ObjectInverseOf(U))`, transitivity, symmetry
//!   and reflexivity of `U`, and an `EquivalentObjectProperties` or
//!   `InverseObjectProperties` axiom whose members are all `U`;
//! * `ObjectPropertyAssertion(U a b)` holds in every interpretation and
//!   becomes `ClassAssertion(⊤ a) ClassAssertion(⊤ b)`, which keeps `a` and
//!   `b` in the signature; `NegativeObjectPropertyAssertion(U a b)` is false
//!   in every interpretation and becomes `ClassAssertion(⊥ a)`;
//! * in a DL-safe rule, whose variables range over named individuals,
//!   `ObjectPropertyAtom(U t1 t2)` holds exactly when both terms are named
//!   individuals and becomes `ClassAtom(⊤ t1) ClassAtom(⊤ t2)`.
//!
//! General case, through a fresh hub individual `g` and a fresh role `S`
//! with the added axiom `⊤ ⊑ ∃S.{g}`:
//!
//! * `∃U.C  ↦  ∃S.({g} ⊓ ∃S⁻.C)`
//! * `∀U.C  ↦  ∀S.∀S⁻.C`
//! * `U` as a sub-role, `SubObjectPropertyOf(U R)`, becomes the chain
//!   `S ∘ S⁻`. Inside a chain `ObjectPropertyChain(… U …)`, `U` becomes a
//!   fresh role `V` with the added axiom `S ∘ S⁻ ⊑ V` (so `V` is universal
//!   too), which keeps every chain binary where the source chain is. An
//!   `EquivalentObjectProperties` or `InverseObjectProperties` axiom with a
//!   `U` member says that every other member `R` is universal and becomes
//!   `SubObjectPropertyOf(ObjectPropertyChain(S S⁻) R)` per member.
//!
//! Soundness and completeness: let `O'` be the rewritten ontology.
//!
//! 1. In every model `J` of `O'`, every element has an `S`-edge to `g`, so
//!    `(∃S.({g} ⊓ ∃S⁻.C))^J = ΔJ` iff some element is in `C^J`, and `∅`
//!    otherwise; that is exactly `(∃U.C)^J`. Likewise `(∀S.∀S⁻.C)^J` is `ΔJ`
//!    iff every element is in `C^J` (each one is an `S⁻`-successor of the
//!    `S`-successor `g`) and `∅` otherwise, i.e. `(∀U.C)^J`. The role
//!    `(S ∘ S⁻)^J` relates every `x` to every `y` through `g`, so it is
//!    `ΔJ × ΔJ = U^J`, and so is `V^J ⊇ (S ∘ S⁻)^J`; a chain or inclusion
//!    with `S S⁻` or `V` in place of `U` holds in `J` exactly when the
//!    original does. By induction over the
//!    expression, every rewritten class expression has the same extension as
//!    its original, so `J` is a model of `O`.
//! 2. Every model `I` of `O` extends to a model of `O'` by choosing any
//!    `g^I ∈ ΔI`, `S^I = ΔI × {g^I}` and `V^I = ΔI × ΔI`: the hub axioms hold
//!    and, by 1, every rewritten expression keeps its extension.
//!
//! `S` and `g` are fresh, so `O'` is a conservative extension of `O`: the
//! two have the same consistency, the same entailed subsumptions and the
//! same unsatisfiable classes over the original signature. The rewrite is
//! polarity-independent, so it also holds inside equivalences, negations and
//! rule class atoms. No calculus changes: the rewritten source uses only a
//! nominal and an inverse role, which the routes for nominal ontologies
//! already handle, and the router sees them through the ordinary source
//! profile.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use super::iri::{OWL_BOTTOM_OBJECT_PROPERTY_IRI, OWL_TOP_OBJECT_PROPERTY_IRI};
use super::sexpr::{tokens, Node, Parser};

/// Base stem of the generated hub symbols. When a source already uses this
/// stem (in any spelling or prefix expansion), `fresh_iri::fresh_namespace`
/// allocates a non-colliding sibling namespace `urn:km:internal:universal-role-N#`.
const HUB_NAMESPACE_STEM: &str = "urn:km:internal:universal-role";
const THING: &str = "<http://www.w3.org/2002/07/owl#Thing>";
const NOTHING: &str = "<http://www.w3.org/2002/07/owl#Nothing>";

/// Result of [`encode_tracked`], carrying the exact synthetic entities
/// introduced in this run (none when no hub was synthesized).
pub struct EncodedUniversalRole<'a> {
    pub text: Cow<'a, str>,
    /// Full IRI (without `<...>`) of the synthetic hub individual if and only
    /// if this run synthesized one.
    pub hub_individual: Option<String>,
    /// Full IRIs (without `<...>`) of the synthetic hub roles (`link`, and
    /// `all` when used in chains) synthesized in this run.
    pub hub_roles: Vec<String>,
}

/// Extract the named object property token from a simple property expression
/// (`r` or `ObjectInverseOf(r)`).
fn obj_role_atom<'a>(node: &Node<'a>) -> Option<&'a str> {
    match node {
        Node::Atom(token) => Some(*token),
        Node::List("ObjectInverseOf", args) => match args.as_slice() {
            [Node::Atom(token)] => Some(*token),
            _ => None,
        },
        Node::List(_, _) => None,
    }
}

/// Compute the exact syntactic closure of `owl:topObjectProperty`: every object
/// property IRI entailed universal (`U ⊑* r`, so `r^I = (r⁻)^I = Δ^I × Δ^I`)
/// through `SubObjectPropertyOf`, `EquivalentObjectProperties`,
/// `InverseObjectProperties`, and all-universal `ObjectPropertyChain`s.
pub(crate) fn syntactic_universal_object_properties(
    nodes: &[Node<'_>],
    prefixes: &[(String, String)],
) -> BTreeSet<String> {
    let resolve = |tok: &str| super::fresh_iri::expand_token(tok, prefixes);
    let role_iri = |node: &Node<'_>| obj_role_atom(node).and_then(&resolve);

    let mut fwd: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut chains: Vec<(Vec<String>, String)> = Vec::new();
    for node in nodes {
        let Node::List(head, args) = node else {
            continue;
        };
        if *head == "Declaration" || is_annotation_node(head) {
            continue;
        }
        let logical = logical_args(args);
        match *head {
            "SubObjectPropertyOf" => {
                if let [sub, sup] = logical.as_slice() {
                    if let Some(sup_iri) = role_iri(sup) {
                        if let Node::List("ObjectPropertyChain", ops) = sub {
                            let op_iris: Option<Vec<String>> =
                                ops.iter().map(&role_iri).collect();
                            if let Some(op_iris) = op_iris {
                                if !op_iris.is_empty() {
                                    chains.push((op_iris, sup_iri));
                                }
                            }
                        } else if let Some(sub_iri) = role_iri(sub) {
                            fwd.entry(sub_iri).or_default().push(sup_iri);
                        }
                    }
                }
            }
            "EquivalentObjectProperties" => {
                let iris: Vec<String> = logical.iter().filter_map(|n| role_iri(n)).collect();
                for i in 0..iris.len() {
                    for j in (i + 1)..iris.len() {
                        fwd.entry(iris[i].clone()).or_default().push(iris[j].clone());
                        fwd.entry(iris[j].clone()).or_default().push(iris[i].clone());
                    }
                }
            }
            "InverseObjectProperties" => {
                if let [l, r] = logical.as_slice() {
                    if let (Some(li), Some(ri)) = (role_iri(l), role_iri(r)) {
                        fwd.entry(li.clone()).or_default().push(ri.clone());
                        fwd.entry(ri).or_default().push(li);
                    }
                }
            }
            _ => {}
        }
    }

    let mut univ = BTreeSet::new();
    univ.insert(OWL_TOP_OBJECT_PROPERTY_IRI.to_string());
    loop {
        let before = univ.len();
        let current: Vec<String> = univ.iter().cloned().collect();
        for cur in current {
            if let Some(sups) = fwd.get(&cur) {
                for sup in sups {
                    univ.insert(sup.clone());
                }
            }
        }
        for (ops, sup) in &chains {
            if ops.iter().all(|op| univ.contains(op)) {
                univ.insert(sup.clone());
            }
        }
        if univ.len() == before {
            break;
        }
    }
    univ
}

/// `U = S ∘ S⁻` under the hub axiom: the chain operands that replace `U`.
fn hub_chain_operands(hub_role: &str) -> String {
    format!("{hub_role} ObjectInverseOf({hub_role})")
}

fn is_thing(token: &str) -> bool {
    matches!(token, "owl:Thing" | "<http://www.w3.org/2002/07/owl#Thing>")
}

fn is_nothing(token: &str) -> bool {
    matches!(token, "owl:Nothing" | "<http://www.w3.org/2002/07/owl#Nothing>")
}

fn is_annotation_node(head: &str) -> bool {
    matches!(
        head,
        "Annotation"
            | "AnnotationAssertion"
            | "SubAnnotationPropertyOf"
            | "AnnotationPropertyDomain"
            | "AnnotationPropertyRange"
    )
}

fn logical_args<'n, 'a>(args: &'n [Node<'a>]) -> Vec<&'n Node<'a>> {
    args.iter().filter(|arg| arg.head() != Some("Annotation")).collect()
}

struct Rewriter<'a> {
    text: &'a str,
    prefixes: Vec<(String, String)>,
    universal_roles: BTreeSet<String>,
    hub_role: String,
    hub_individual: String,
    hub_universal: String,
    edits: Vec<(usize, usize, Cow<'static, str>)>,
    needs_hub: bool,
    needs_universal: bool,
    declared_individuals: std::collections::BTreeSet<&'a str>,
    dropped_individuals: std::collections::BTreeSet<&'a str>,
}

impl<'a> Rewriter<'a> {
    fn is_builtin_top_token(&self, token: &str) -> bool {
        super::fresh_iri::expand_token(token, &self.prefixes).as_deref()
            == Some(OWL_TOP_OBJECT_PROPERTY_IRI)
    }

    fn is_universal_token(&self, token: &str) -> bool {
        super::fresh_iri::expand_token(token, &self.prefixes)
            .is_some_and(|iri| self.universal_roles.contains(&iri))
    }

    fn is_universal_expr(&self, node: &Node<'_>) -> bool {
        obj_role_atom(node).is_some_and(|tok| self.is_universal_token(tok))
    }

    fn mentions_universal(&self, node: &Node<'_>) -> bool {
        match node {
            Node::Atom(token) => self.is_universal_token(token),
            Node::List(_, args) => args.iter().any(|a| self.mentions_universal(a)),
        }
    }
    fn offset(&self, token: &str) -> Result<usize, String> {
        let start = (token.as_ptr() as usize)
            .checked_sub(self.text.as_ptr() as usize)
            .ok_or("universal-role rewrite: foreign token")?;
        if self.text.get(start..start + token.len()) != Some(token) {
            return Err("universal-role rewrite: invalid token range".into());
        }
        Ok(start)
    }

    /// Byte offset of the first byte of `node`.
    fn start(&self, node: &Node<'a>) -> Result<usize, String> {
        match node {
            Node::Atom(token) | Node::List(token, _) if !token.is_empty() => self.offset(token),
            _ => Err("universal-role rewrite: anonymous list".into()),
        }
    }

    /// Byte offset just past `node`.
    fn end(&self, node: &Node<'a>) -> Result<usize, String> {
        match node {
            Node::Atom(token) => Ok(self.offset(token)? + token.len()),
            Node::List(_, _) => Ok(self.close(node)? + 1),
        }
    }

    /// Byte offset of the `)` closing a list node with at least one child.
    fn close(&self, node: &Node<'a>) -> Result<usize, String> {
        let Node::List(_, args) = node else {
            return Err("universal-role rewrite: atom has no closing parenthesis".into());
        };
        let last = args.last().ok_or("universal-role rewrite: empty list")?;
        let after = self.end(last)?;
        match tokens(&self.text[after..]).next() {
            // The token borrows from `text`, so its offset is exact.
            Some(token) if token == ")" => self.offset(token),
            _ => Err("universal-role rewrite: unbalanced list".into()),
        }
    }

    fn visit(&mut self, node: &Node<'a>) -> Result<(), String> {
        match node {
            Node::Atom(token) => {
                // Only `owl:topObjectProperty` itself is reserved and cannot be
                // punned; user IRIs in `universal_roles` are valid in Class,
                // Individual, DataProperty, Datatype, or Variable positions and
                // are checked strictly in ObjectProperty positions below.
                if self.is_builtin_top_token(token) {
                    return Err(format!(
                        "unsupported: owl:topObjectProperty in a position km cannot encode exactly ({})",
                        self.context(token)
                    ));
                }
            }
            Node::List("Declaration", args) => {
                if let [Node::List("NamedIndividual", inner)] = logical_args(args).as_slice() {
                    if let [Node::Atom(tok)] = inner.as_slice() {
                        self.declared_individuals.insert(tok);
                    }
                }
            }
            Node::List(head, _) if is_annotation_node(head) => {}
            Node::List(
                head @ ("DisjointObjectProperties"
                | "AsymmetricObjectProperty"
                | "IrreflexiveObjectProperty"
                | "FunctionalObjectProperty"
                | "InverseFunctionalObjectProperty"
                | "ObjectHasSelf"
                | "ObjectPropertyChain"),
                args,
            ) => {
                let logical = logical_args(args);
                for arg in &logical {
                    if self.is_universal_expr(arg) || self.mentions_universal(arg) {
                        return Err(format!(
                            "unsupported: owl:topObjectProperty in a position km cannot encode exactly ({})",
                            self.context(head)
                        ));
                    }
                }
            }
            Node::List(head @ "ObjectInverseOf", args) => {
                if self.is_universal_expr(node)
                    || args.iter().any(|arg| self.is_universal_expr(arg))
                {
                    return Err(format!(
                        "unsupported: owl:topObjectProperty in a position km cannot encode exactly ({})",
                        self.context(head)
                    ));
                }
                for arg in args {
                    self.visit(arg)?;
                }
            }
            Node::List(
                head @ ("ObjectMinCardinality"
                | "ObjectMaxCardinality"
                | "ObjectExactCardinality"),
                args,
            ) => {
                let logical = logical_args(args);
                if logical
                    .get(1)
                    .is_some_and(|role| self.is_universal_expr(role))
                {
                    return Err(format!(
                        "unsupported: owl:topObjectProperty in a position km cannot encode exactly ({})",
                        self.context(head)
                    ));
                }
                if let Some(filler) = logical.get(2) {
                    self.visit(filler)?;
                }
            }
            Node::List(head @ "HasKey", args) => {
                let logical = logical_args(args);
                if let Some(cls) = logical.first() {
                    self.visit(cls)?;
                }
                if let Some(Node::List(_, ops)) = logical.get(1) {
                    if ops.iter().any(|op| self.is_universal_expr(op)) {
                        return Err(format!(
                            "unsupported: owl:topObjectProperty in a position km cannot encode exactly ({})",
                            self.context(head)
                        ));
                    }
                }
                if let Some(dps) = logical.get(2) {
                    self.visit(dps)?;
                }
            }
            Node::List("SubObjectPropertyOf", args) => {
                let logical = logical_args(args);
                match logical.as_slice() {
                    // `R ⊑ U` (for any `U ∈ universal_roles`) is a tautology.
                    // Since `universal_roles` is closed forward under RBox
                    // inclusions, `U ⊑ r` also implies `r ∈ universal_roles`, so
                    // `U ⊑ r` and `r1 ⊑ r2` (with `r1 ∈ universal_roles`) are
                    // tautologies too once all occurrences of `r1`/`r2` are
                    // rewritten as universal — avoiding `S ∘ S⁻ ⊑ r1 ⊑ r2` RIA
                    // chain automata over the nominal hub.
                    [_, sup] if self.is_universal_expr(sup) => self.delete(node)?,
                    [sub, sup] if self.is_universal_expr(sub) => {
                        let start = self.start(sub)?;
                        let end = self.end(sub)?;
                        self.edits.push((
                            start,
                            end,
                            Cow::Owned(format!("ObjectPropertyChain({})", hub_chain_operands(&self.hub_role))),
                        ));
                        self.needs_hub = true;
                        self.visit(sup)?;
                    }
                    [Node::List("ObjectPropertyChain", chain), sup] => {
                        for operand in chain {
                            if self.is_universal_expr(operand) {
                                let start = self.start(operand)?;
                                let end = self.end(operand)?;
                                self.edits.push((start, end, Cow::Owned(self.hub_universal.clone())));
                                self.needs_hub = true;
                                self.needs_universal = true;
                            } else {
                                self.visit(operand)?;
                            }
                        }
                        self.visit(sup)?;
                    }
                    _ => {
                        for arg in logical {
                            self.visit(arg)?;
                        }
                    }
                }
            }
            Node::List(head @ ("EquivalentObjectProperties" | "InverseObjectProperties"), args)
                if logical_args(args).iter().any(|arg| self.is_universal_expr(arg)) =>
            {
                // Every member is in `universal_roles` (`U ≡ U`), so this
                // equivalence/inverse axiom is a tautology once every member's
                // occurrences are rewritten as universal.
                for other in logical_args(args) {
                    if !self.is_universal_expr(other) && self.mentions_universal(other) {
                        return Err(format!("unsupported: malformed {head} with owl:topObjectProperty"));
                    }
                }
                self.delete(node)?;
            }
            Node::List("TransitiveObjectProperty" | "SymmetricObjectProperty" | "ReflexiveObjectProperty", args)
                if matches!(logical_args(args).as_slice(), [role] if self.is_universal_expr(role)) =>
            {
                self.delete(node)?;
            }
            Node::List(head @ ("ObjectPropertyAssertion" | "NegativeObjectPropertyAssertion"), args)
                if matches!(logical_args(args).as_slice(), [role, _, _] if self.is_universal_expr(role)) =>
            {
                let logical = logical_args(args);
                let (Node::Atom(a), Node::Atom(b)) = (logical[1], logical[2]) else {
                    return Err(format!("unsupported: {head} on owl:topObjectProperty needs named individuals"));
                };
                let replacement = if *head == "ObjectPropertyAssertion" {
                    format!("ClassAssertion({THING} {a}) ClassAssertion({THING} {b})")
                } else {
                    format!("ClassAssertion({NOTHING} {a}) ClassAssertion({THING} {b})")
                };
                self.replace_owned(node, replacement)?;
            }
            Node::List("ObjectPropertyAtom", args)
                if matches!(args.as_slice(), [role, _, _] if self.is_universal_expr(role)) =>
            {
                let t1 = &self.text[self.start(&args[1])?..self.end(&args[1])?];
                let t2 = &self.text[self.start(&args[2])?..self.end(&args[2])?];
                let replacement = format!("ClassAtom({THING} {t1}) ClassAtom({THING} {t2})");
                self.replace_owned(node, replacement)?;
            }
            Node::List(head @ ("ObjectSomeValuesFrom" | "ObjectAllValuesFrom"), args)
                if matches!(args.as_slice(), [role, _] if self.is_universal_expr(role)) =>
            {
                self.restriction(node, head == &"ObjectSomeValuesFrom", &args[0], &args[1])?;
            }
            Node::List("ObjectHasValue", args)
                if matches!(args.as_slice(), [role, _] if self.is_universal_expr(role)) =>
            {
                // `U hasValue a ≡ ⊤`: every element is U-related to `a`.
                // Preserve `a` in `N_I(O)` when `ObjectHasValue` is folded away.
                if let Some(Node::Atom(ind)) = args.get(1) {
                    if !ind.starts_with('"')
                        && !ind.starts_with("_:")
                        && !super::fresh_iri::expand_token(ind, &self.prefixes)
                            .is_some_and(|iri| super::lenient::is_tracked_skolem_anon_iri(&iri))
                    {
                        self.dropped_individuals.insert(ind);
                    }
                }
                self.replace(node, THING)?;
            }
            Node::List(head @ ("ObjectPropertyDomain" | "ObjectPropertyRange"), args) => {
                let logical: Vec<&Node<'a>> = args
                    .iter()
                    .filter(|arg| arg.head() != Some("Annotation"))
                    .collect();
                match logical.as_slice() {
                    // Every element has a U-successor and a U-predecessor
                    // (itself), so both axioms say `⊤ ⊑ C`.
                    [role, class] if self.is_universal_expr(role) => {
                        let head_start = self.offset(head)?;
                        self.edits.push((head_start, head_start + head.len(), Cow::Borrowed("SubClassOf")));
                        let role_start = self.start(role)?;
                        let role_end = self.end(role)?;
                        self.edits.push((role_start, role_end, Cow::Borrowed(THING)));
                        self.visit(class)?;
                    }
                    _ => {
                        for arg in logical {
                            self.visit(arg)?;
                        }
                    }
                }
            }
            Node::List(_, args) => {
                for arg in args {
                    self.visit(arg)?;
                }
            }
        }
        Ok(())
    }

    /// Remove a whole axiom (a tautology).
    fn delete(&mut self, node: &Node<'a>) -> Result<(), String> {
        self.replace_owned(node, String::new())
    }

    fn replace_owned(&mut self, node: &Node<'a>, with: String) -> Result<(), String> {
        let Node::List(head, _) = node else {
            return Err("universal-role rewrite: replace expects a list".into());
        };
        let start = self.offset(head)?;
        let end = self.close(node)? + 1;
        self.edits.push((start, end, Cow::Owned(with)));
        Ok(())
    }

    /// A short excerpt of the source around `token`, for error messages.
    fn context(&self, token: &str) -> String {
        let at = self.offset(token).unwrap_or(0);
        let mut start = at.saturating_sub(60);
        while !self.text.is_char_boundary(start) {
            start -= 1;
        }
        let mut end = (at + token.len() + 20).min(self.text.len());
        while !self.text.is_char_boundary(end) {
            end += 1;
        }
        self.text[start..end].split_whitespace().collect::<Vec<_>>().join(" ")
    }

    fn replace(&mut self, node: &Node<'a>, with: &'static str) -> Result<(), String> {
        let Node::List(head, _) = node else {
            return Err("universal-role rewrite: replace expects a list".into());
        };
        let start = self.offset(head)?;
        let end = self.close(node)? + 1;
        self.edits.push((start, end, Cow::Borrowed(with)));
        Ok(())
    }

    fn restriction(
        &mut self,
        node: &Node<'a>,
        existential: bool,
        role: &Node<'a>,
        filler: &Node<'a>,
    ) -> Result<(), String> {
        let constant = match filler {
            Node::Atom(name) if is_thing(name) => Some(THING),
            Node::Atom(name) if is_nothing(name) => Some(NOTHING),
            Node::List("ObjectOneOf", members) if existential && !members.is_empty() => {
                for member in members {
                    if let Node::Atom(ind) = member {
                        if !ind.starts_with('"')
                            && !ind.starts_with("_:")
                            && !super::fresh_iri::expand_token(ind, &self.prefixes)
                                .is_some_and(|iri| super::lenient::is_tracked_skolem_anon_iri(&iri))
                        {
                            self.dropped_individuals.insert(ind);
                        }
                    }
                }
                Some(THING)
            }
            _ => None,
        };
        if let Some(constant) = constant {
            return self.replace(node, constant);
        }
        let Node::List(head, _) = node else { unreachable!() };
        let start = self.offset(head)?;
        let role_end = self.end(role)?;
        let close = self.close(node)?;
        let (prefix, suffix) = if existential {
            (
                format!(
                    "ObjectSomeValuesFrom({} ObjectIntersectionOf(ObjectOneOf({}) \
                     ObjectSomeValuesFrom(ObjectInverseOf({})",
                    self.hub_role, self.hub_individual, self.hub_role
                ),
                "))",
            )
        } else {
            (
                format!(
                    "ObjectAllValuesFrom({} ObjectAllValuesFrom(ObjectInverseOf({})",
                    self.hub_role, self.hub_role
                ),
                ")",
            )
        };
        self.edits.push((start, role_end, Cow::Owned(prefix)));
        self.edits.push((close, close, Cow::Borrowed(suffix)));
        self.needs_hub = true;
        self.visit(filler)
    }
}

/// Rewrite universal-role restrictions and return the exact synthetic entities
/// introduced in this run (see the module documentation).
///
/// Returns the borrowed source with empty tracking when no rewrite is needed,
/// and an error when an occurrence of the builtin lies outside the positions
/// this pass encodes. The source must already be validated and have canonical
/// builtin spellings (`builtin_aliases::canonicalize`).
pub fn encode_tracked(text: &str) -> Result<EncodedUniversalRole<'_>, String> {
    let unchanged = || EncodedUniversalRole {
        text: Cow::Borrowed(text),
        hub_individual: None,
        hub_roles: Vec::new(),
    };
    if !text.contains("topObjectProperty") {
        return Ok(unchanged());
    }
    let prefixes = super::fresh_iri::parse_prefixes(text);
    let ns = super::fresh_iri::fresh_namespace(text, HUB_NAMESPACE_STEM, "#");
    let hub_role_iri = format!("{ns}link");
    let hub_ind_iri = format!("{ns}hub");
    let hub_univ_iri = format!("{ns}all");
    let hub_role = format!("<{hub_role_iri}>");
    let hub_individual = format!("<{hub_ind_iri}>");
    let hub_universal = format!("<{hub_univ_iri}>");

    let mut parser = Parser::new(text);
    while parser.peek() == Some("Prefix") {
        parser.parse()?;
    }
    if parser.next_tok() != Some("Ontology") || parser.next_tok() != Some("(") {
        return Ok(unchanged());
    }
    let mut top_nodes: Vec<Node<'_>> = Vec::new();
    let close_token = loop {
        match parser.peek() {
            None => return Err("universal-role rewrite: unterminated Ontology".into()),
            Some(")") => break parser.next_tok().unwrap_or(")"),
            Some(_) => {
                // Bare ontology and version IRIs are not logical occurrences.
                if let node @ Node::List(_, _) = parser.parse()? {
                    top_nodes.push(node);
                }
            }
        }
    };
    let universal_roles = syntactic_universal_object_properties(&top_nodes, &prefixes);
    let bottom_is_universal = universal_roles.contains(OWL_BOTTOM_OBJECT_PROPERTY_IRI);
    let mut rewriter = Rewriter {
        text,
        prefixes,
        universal_roles,
        hub_role,
        hub_individual,
        hub_universal,
        edits: Vec::new(),
        needs_hub: false,
        needs_universal: false,
        declared_individuals: std::collections::BTreeSet::new(),
        dropped_individuals: std::collections::BTreeSet::new(),
    };
    let close = rewriter.offset(close_token)?;
    for node in &top_nodes {
        rewriter.visit(node)?;
    }
    if rewriter.edits.is_empty() && !bottom_is_universal {
        return Ok(unchanged());
    }
    let mut tail = String::new();
    if bottom_is_universal {
        // `Δ^I × Δ^I = U^I ⊆ (owl:bottomObjectProperty)^I = ∅` is unsatisfiable
        // in every OWL 2 interpretation because `Δ^I ≠ ∅`.
        tail.push_str(&format!(" SubClassOf({THING} {NOTHING})"));
    }
    for ind in &rewriter.dropped_individuals {
        if !rewriter.declared_individuals.contains(ind) {
            tail.push_str(&format!(" Declaration(NamedIndividual({ind}))"));
        }
    }
    let (tracked_hub_ind, tracked_hub_roles) = if rewriter.needs_hub {
        let mut roles = vec![hub_role_iri];
        let universal = if rewriter.needs_universal {
            roles.push(hub_univ_iri);
            format!(
                " Declaration(ObjectProperty({})) \
                 SubObjectPropertyOf(ObjectPropertyChain({}) {})",
                rewriter.hub_universal,
                hub_chain_operands(&rewriter.hub_role),
                rewriter.hub_universal
            )
        } else {
            String::new()
        };
        tail.push_str(&format!(
            " Declaration(ObjectProperty({})) Declaration(NamedIndividual({})) \
             SubClassOf({THING} ObjectHasValue({} {})){universal}",
            rewriter.hub_role, rewriter.hub_individual, rewriter.hub_role, rewriter.hub_individual
        ));
        (Some(hub_ind_iri), roles)
    } else {
        (None, Vec::new())
    };
    if !tail.is_empty() {
        tail.push('\n');
        rewriter.edits.push((close, close, Cow::Owned(tail)));
    }
    let mut edits = rewriter.edits;
    edits.sort_by_key(|(start, end, _)| (*start, *end));
    let mut out = String::with_capacity(text.len() + 256 * edits.len());
    let mut copied = 0;
    for (start, end, replacement) in edits {
        if start < copied {
            return Err("universal-role rewrite: overlapping edits".into());
        }
        out.push_str(&text[copied..start]);
        out.push_str(&replacement);
        copied = end;
    }
    out.push_str(&text[copied..]);
    Ok(EncodedUniversalRole {
        text: Cow::Owned(out),
        hub_individual: tracked_hub_ind,
        hub_roles: tracked_hub_roles,
    })
}

/// Rewrite universal-role restrictions (see the module documentation).
pub fn encode(text: &str) -> Result<Cow<'_, str>, String> {
    encode_tracked(text).map(|encoded| encoded.text)
}

#[cfg(test)]
mod tests {
    use super::*;

    const HUB_NAMESPACE: &str = HUB_NAMESPACE_STEM;
    const HUB_ROLE: &str = "<urn:km:internal:universal-role#link>";
    const HUB_INDIVIDUAL: &str = "<urn:km:internal:universal-role#hub>";
    const HUB_UNIVERSAL: &str = "<urn:km:internal:universal-role#all>";

    fn rewritten(body: &str) -> String {
        let source = format!("Prefix(:=<urn:t#>) Ontology({body})");
        encode(&source).unwrap().into_owned()
    }

    #[test]
    fn constant_restrictions_fold_without_a_hub() {
        let _test_env = crate::test_env::read();
        let out = rewritten("SubClassOf(:A ObjectSomeValuesFrom(owl:topObjectProperty owl:Thing)) \
            SubClassOf(:B ObjectAllValuesFrom(owl:topObjectProperty owl:Nothing)) \
            SubClassOf(:C ObjectHasValue(owl:topObjectProperty :a)) \
            SubClassOf(:D ObjectSomeValuesFrom(owl:topObjectProperty ObjectOneOf(:a)))");
        assert!(!out.contains("topObjectProperty"), "{out}");
        assert!(!out.contains(HUB_NAMESPACE), "{out}");
        assert!(out.contains(&format!("SubClassOf(:A {THING})")), "{out}");
        assert!(out.contains(&format!("SubClassOf(:B {NOTHING})")), "{out}");
        assert!(out.contains(&format!("SubClassOf(:C {THING})")), "{out}");
        assert!(out.contains(&format!("SubClassOf(:D {THING})")), "{out}");
        assert!(out.contains("Declaration(NamedIndividual(:a))"), "{out}");
    }

    #[test]
    fn general_restrictions_use_the_hub_and_nest() {
        let _test_env = crate::test_env::read();
        let out = rewritten("EquivalentClasses(:T ObjectSomeValuesFrom(owl:topObjectProperty \
            ObjectIntersectionOf(:F ObjectAllValuesFrom(owl:topObjectProperty :G))))");
        assert!(!out.contains("topObjectProperty"), "{out}");
        let expected = format!(
            "EquivalentClasses(:T ObjectSomeValuesFrom({HUB_ROLE} ObjectIntersectionOf(ObjectOneOf({HUB_INDIVIDUAL}) \
             ObjectSomeValuesFrom(ObjectInverseOf({HUB_ROLE}) ObjectIntersectionOf(:F \
             ObjectAllValuesFrom({HUB_ROLE} ObjectAllValuesFrom(ObjectInverseOf({HUB_ROLE}) :G)))))))"
        );
        assert!(out.contains(&expected), "{out}\n{expected}");
        assert!(out.contains(&format!("SubClassOf({THING} ObjectHasValue({HUB_ROLE} {HUB_INDIVIDUAL}))")));
        // The output parses as one balanced ontology and is a fixpoint.
        let mut parser = Parser::new(&out);
        parser.parse().unwrap();
        let node = parser.parse().unwrap();
        assert_eq!(node.head(), Some("Ontology"));
        assert!(parser.peek().is_none());
        assert!(matches!(encode(&out).unwrap(), Cow::Borrowed(_)));
    }

    fn chain() -> String {
        format!("ObjectPropertyChain({HUB_ROLE} ObjectInverseOf({HUB_ROLE}))")
    }

    fn hub_axiom() -> String {
        format!("SubClassOf({THING} ObjectHasValue({HUB_ROLE} {HUB_INDIVIDUAL}))")
    }

    #[test]
    fn universal_sub_role_propagates_universal_closure_without_hub_chain() {
        let _test_env = crate::test_env::read();
        for sub in ["owl:topObjectProperty", "ObjectInverseOf(owl:topObjectProperty)"] {
            let out = rewritten(&format!("SubObjectPropertyOf({sub} :r) SubObjectPropertyOf(:r :s) SubClassOf(owl:Thing ObjectAllValuesFrom(:s :C))"));
            assert!(!out.contains("topObjectProperty"), "{out}");
            assert!(!out.contains("ObjectPropertyChain"), "must not emit S o S^- chain: {out}");
            assert!(out.contains(&format!("ObjectAllValuesFrom({HUB_ROLE} ObjectAllValuesFrom(ObjectInverseOf({HUB_ROLE}) :C))")), "{out}");
            assert!(out.contains(&hub_axiom()), "{out}");
        }
    }

    #[test]
    fn universal_chain_operands_become_the_hub_chain() {
        let _test_env = crate::test_env::read();
        let out = rewritten("SubObjectPropertyOf(ObjectPropertyChain(:s owl:topObjectProperty ObjectInverseOf(owl:topObjectProperty)) :r)");
        assert!(out.contains(&format!("SubObjectPropertyOf(ObjectPropertyChain(:s {HUB_UNIVERSAL} {HUB_UNIVERSAL}) :r)")), "{out}");
        assert!(out.contains(&format!("SubObjectPropertyOf({} {HUB_UNIVERSAL})", chain())), "{out}");
        assert!(out.contains(&hub_axiom()), "{out}");
    }

    #[test]
    fn equivalent_and_inverse_universal_members_fold_as_universal_and_detect_bottom_clash() {
        let _test_env = crate::test_env::read();
        let out = rewritten("EquivalentObjectProperties(:s owl:topObjectProperty ObjectInverseOf(:r)) InverseObjectProperties(:t owl:topObjectProperty) ObjectPropertyDomain(:t :D)");
        assert!(!out.contains("topObjectProperty"), "{out}");
        assert!(!out.contains("ObjectPropertyChain"), "{out}");
        assert!(out.contains(&format!("SubClassOf({THING} :D)")), "{out}");
        let clash = rewritten("EquivalentObjectProperties(:r owl:topObjectProperty) SubObjectPropertyOf(:r owl:bottomObjectProperty)");
        assert!(clash.contains(&format!("SubClassOf({THING} {NOTHING})")), "{clash}");
    }

    #[test]
    fn universal_tautologies_are_removed() {
        let _test_env = crate::test_env::read();
        for body in [
            "SubObjectPropertyOf(owl:topObjectProperty owl:topObjectProperty)",
            "SubObjectPropertyOf(ObjectPropertyChain(:r owl:topObjectProperty) owl:topObjectProperty)",
            "SubObjectPropertyOf(:r ObjectInverseOf(owl:topObjectProperty))",
            "TransitiveObjectProperty(owl:topObjectProperty)",
            "SymmetricObjectProperty(ObjectInverseOf(owl:topObjectProperty))",
            "ReflexiveObjectProperty(owl:topObjectProperty)",
            "EquivalentObjectProperties(owl:topObjectProperty ObjectInverseOf(owl:topObjectProperty))",
            "InverseObjectProperties(owl:topObjectProperty owl:topObjectProperty)",
        ] {
            let out = rewritten(&format!("{body} SubClassOf(:A :B)"));
            assert!(!out.contains("topObjectProperty"), "{body}: {out}");
            assert!(!out.contains(HUB_NAMESPACE), "{body}: {out}");
            assert!(out.contains("SubClassOf(:A :B)"), "{body}: {out}");
        }
    }

    #[test]
    fn universal_assertions_and_rule_atoms_are_constants() {
        let _test_env = crate::test_env::read();
        let out = rewritten("ObjectPropertyAssertion(owl:topObjectProperty :a :b) \
            NegativeObjectPropertyAssertion(ObjectInverseOf(owl:topObjectProperty) :c :d) \
            DLSafeRule(Body(ObjectPropertyAtom(owl:topObjectProperty Variable(<urn:x>) :e)) Head(ClassAtom(:B Variable(<urn:x>))))");
        assert!(!out.contains("topObjectProperty"), "{out}");
        assert!(out.contains(&format!("ClassAssertion({THING} :a) ClassAssertion({THING} :b)")), "{out}");
        assert!(out.contains(&format!("ClassAssertion({NOTHING} :c) ClassAssertion({THING} :d)")), "{out}");
        assert!(out.contains(&format!("Body(ClassAtom({THING} Variable(<urn:x>)) ClassAtom({THING} :e))")), "{out}");
    }

    /// Keys are DL-safe rules by the time this pass runs (`has_key` goes
    /// first), and cardinalities on `U` are not OWL 2 DL; the pass still
    /// rejects both rather than read `U` as an ordinary role.
    #[test]
    fn other_occurrences_are_rejected() {
        let _test_env = crate::test_env::read();
        for body in [
            "HasKey(:A (owl:topObjectProperty) ()) SubClassOf(:A ObjectSomeValuesFrom(owl:topObjectProperty :B))",
            "SubClassOf(:A ObjectMinCardinality(2 owl:topObjectProperty :B))",
        ] {
            let source = format!("Prefix(:=<urn:t#>) Ontology({body})");
            let error = encode(&source).unwrap_err();
            assert!(error.starts_with("unsupported: owl:topObjectProperty"), "{body}: {error}");
        }
    }

    #[test]
    fn a_source_without_the_builtin_is_unchanged() {
        let _test_env = crate::test_env::read();
        let source = "Prefix(:=<urn:t#>) Ontology(SubClassOf(:A ObjectSomeValuesFrom(:r :B)))";
        assert!(matches!(encode(source).unwrap(), Cow::Borrowed(_)));
    }

    #[test]
    fn vacuous_super_role_axioms_are_removed() {
        let _test_env = crate::test_env::read();
        for body in [
            "SubObjectPropertyOf(:r owl:topObjectProperty)",
            "SubObjectPropertyOf(ObjectPropertyChain(:r :s) owl:topObjectProperty)",
        ] {
            let out = rewritten(&format!("Declaration(ObjectProperty(:r)) {body}"));
            assert!(!out.contains("topObjectProperty"), "{out}");
            assert!(out.contains("Declaration(ObjectProperty(:r))"), "{out}");
        }
    }

    #[test]
    fn inverse_universal_role_and_domain_range_axioms_are_encoded() {
        let _test_env = crate::test_env::read();
        let out = rewritten("SubClassOf(:A ObjectSomeValuesFrom(ObjectInverseOf(owl:topObjectProperty) :B)) \
            ObjectPropertyDomain(Annotation(rdfs:comment \"d\") owl:topObjectProperty :C) \
            ObjectPropertyRange(ObjectInverseOf(owl:topObjectProperty) ObjectAllValuesFrom(owl:topObjectProperty :D))");
        assert!(!out.contains("topObjectProperty"), "{out}");
        assert!(out.contains(&format!("SubClassOf(:A ObjectSomeValuesFrom({HUB_ROLE} ObjectIntersectionOf(ObjectOneOf({HUB_INDIVIDUAL}) \
             ObjectSomeValuesFrom(ObjectInverseOf({HUB_ROLE}) :B))))")), "{out}");
        assert!(out.contains(&format!("SubClassOf(Annotation(rdfs:comment \"d\") {THING} :C)")), "{out}");
        assert!(out.contains(&format!("SubClassOf({THING} ObjectAllValuesFrom({HUB_ROLE} ObjectAllValuesFrom(ObjectInverseOf({HUB_ROLE}) :D)))")), "{out}");
    }

    #[test]
    fn admitted_side_occurrences_and_annotations_do_not_block() {
        let _test_env = crate::test_env::read();
        let out = rewritten("Declaration(ObjectProperty(owl:topObjectProperty)) \
            SubObjectPropertyOf(:r owl:topObjectProperty) \
            AnnotationAssertion(rdfs:comment owl:topObjectProperty \"x\") \
            SubClassOf(Annotation(rdfs:comment \"y\") :A ObjectAllValuesFrom(owl:topObjectProperty :B))");
        assert!(!out.contains("SubObjectPropertyOf(:r owl:topObjectProperty)"));
        assert!(out.contains(&format!("ObjectAllValuesFrom({HUB_ROLE} ObjectAllValuesFrom(ObjectInverseOf({HUB_ROLE}) :B))")), "{out}");
    }

    #[test]
    fn generated_namespace_in_source_renames_the_hub() {
        let _test_env = crate::test_env::read();
        let source = "Ontology(SubClassOf(<urn:km:internal:universal-role#hub> \
            ObjectSomeValuesFrom(owl:topObjectProperty <urn:B>)))";
        let encoded = encode_tracked(source).unwrap();
        let out = encoded.text.as_ref();
        assert!(!out.contains("topObjectProperty"), "{out}");
        assert!(out.contains("SubClassOf(<urn:km:internal:universal-role#hub> "), "{out}");
        assert_eq!(
            encoded.hub_individual.as_deref(),
            Some("urn:km:internal:universal-role-1#hub")
        );
        assert!(out.contains("<urn:km:internal:universal-role-1#hub>"), "{out}");
        assert!(out.contains("<urn:km:internal:universal-role-1#link>"), "{out}");
    }

    #[test]
    fn user_hub_iri_without_top_object_property_tracks_no_synthetic_hub() {
        let _test_env = crate::test_env::read();
        let source = "Ontology(Declaration(NamedIndividual(<urn:km:internal:universal-role#hub>)))";
        let encoded = encode_tracked(source).unwrap();
        assert!(matches!(encoded.text, Cow::Borrowed(_)));
        assert!(encoded.hub_individual.is_none());
        assert!(encoded.hub_roles.is_empty());
    }

    #[test]
    fn punned_universal_role_in_class_individual_and_data_positions_succeeds() {
        let _test_env = crate::test_env::read();
        let out = rewritten(
            "Declaration(ObjectProperty(:p)) Declaration(Class(:p)) Declaration(NamedIndividual(:p)) \
             Declaration(Class(:A)) Declaration(ObjectProperty(:r)) \
             EquivalentObjectProperties(:p owl:topObjectProperty) \
             SubClassOf(:p :A) ClassAssertion(:A :p) \
             ObjectPropertyDomain(:p :p) \
             SubClassOf(:A ObjectSomeValuesFrom(:r :p)) \
             SubClassOf(:A ObjectSomeValuesFrom(:p :p)) \
             ObjectPropertyAssertion(:r :p :p)",
        );
        assert!(!out.contains("topObjectProperty"), "{out}");
        assert!(out.contains("SubClassOf(:p :A)"), "{out}");
        assert!(out.contains("ClassAssertion(:A :p)"), "{out}");
        assert!(out.contains(&format!("SubClassOf({THING} :p)")), "{out}");
        assert!(out.contains("ObjectSomeValuesFrom(:r :p)"), "{out}");
        assert!(out.contains("ObjectPropertyAssertion(:r :p :p)"), "{out}");
        // Non-simple ObjectProperty position on a universal user role is still rejected.
        let bad = "Prefix(:=<urn:t#>) Ontology(EquivalentObjectProperties(:p owl:topObjectProperty) DisjointObjectProperties(:p :r))";
        assert!(encode(bad).is_err());
        let bad_card = "Prefix(:=<urn:t#>) Ontology(EquivalentObjectProperties(:p owl:topObjectProperty) SubClassOf(:A ObjectMinCardinality(2 :p :B)))";
        assert!(encode(bad_card).is_err());
    }
}
