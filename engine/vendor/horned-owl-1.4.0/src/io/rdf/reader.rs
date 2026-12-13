use Term::*;
use oxrdf::{BlankNode, NamedNode, NamedOrBlankNode, Triple};

use crate::{error::HornedError, io::ParserConfiguration, vocab::Facet};
use crate::{model::Literal, ontology::component_mapped::ComponentMappedOntology};
use crate::{model::*, vocab::Vocab};

use crate::ontology::indexed::ForIndex;
use crate::vocab::OWL as VOWL;
use crate::vocab::OWL2Datatype;
use crate::vocab::RDF as VRDF;
use crate::vocab::SWRL as VSWRL;
use crate::vocab::is_annotation_builtin;
use crate::{
    ontology::{
        declaration_mapped::DeclarationMappedIndex,
        indexed::ThreeIndexedOntology,
        logically_equal::{LogicallyEqualIndex, update_or_insert_logically_equal_component},
        set::{SetIndex, SetOntology},
    },
    resolve::strict_resolve_iri,
    vocab::RDFS as VRDFS,
};

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;
use std::io::Cursor;
use std::{io::BufRead, marker::PhantomData};

type OxTerm<'a> = ::oxrdf::Term;

/// Evaluate $body which should return a value while allowing the use
/// of the ? operator within body.
///
/// This is useful for unpacking multiple Option return values. The
/// first that unpacks to return makes the whole body return None.
macro_rules! ok_some {
    ($body:expr) => {
        (if let Some(retn) = (|| Some($body))() {
            Ok(Some(retn))
        } else {
            Ok(None)
        })
    };
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Ord, PartialOrd)]
pub struct BNode<A: ForIRI>(A);

// The order of the variants in the enum is crucial for round-tripping.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Term<A: ForIRI> {
    OWL(VOWL),
    RDF(VRDF),
    RDFS(VRDFS),
    SWRL(VSWRL),
    FacetTerm(Facet),
    Iri(IRI<A>),
    BNode(BNode<A>),
    Literal(Literal<A>),
}

impl<A: ForIRI> From<&VOWL> for Term<A> {
    fn from(value: &VOWL) -> Self {
        Self::OWL(value.clone())
    }
}

impl<A: ForIRI> From<&VRDF> for Term<A> {
    fn from(value: &VRDF) -> Self {
        Self::RDF(value.clone())
    }
}

impl<A: ForIRI> From<&VRDFS> for Term<A> {
    fn from(value: &VRDFS) -> Self {
        Self::RDFS(value.clone())
    }
}

impl<A: ForIRI> From<&VSWRL> for Term<A> {
    fn from(value: &VSWRL) -> Self {
        Self::SWRL(value.clone())
    }
}

impl<A: ForIRI> From<&Facet> for Term<A> {
    fn from(value: &Facet) -> Self {
        Self::FacetTerm(value.clone())
    }
}

impl<A: ForIRI> From<IRI<A>> for Term<A> {
    fn from(value: IRI<A>) -> Self {
        Self::Iri(value)
    }
}

impl<A: ForIRI> From<BNode<A>> for Term<A> {
    fn from(value: BNode<A>) -> Self {
        Self::BNode(value)
    }
}

impl<A: ForIRI> From<Literal<A>> for Term<A> {
    fn from(value: Literal<A>) -> Self {
        Self::Literal(value)
    }
}

impl<A: ForIRI> TryFrom<&crate::vocab::Vocab> for Term<A> {
    type Error = HornedError;

    fn try_from(value: &crate::vocab::Vocab) -> Result<Self, Self::Error> {
        match value {
            crate::vocab::Vocab::Facet(facet) => Ok(facet.into()),
            crate::vocab::Vocab::RDF(rdf) => Ok(rdf.into()),
            crate::vocab::Vocab::RDFS(rdfs) => Ok(rdfs.into()),
            crate::vocab::Vocab::OWL(owl) => Ok(owl.into()),
            crate::vocab::Vocab::SWRL(swrl) => Ok(swrl.into()),
            _ => Err(HornedError::invalid(value.to_string())),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
#[allow(dead_code)]
enum OrTerm<A: ForIRI> {
    Term(Term<A>),
    ClassExpression(ClassExpression<A>),
}

impl<A: ForIRI> From<ClassExpression<A>> for OrTerm<A> {
    fn from(c: ClassExpression<A>) -> OrTerm<A> {
        OrTerm::ClassExpression(c)
    }
}

impl<A: ForIRI> From<Term<A>> for OrTerm<A> {
    fn from(t: Term<A>) -> OrTerm<A> {
        OrTerm::Term(t)
    }
}

impl<A: ForIRI> Term<A> {
    fn substitute(self) -> Term<A> {
        if let Term::Iri(ref iri) = self
            && let Some(vocab) = Vocab::lookup(iri)
        {
            return match vocab {
                crate::vocab::Vocab::Facet(facet) => facet.into(),
                crate::vocab::Vocab::RDF(rdf) => rdf.into(),
                crate::vocab::Vocab::RDFS(rdfs) => rdfs.into(),
                crate::vocab::Vocab::OWL(owl) => owl.into(),
                crate::vocab::Vocab::SWRL(swrl) => swrl.into(),
                _ => self,
            };
        }
        self
    }
}

impl<A: ForIRI> TryFrom<&NamedNode> for Term<A> {
    type Error = HornedError;

    fn try_from(value: &NamedNode) -> Result<Self, Self::Error> {
        if let Some(res) = Vocab::lookup(value.as_str()) {
            Term::try_from(res)
        } else {
            Err(HornedError::invalid(value.as_str()))
        }
    }
}

impl TryFrom<&NamedNode> for crate::vocab::XSD {
    type Error = HornedError;

    fn try_from(value: &NamedNode) -> Result<Self, Self::Error> {
        value.as_str().parse::<Self>()
    }
}

impl<A: ForIRI> Build<A> {
    fn to_term_bn(nn: &BlankNode) -> Term<A> {
        Term::BNode(BNode(nn.clone().into_string().into()))
    }

    fn convert_to_pos_triple(&self, rio_triple: Triple, pos: u64) -> PosTriple<A> {
        PosTriple(
            [
                self.to_term_bnn(&rio_triple.subject),
                self.to_term_nn(&rio_triple.predicate),
                self.to_term(&rio_triple.object),
            ],
            pos,
        )
    }

    fn substitute_term(&self, term: [Term<A>; 3]) -> [Term<A>; 3] {
        let [subject, predicate, object] = term;
        let predicate = predicate.substitute();
        let object = if matches!(predicate, Term::RDF(VRDF::Type)) {
            object.substitute()
        } else {
            object
        };
        [subject, predicate, object]
    }

    fn substitute_triple(&self, triple: PosTriple<A>) -> PosTriple<A> {
        let PosTriple(term, pos) = triple;

        let term = self.substitute_term(term);

        PosTriple(term, pos)
    }

    fn convert_substitute_triple(&self, rio_triple: Triple, pos: u64) -> PosTriple<A> {
        self.substitute_triple(self.convert_to_pos_triple(rio_triple, pos))
    }

    fn to_term(&self, t: &OxTerm) -> Term<A> {
        match t {
            oxrdf::Term::NamedNode(iri) => self.to_term_nn(iri),
            oxrdf::Term::BlankNode(id) => Self::to_term_bn(id),
            oxrdf::Term::Literal(l) => self.to_term_lt(l),
        }
    }

    fn to_term_bnn(&self, subj: &NamedOrBlankNode) -> Term<A> {
        match subj {
            NamedOrBlankNode::NamedNode(nn) => self.to_term_nn(nn),
            NamedOrBlankNode::BlankNode(bn) => Self::to_term_bn(bn),
        }
    }

    fn to_term_nn(&self, nn: &NamedNode) -> Term<A> {
        Term::Iri(self.iri(nn.as_str()))
    }

    fn to_term_lt(&self, lt: &oxrdf::Literal) -> Term<A> {
        if let Some(lang) = lt.language() {
            return Term::Literal(Literal::Language {
                literal: lt.value().to_string(),
                lang: lang.to_string(),
            });
        }

        if lt.datatype().as_str() == "http://www.w3.org/2001/XMLSchema#string" {
            return Term::Literal(Literal::Simple {
                literal: lt.value().to_string(),
            });
        }

        Term::Literal(Literal::Datatype {
            literal: lt.value().to_string(),
            datatype_iri: self.iri(lt.datatype().as_str()),
        })
    }
}

macro_rules! d {
    () => {
        Default::default()
    };
}

/// The RDFOntology supports logical equality and IRI->type mapping
/// which are the two speeds ups that we need for RDF parsing.
pub trait RDFOntology<A: ForIRI, AA: ForIndex<A>>:
    AsRef<LogicallyEqualIndex<A, AA>>
    + AsRef<DeclarationMappedIndex<A, AA>>
    + AsRef<SetIndex<A, AA>>
    + Default
    + Debug
    + MutableOntology<A>
{
}

impl<A: ForIRI, AA: ForIndex<A>, T> RDFOntology<A, AA> for T where
    T: AsRef<LogicallyEqualIndex<A, AA>>
        + AsRef<DeclarationMappedIndex<A, AA>>
        + AsRef<SetIndex<A, AA>>
        + Default
        + Debug
        + MutableOntology<A>
{
}

#[derive(Debug)]
#[allow(clippy::type_complexity)]
pub struct ConcreteRDFOntology<A: ForIRI, AA: ForIndex<A>>(
    ThreeIndexedOntology<
        A,
        AA,
        SetIndex<A, AA>,
        DeclarationMappedIndex<A, AA>,
        LogicallyEqualIndex<A, AA>,
    >,
);

impl<A: ForIRI, AA: ForIndex<A>> Default for ConcreteRDFOntology<A, AA> {
    fn default() -> Self {
        Self(Default::default())
    }
}

pub type ConcreteRcRDFOntology = ConcreteRDFOntology<RcStr, RcAnnotatedComponent>;

impl<A: ForIRI, AA: ForIndex<A>> ConcreteRDFOntology<A, AA> {
    pub fn i(&self) -> &SetIndex<A, AA> {
        self.0.i()
    }

    pub fn j(&self) -> &DeclarationMappedIndex<A, AA> {
        self.0.j()
    }

    pub fn k(&self) -> &LogicallyEqualIndex<A, AA> {
        self.0.k()
    }

    pub fn index(
        self,
    ) -> (
        SetIndex<A, AA>,
        DeclarationMappedIndex<A, AA>,
        LogicallyEqualIndex<A, AA>,
    ) {
        self.0.index()
    }
}

impl<A: ForIRI, AA: ForIndex<A>> Ontology<A> for ConcreteRDFOntology<A, AA> {}

impl<A: ForIRI, AA: ForIndex<A>> MutableOntology<A> for ConcreteRDFOntology<A, AA> {
    fn insert<IAA>(&mut self, cmp: IAA) -> bool
    where
        IAA: Into<AnnotatedComponent<A>>,
    {
        self.0.insert(cmp)
    }

    fn take(&mut self, cmp: &AnnotatedComponent<A>) -> Option<AnnotatedComponent<A>> {
        self.0.take(cmp)
    }
}

impl<A: ForIRI, AA: ForIndex<A>> From<ConcreteRDFOntology<A, AA>> for SetOntology<A> {
    fn from(rdfo: ConcreteRDFOntology<A, AA>) -> SetOntology<A> {
        rdfo.index().0.into()
    }
}

impl<A: ForIRI, AA: ForIndex<A>> From<ConcreteRDFOntology<A, AA>>
    for ComponentMappedOntology<A, AA>
{
    fn from(rdfo: ConcreteRDFOntology<A, AA>) -> ComponentMappedOntology<A, AA> {
        let so: SetOntology<_> = rdfo.into();
        so.into()
    }
}

impl<A: ForIRI, AA: ForIndex<A>> AsRef<DeclarationMappedIndex<A, AA>>
    for ConcreteRDFOntology<A, AA>
{
    fn as_ref(&self) -> &DeclarationMappedIndex<A, AA> {
        self.j()
    }
}

impl<A: ForIRI, AA: ForIndex<A>> AsRef<LogicallyEqualIndex<A, AA>> for ConcreteRDFOntology<A, AA> {
    fn as_ref(&self) -> &LogicallyEqualIndex<A, AA> {
        self.k()
    }
}

impl<A: ForIRI, AA: ForIndex<A>> AsRef<SetIndex<A, AA>> for ConcreteRDFOntology<A, AA> {
    fn as_ref(&self) -> &SetIndex<A, AA> {
        self.i()
    }
}

#[derive(Debug)]
enum OntologyParserState {
    New,
    Imports,
    Declarations,
    Parse,
}

/// Represents all the parts of a set of RDF triples that were not
/// able to be completed parsed to OWL2 structures.
#[derive(Debug, Default)]
pub struct IncompleteParse<A: ForIRI> {
    /// Simple Triples are those were subject, object and predicate
    /// are all IRIs
    pub simple: Vec<PosTriple<A>>,
    /// BNode triples are those that start with a BNode, except where
    /// they are part of an RDF sequence.
    pub bnode: Vec<VPosTriple<A>>,
    /// BNode seq are those triples that are part of a sequence.
    pub bnode_seq: Vec<Vec<Term<A>>>,

    /// ClassExpression's that are otherwise unconnected to
    /// other parts of the Ontology.
    pub class_expression: Vec<ClassExpression<A>>,

    /// ObjectPropertyExpression' that are otherwise unconnected to
    /// other parts of the Ontology.
    pub object_property_expression: Vec<ObjectPropertyExpression<A>>,
    /// DataRange's that are otherwise unconnected to other parts of the
    /// Ontology.
    pub data_range: Vec<DataRange<A>>,
    /// Atom's that are otherwise unconnected to other parts of the
    /// Ontology.
    pub atom: BTreeMap<Term<A>, Atom<A>>,

    /// Annotations that are otherwise unconnected to other parts of
    /// the Ontology
    pub ann_map: BTreeMap<[Term<A>; 3], BTreeSet<Annotation<A>>>,
}

impl<A: ForIRI> IncompleteParse<A> {
    pub fn is_complete(&self) -> bool {
        self.simple.is_empty()
            && self.bnode.is_empty()
            && self.bnode_seq.is_empty()
            && self.class_expression.is_empty()
            && self.object_property_expression.is_empty()
            && self.data_range.is_empty()
            && self.ann_map.is_empty()
            && self.atom.is_empty()
    }
}

/// A triple of terms with a position from the file from which the
/// triple was read.
#[derive(Clone, Debug)]
pub struct PosTriple<A: ForIRI>([Term<A>; 3], u64);

impl<A: ForIRI> From<[Term<A>; 3]> for PosTriple<A> {
    fn from(t: [Term<A>; 3]) -> PosTriple<A> {
        PosTriple(t, 0)
    }
}

impl<A: ForIRI> PosTriple<A> {
    pub fn triple(&self) -> &[Term<A>; 3] {
        &self.0
    }

    pub fn as_triple(self) -> [Term<A>; 3] {
        self.0
    }

    pub fn triple_mut(&mut self) -> &mut [Term<A>; 3] {
        &mut self.0
    }

    pub fn position(&self) -> u64 {
        self.1
    }
}

/// A set of triples with a position in the file from which the
/// triples were loaded.
#[derive(Debug)]
pub struct VPosTriple<A: ForIRI>(Vec<[Term<A>; 3]>, u64);

impl<A: ForIRI> IntoIterator for VPosTriple<A> {
    type Item = [Term<A>; 3];

    type IntoIter = std::vec::IntoIter<[Term<A>; 3]>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<A: ForIRI> std::ops::Deref for VPosTriple<A> {
    type Target = Vec<[Term<A>; 3]>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<A: ForIRI> std::ops::DerefMut for VPosTriple<A> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<A: ForIRI> VPosTriple<A> {
    pub fn vec_triple(&self) -> &Vec<[Term<A>; 3]> {
        &self.0
    }

    pub fn as_triple(self) -> Vec<[Term<A>; 3]> {
        self.0
    }

    pub fn triple_mut(&mut self) -> &mut Vec<[Term<A>; 3]> {
        &mut self.0
    }

    pub fn position(&self) -> u64 {
        self.1
    }
}

/// An ontology parser which takes a set of RDF triples and turns them
/// into an RDFOntology.
#[derive(Debug)]
pub struct OntologyParser<'a, A: ForIRI, AA: ForIndex<A>, O: RDFOntology<A, AA>> {
    /// The ontology being populated
    o: O,
    b: &'a Build<A>,
    config: ParserConfiguration,

    // A vector of the triples from which we are parsing
    triple: Vec<PosTriple<A>>,
    // Triples with an IRI for subject, predicate and object
    simple: Vec<PosTriple<A>>,
    // Triples that start with a BNode
    bnode: BTreeMap<BNode<A>, VPosTriple<A>>,
    // The object of triples that are part of a sequence, keyed on the
    // bnode subject of the first known triple that is part of that sequence
    bnode_seq: BTreeMap<BNode<A>, Vec<Term<A>>>,

    // Parsed OWL Objects keyed on their bnode
    class_expression: BTreeMap<BNode<A>, ClassExpression<A>>,
    // KM patch: blank-node expressions already used by an axiom or a larger
    // expression. OWL 1 files reuse one blank node in several places
    // (W3C test WebOnt-disjointWith-003); keeping them non-destructively also
    // makes recursive multi-pass parsing order-independent.
    used_class_expression: BTreeSet<BNode<A>>,
    object_property_expression: BTreeMap<BNode<A>, ObjectPropertyExpression<A>>,
    used_object_property_expression: BTreeSet<BNode<A>>,
    data_range: BTreeMap<BNode<A>, DataRange<A>>,
    used_data_range: BTreeSet<BNode<A>>,
    // Annotations mapped to Triples
    ann_map: BTreeMap<[Term<A>; 3], BTreeSet<Annotation<A>>>,
    atom: BTreeMap<Term<A>, Atom<A>>,
    variable: BTreeMap<IRI<A>, Variable<A>>,
    // KM patch: all owl:Ontology header IRIs and anonymous ontology bnodes,
    // stored in sorted sets so header handling is order-independent.
    ontology_iris: BTreeSet<IRI<A>>,
    ontology_bnodes: BTreeSet<BNode<A>>,

    // How far through the parse have we got?
    state: OntologyParserState,
    // AA is otherwise unreferenced
    p: PhantomData<AA>,
}

impl<'a, A: ForIRI, AA: ForIndex<A>, O: RDFOntology<A, AA>> OntologyParser<'a, A, AA, O> {
    /// Return a new empty OntologyParser.
    pub fn new(
        b: &'a Build<A>,
        triple: Vec<PosTriple<A>>,
        config: ParserConfiguration,
    ) -> OntologyParser<'a, A, AA, O> {
        OntologyParser {
            o: d!(),
            b,
            config,

            triple,
            simple: d!(),
            bnode: d!(),
            bnode_seq: d!(),
            class_expression: d!(),
            used_class_expression: d!(),
            object_property_expression: d!(),
            used_object_property_expression: d!(),
            data_range: d!(),
            used_data_range: d!(),
            ann_map: d!(),
            atom: d!(),
            variable: d!(),
            ontology_iris: d!(),
            ontology_bnodes: d!(),
            state: OntologyParserState::New,
            p: d!(),
        }
    }

    pub fn try_from_bufread<'b, R: BufRead>(
        b: &'a Build<A>,
        bufread: &'b mut R,
        config: ParserConfiguration,
    ) -> Result<OntologyParser<'a, A, AA, O>, HornedError> {
        Self::try_from_bufread_with_format(
            b,
            bufread,
            config,
            config.rdf.format.unwrap_or(oxrdfio::RdfFormat::RdfXml),
        )
    }

    /// Deterministically remap blank-node IDs in triple-stream order so
    /// randomized blank-node IDs from `oxrdfio` cannot affect `BTreeMap`
    /// traversal order or serialized OFN output across runs, and every ID is
    /// a valid SPARQL `PN_LOCAL` label (`b00000001`, ...).
    fn canonicalize_bnode_ids(triples: &mut [PosTriple<A>]) {
        let mut map: BTreeMap<A, BNode<A>> = BTreeMap::new();
        let mut next_id = 0usize;
        let mut remap = |term: &mut Term<A>| {
            if let Term::BNode(bn) = term {
                let mapped = map.entry(bn.0.clone()).or_insert_with(|| {
                    next_id += 1;
                    BNode(format!("b{next_id:08}").into())
                });
                *bn = mapped.clone();
            }
        };
        for PosTriple(triple, _) in triples.iter_mut() {
            for term in triple.iter_mut() {
                remap(term);
            }
        }
    }

    pub fn try_from_bufread_with_format<'b, R: BufRead>(
        b: &'a Build<A>,
        bufread: &'b mut R,
        config: ParserConfiguration,
        format: oxrdfio::RdfFormat,
    ) -> Result<OntologyParser<'a, A, AA, O>, HornedError> {
        let parser = oxrdfio::RdfParser::from_format(format);
        let mut triples = vec![];
        let last_pos = std::cell::Cell::new(0);

        if format == oxrdfio::RdfFormat::RdfXml {
            let guarded = crate::io::xml_dtd::XmlGuardReader::new(bufread);
            for ox_quad in parser.for_reader(guarded) {
                let ox_triple = ox_quad
                    .map_err(|err| HornedError::invalid(format!("RDF syntax error: {err}")))?
                    .into();
                triples.push(b.convert_substitute_triple(ox_triple, last_pos.get()));
            }
        } else {
            for ox_quad in parser.for_reader(bufread) {
                let ox_triple = ox_quad
                    .map_err(|err| HornedError::invalid(format!("RDF syntax error: {err}")))?
                    .into();
                triples.push(b.convert_substitute_triple(ox_triple, last_pos.get()));
            }
        }
        Self::canonicalize_bnode_ids(&mut triples);

        Ok(OntologyParser::new(b, triples, config))
    }

    /// Return a new OntologyParser taking all triples from an BufRead
    /// in RDF-XML.
    pub fn from_bufread<'b, R: BufRead>(
        b: &'a Build<A>,
        bufread: &'b mut R,
        config: ParserConfiguration,
    ) -> OntologyParser<'a, A, AA, O> {
        Self::from_bufread_with_format(
            b,
            bufread,
            config,
            config.rdf.format.unwrap_or(oxrdfio::RdfFormat::RdfXml),
        )
    }

    pub fn from_bufread_with_format<'b, R: BufRead>(
        b: &'a Build<A>,
        bufread: &'b mut R,
        config: ParserConfiguration,
        format: oxrdfio::RdfFormat,
    ) -> OntologyParser<'a, A, AA, O> {
        let parser = oxrdfio::RdfParser::from_format(format);
        let mut triples = vec![];
        let last_pos = std::cell::Cell::new(0);

        if format == oxrdfio::RdfFormat::RdfXml {
            let guarded = crate::io::xml_dtd::XmlGuardReader::new(bufread);
            for ox_quad in parser.for_reader(guarded) {
                // TODO!
                let ox_triple = ox_quad.unwrap().into();
                triples.push(b.convert_substitute_triple(ox_triple, last_pos.get()));
                //last_pos.set(parser.buffer_position().try_into().unwrap());
            }
        } else {
            for ox_quad in parser.for_reader(bufread) {
                // TODO!
                let ox_triple = ox_quad.unwrap().into();
                triples.push(b.convert_substitute_triple(ox_triple, last_pos.get()));
                //last_pos.set(parser.buffer_position().try_into().unwrap());
            }
        }
        Self::canonicalize_bnode_ids(&mut triples);

        OntologyParser::new(b, triples, config)
    }

    /// Return an new OntologyParser taking all triples in RDF-XML from the given IRI.
    pub fn from_doc_iri(
        b: &'a Build<A>,
        iri: &IRI<A>,
        config: ParserConfiguration,
    ) -> OntologyParser<'a, A, AA, O> {
        OntologyParser::from_bufread(
            b,
            &mut Cursor::new(strict_resolve_iri(iri).expect("the IRI should resolve successfully")),
            config,
        )
    }

    /// Groups `triples` into `simple` (those which do not start with a BNode) and those that do.
    fn group_triples(
        triples: Vec<PosTriple<A>>,
        simple: &mut Vec<PosTriple<A>>,
        bnode: &mut BTreeMap<BNode<A>, VPosTriple<A>>,
    ) {
        // Next group together triples on a BNode, so we have
        // HashMap<BNodeID, Vec<[SpTerm; 3]> All of which should be
        // triples should begin with the BNodeId. We should be able to
        // gather these in a single pass.
        for t in triples {
            match t.triple() {
                // These triples define axioms and are pattern matched
                // along with the simple triples. This makes much of
                // my documentation slightly wrong.
                [_, Term::OWL(VOWL::DisjointWith), _]
                | [_, Term::OWL(VOWL::EquivalentClass), _]
                | [_, Term::OWL(VOWL::InverseOf), _]
                | [_, Term::RDFS(VRDFS::SubClassOf), _] => {
                    simple.push(t);
                }
                [Term::BNode(id), _, _] => {
                    // Are there any triples on this bnode already
                    let v = bnode
                        .entry(id.clone())
                        // if there are not store the location of this as it is the first
                        .or_insert_with(|| VPosTriple(vec![], t.1));
                    v.push(t.as_triple())
                }
                _ => {
                    simple.push(t);
                }
            }
        }
    }

    /// Find and group all triples on a sequence.
    fn stitch_seqs_1(&mut self) {
        let mut extended = false;

        for (k, v) in std::mem::take(&mut self.bnode) {
            match v.as_slice() {
                [
                    [_, Term::RDF(VRDF::First), val],
                    [_, Term::RDF(VRDF::Rest), Term::BNode(bnode_id)],
                    // Some sequences have a Type List, some do not,
                    // so do not use this as part of the lookup
                    ..,
                ] => {
                    // Only put sequence triples on bnode_seq if they
                    // are next in line for a sequence already on
                    // there, so we grow from the end backward.
                    let some_seq = self.bnode_seq.remove(bnode_id);
                    if let Some(mut seq) = some_seq {
                        seq.push(val.clone());
                        self.bnode_seq.insert(k.clone(), seq);
                        extended = true;
                    } else {
                        self.bnode.insert(k, v);
                    }
                }
                _ => {
                    self.bnode.insert(k, v);
                }
            };
        }

        if extended && !self.bnode.is_empty() {
            self.stitch_seqs_1()
        }
    }

    /// Find and group all triples on a sequence.
    fn stitch_seqs(&mut self) {
        for (k, v) in std::mem::take(&mut self.bnode) {
            match v.as_slice() {
                // Find the end of the list
                [
                    [_, Term::RDF(VRDF::First), val],
                    [_, Term::RDF(VRDF::Rest), Term::Iri(iri)],
                    // Lists may or may not have a "list" RDF type
                    ..,
                ] if **iri == **VRDF::Nil => {
                    self.bnode_seq.insert(k.clone(), vec![val.clone()]);
                }
                _ => {
                    self.bnode.insert(k, v);
                }
            };
        }

        self.stitch_seqs_1();

        for (_, v) in self.bnode_seq.iter_mut() {
            v.reverse();
        }
    }

    /// Process all import statements
    fn resolve_imports(&mut self) -> Vec<IRI<A>> {
        let mut v = vec![];
        // KM patch: an anonymous ontology header (`_:x rdf:type owl:Ontology`,
        // RDF/XML `<owl:Ontology/>`, as in most W3C OWL 2 test cases). Its
        // triples would otherwise stay on the blank node and the mapping would
        // be reported incomplete. The ontology stays anonymous; its imports and
        // annotations are read as for a named header.
        let anonymous: Vec<BNode<A>> = self
            .bnode
            .iter()
            .filter(|(_, group)| {
                group.iter().any(|t| {
                    matches!(
                        t,
                        [Term::BNode(_), Term::RDF(VRDF::Type), Term::OWL(VOWL::Ontology)]
                    )
                })
            })
            .map(|(k, _)| k.clone())
            .collect();
        for k in anonymous {
            self.ontology_bnodes.insert(k.clone());
            let Some(group) = self.bnode.remove(&k) else { continue };
            let mut rest = vec![];
            for t in group.0 {
                match &t {
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Ontology)] => {}
                    [_, Term::OWL(VOWL::Imports), Term::Iri(imp)] => {
                        v.push(imp.clone());
                        self.merge(AnnotatedComponent {
                            component: Import(imp.clone()).into(),
                            ann: BTreeSet::new(),
                        });
                    }
                    // Consume owl:versionIRI on an anonymous ontology header
                    // cleanly (do not turn it into an AnnotationProperty).
                    [_, Term::OWL(VOWL::VersionIRI), Term::Iri(_)] => {}
                    // Defer remaining triples on the anonymous ontology node
                    // until declarations have run so annotation vs logical
                    // predicates follow the exact same rule as named headers.
                    _ => rest.push(t),
                }
            }
            if !rest.is_empty() {
                self.bnode.insert(k, VPosTriple(rest, group.1));
            }
        }
        for t in std::mem::take(&mut self.simple) {
            match t.0 {
                [Term::Iri(_), Term::OWL(VOWL::Imports), Term::Iri(imp)] => {
                    v.push(imp.clone());
                    self.merge(AnnotatedComponent {
                        component: Import(imp).into(),
                        ann: BTreeSet::new(),
                    });
                }
                _ => self.simple.push(t),
            }
        }

        v
        // Section 3.1.2/table 4 of RDF Graphs
    }

    /// Process the header statement
    fn headers(&mut self) {
        //Section 3.1.2/table 4
        //   *:x rdf:type owl:Ontology .
        //[ *:x owl:versionIRI *:y .]
        let mut version_iris: BTreeMap<IRI<A>, BTreeSet<IRI<A>>> = BTreeMap::new();
        let triples = std::mem::take(&mut self.simple);
        for t in &triples {
            if let [Term::Iri(s), Term::RDF(VRDF::Type), Term::OWL(VOWL::Ontology)] = t.triple() {
                self.ontology_iris.insert(s.clone());
            }
        }
        for t in triples {
            match t.triple() {
                [Term::Iri(_), Term::RDF(VRDF::Type), Term::OWL(VOWL::Ontology)] => {}
                [Term::Iri(s), Term::OWL(VOWL::VersionIRI), Term::Iri(ob)]
                    if self.ontology_iris.contains(s) =>
                {
                    version_iris
                        .entry(s.clone())
                        .or_default()
                        .insert(ob.clone());
                }
                _ => self.simple.push(t),
            }
        }

        // Select OntologyID deterministically (independent of triple order):
        // prefer the lexicographically first ontology IRI carrying a versionIRI,
        // otherwise the lexicographically first ontology IRI.
        let (iri, viri) = if let Some((s, viris)) = version_iris.into_iter().next() {
            (Some(s), viris.into_iter().next())
        } else {
            (self.ontology_iris.iter().next().cloned(), None)
        };

        self.o.insert(OntologyID { iri, viri });
    }

    /// We should process the backward compatability rules, but
    /// currently do nothing here at all. I expect that there are not
    /// many OWL1 ontologies that need processing in existence.
    fn backward_compat(&mut self) {
        // Table 5, Table 6: see `owl1_compat`, applied before grouping.
    }

    /// KM patch: the backward-compatibility rules of the OWL 2 RDF mapping
    /// (section 3.1.2, table 5) that the W3C OWL 2 tests use:
    /// `x rdf:type owl:DataRange` reads as `x rdf:type rdfs:Datatype`, and a
    /// symmetric, transitive or inverse-functional property is an object
    /// property (`x rdf:type owl:ObjectProperty` is added).
    fn owl1_compat(triples: Vec<PosTriple<A>>) -> Vec<PosTriple<A>> {
        let mut out = Vec::with_capacity(triples.len());
        let mut declared: Vec<PosTriple<A>> = Vec::new();
        let mut object_properties: BTreeSet<IRI<A>> = Default::default();
        for t in triples {
            match &t.0 {
                [x, Term::RDF(VRDF::Type), Term::Iri(kind)]
                    if kind.as_ref() == "http://www.w3.org/2002/07/owl#DataRange" =>
                {
                    out.push(PosTriple([x.clone(), Term::RDF(VRDF::Type), Term::RDFS(VRDFS::Datatype)], t.1));
                }
                [Term::Iri(x), Term::RDF(VRDF::Type), Term::OWL(
                    VOWL::SymmetricProperty | VOWL::TransitiveProperty | VOWL::InverseFunctionalProperty,
                )] => {
                    if object_properties.insert(x.clone()) {
                        declared.push(PosTriple(
                            [Term::Iri(x.clone()), Term::RDF(VRDF::Type), Term::OWL(VOWL::ObjectProperty)],
                            t.1,
                        ));
                    }
                    out.push(t);
                }
                _ => out.push(t),
            }
        }
        out.extend(declared);
        out
    }

    fn parse_annotations(
        &self,
        triples: &[[Term<A>; 3]],
    ) -> Result<BTreeSet<Annotation<A>>, HornedError> {
        let mut ann = BTreeSet::default();
        for a in triples {
            ann.insert(self.annotation(a)?);
        }
        Ok(ann)
    }

    // Process annotations
    fn annotation(&self, t: &[Term<A>; 3]) -> Result<Annotation<A>, HornedError> {
        match t {
            // We assume that anything passed to here is an
            // annotation built in type
            [s, RDFS(rdfs), b] => {
                let iri = self.b.iri(rdfs.as_ref());
                self.annotation(&[s.clone(), Term::Iri(iri), b.clone()])
            }
            [s, OWL(owl), b] => {
                let iri = self.b.iri(owl.as_ref());
                self.annotation(&[s.clone(), Term::Iri(iri), b.clone()])
            }
            [_, Iri(p), ob @ Term::Literal(_)] => Ok(Annotation {
                ap: AnnotationProperty(p.clone()),
                av: self.convert_to_literal(ob).unwrap().into(),
            }),
            [_, Iri(p), Iri(ob)] => {
                // IRI annotation value
                Ok(Annotation {
                    ap: AnnotationProperty(p.clone()),
                    av: ob.clone().into(),
                })
            }
            [_, Iri(p), Term::BNode(bn)] => Ok(Annotation {
                ap: AnnotationProperty(p.clone()),
                av: self.anonymous_individual(bn).into(),
            }),
            all => Err(HornedError::invalid(format!(
                "Invalid annotation found {:?}",
                all
            ))),
        }
    }

    fn merge<IAA: Into<AnnotatedComponent<A>>>(&mut self, cmp: IAA) {
        let cmp = cmp.into();
        update_or_insert_logically_equal_component(&mut self.o, cmp);
    }

    /// Process axiom annotations.
    fn axiom_annotations(&mut self) -> Result<(), HornedError> {
        for (k, v) in std::mem::take(&mut self.bnode) {
            match v.as_slice() {
                [
                    [_, Term::OWL(VOWL::AnnotatedProperty), p], //:
                    [_, Term::OWL(VOWL::AnnotatedSource), sb],  //:
                    [_, Term::OWL(VOWL::AnnotatedTarget), ob],  //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Axiom)],
                    ann @ ..,
                ] => {
                    self.ann_map.insert(
                        // The original axiom that this annotation
                        // sits on will have it's IRIs convert to
                        // OWL/RDF vocab, so we must do this here or
                        // they will not match the key of the
                        // annotation.
                        self.b.substitute_term([sb.clone(), p.clone(), ob.clone()]),
                        self.parse_annotations(ann)?,
                    );
                }

                _ => {
                    self.bnode.insert(k, v);
                }
            }
        }

        Ok(())
    }

    /// Process named entity declaration axioms
    fn declarations(&mut self) {
        // Table 7
        for t in std::mem::take(&mut self.simple) {
            let entity = match t.triple() {
                [Term::Iri(s), Term::RDF(VRDF::Type), entity] => match entity {
                    Term::OWL(VOWL::Class) => Some(Class(s.clone()).into()),
                    Term::OWL(VOWL::ObjectProperty) => Some(ObjectProperty(s.clone()).into()),
                    Term::OWL(VOWL::AnnotationProperty) => {
                        Some(AnnotationProperty(s.clone()).into())
                    }
                    Term::OWL(VOWL::DatatypeProperty) => Some(DataProperty(s.clone()).into()),
                    Term::OWL(VOWL::NamedIndividual) => Some(NamedIndividual(s.clone()).into()),
                    Term::RDFS(VRDFS::Datatype) => Some(Datatype(s.clone()).into()),
                    _ => None,
                },
                _ => None,
            };

            if let Some(entity) = entity {
                let ann = self.ann_map.remove(t.triple()).unwrap_or_default();
                let ne: NamedOWLEntity<_> = entity;
                self.merge(AnnotatedComponent {
                    component: ne.into(),
                    ann,
                });
            } else {
                self.simple.push(t);
            }
        }
    }

    /// Process data ranges
    fn data_ranges(&mut self) -> Result<(), HornedError> {
        let data_range_len = self.data_range.len();
        let mut facet_map: BTreeMap<Term<A>, PosTriple<A>> = BTreeMap::new();

        for (k, v) in std::mem::take(&mut self.bnode) {
            match v.as_slice() {
                [triple @ [_, Term::FacetTerm(_), _]] => {
                    facet_map.insert(Term::BNode(k), PosTriple(triple.clone(), v.1));
                }
                _ => {
                    self.bnode.insert(k, v);
                }
            }
        }

        for (this_bnode, v) in std::mem::take(&mut self.bnode) {
            let dr: Result<_, HornedError> = match v.as_slice() {
                [
                    [_, Term::OWL(VOWL::IntersectionOf), Term::BNode(bnodeid)], //: rustfmt hard line!
                    [_, Term::RDF(VRDF::Type), Term::RDFS(VRDFS::Datatype)],
                ] => {
                    ok_some! {
                        DataRange::DataIntersectionOf(
                            self.retrieve_to_dr_seq(bnodeid)?
                        )
                    }
                }
                [
                    [_, Term::OWL(VOWL::UnionOf), Term::BNode(bnodeid)], //: rustfmt hard line!
                    [_, Term::RDF(VRDF::Type), Term::RDFS(VRDFS::Datatype)],
                ] => {
                    ok_some! {
                        DataRange::DataUnionOf(
                            self.retrieve_to_dr_seq(bnodeid)?
                        )
                    }
                }
                [
                    [_, Term::OWL(VOWL::DatatypeComplementOf), term], //:
                    [_, Term::RDF(VRDF::Type), Term::RDFS(VRDFS::Datatype)],
                ] => {
                    ok_some! {
                      DataRange::DataComplementOf(
                            Box::new(self.retrieve_to_dr(term)?)
                        )
                    }
                }
                [
                    [_, Term::OWL(VOWL::OneOf), Term::BNode(bnode)], //:
                    [_, Term::RDF(VRDF::Type), Term::RDFS(VRDFS::Datatype)],
                ] => {
                    ok_some! {
                        DataRange::DataOneOf(
                            self.retrieve_to_literal_seq(bnode)?
                        )
                    }
                }
                // KM patch: an untyped enumeration of literals (OWL 1 style;
                // W3C test New-Feature-Rational-002 in RDF/XML).
                [[_, Term::OWL(VOWL::OneOf), Term::BNode(bnode)]]
                    if self.bnode_seq.get(bnode).is_some_and(|seq| {
                        !seq.is_empty() && seq.iter().all(|t| matches!(t, Term::Literal(_)))
                    }) =>
                {
                    ok_some! {
                        DataRange::DataOneOf(self.retrieve_to_literal_seq(bnode)?)
                    }
                }
                [
                    [_, Term::OWL(VOWL::OnDatatype), Term::Iri(iri)], //:
                    [_, Term::OWL(VOWL::WithRestrictions), Term::BNode(id)], //:
                    [_, Term::RDF(VRDF::Type), Term::RDFS(VRDFS::Datatype)],
                ] => {
                    ok_some! {
                        {
                            if !self
                                .bnode_seq
                                .get(id)?
                                .iter()
                                .all(|fid| facet_map.contains_key(fid))
                            {
                                return None;
                            }
                            let facet_seq = self.bnode_seq.remove(id)?;
                            let some_facets =
                                facet_seq.into_iter().map(|id|
                                                          match facet_map.remove(&id)?.0 {
                                                              [_, Term::FacetTerm(facet), literal] => Some(
                                                                  FacetRestriction {
                                                                      f: facet,
                                                                      l: self.convert_to_literal(&literal)?,
                                                                  }
                                                              ),
                                                              _ => None
                                                          }
                                );

                            let facets:Option<Vec<FacetRestriction<_>>> = some_facets.collect();
                            DataRange::DatatypeRestriction(
                                iri.into(),
                                facets?
                            )
                        }
                    }
                }
                _ => Ok(None),
            };

            match dr? {
                Some(dr) => {
                    self.data_range.insert(this_bnode, dr);
                }
                _ => {
                    self.bnode.insert(this_bnode, v);
                }
            }
        }

        if self.data_range.len() > data_range_len {
            self.data_ranges()?;
        }

        // Shove any remaining facets back onto bnode so that they get
        // reported at the end
        self.bnode
            .extend(facet_map.into_iter().filter_map(|(k, v)| match k {
                Term::BNode(id) => Some((id, VPosTriple(vec![v.0], v.1))),
                _ => None,
            }));

        Ok(())
    }

    /// Process ObjectPropertyExpression
    fn object_property_expressions(&mut self) {
        for t in std::mem::take(&mut self.simple) {
            match t.0 {
                [Term::BNode(bn), Term::OWL(VOWL::InverseOf), Term::Iri(iri)] => {
                    self.object_property_expression.insert(
                        bn.clone(),
                        ObjectPropertyExpression::InverseObjectProperty(iri.into()),
                    );
                }
                _ => {
                    self.simple.push(t);
                }
            }
        }
    }

    // The following are a set of methods which move between RDF types
    // and OWL types. We use a standard naming scheme, with "convert"
    // where the change is stateless (except for `Build` caching),
    // "retrieve" where it involves changing other data structures by
    // side effect.

    /// Given a Term return an IRI if it can be converted to it
    fn convert_to_iri(&self, t: &Term<A>) -> Option<IRI<A>> {
        match t {
            Term::OWL(vowl) => Some(self.b.iri(vowl.as_ref())),
            Term::Iri(iri) => Some(iri.clone()),
            _ => None,
        }
    }

    /// Retrieve or convert to an SubObjectPropertyExpression or None.
    fn retrieve_to_sope(&mut self, t: &Term<A>) -> Option<SubObjectPropertyExpression<A>> {
        self.retrieve_to_ope(t).map(Into::into)
    }

    /// Retrieve or convert to an ObjectPropertyExpression or None.
    ///
    /// If we have a BNode, then need to retrieve this from an early
    /// part of the parse. If we have a term that can be converted
    /// into an IRI, then form an ObjectProperty from that.
    fn retrieve_to_ope(&mut self, t: &Term<A>) -> Option<ObjectPropertyExpression<A>> {
        if let Term::BNode(id) = t {
            let ope = self.object_property_expression.get(id).cloned()?;
            self.used_object_property_expression.insert(id.clone());
            Some(ope)
        } else {
            // Else convert it to an ObjectProperty
            self.convert_to_iri(t).map(Into::into)
        }
    }

    /// Convert Term to AnnotationProperty or None
    fn convert_to_ap(&mut self, t: &Term<A>) -> Option<AnnotationProperty<A>> {
        self.convert_to_iri(t).map(Into::into)
    }

    /// Convert Term to DataProperty or None
    fn convert_to_dp(&mut self, t: &Term<A>) -> Option<DataProperty<A>> {
        self.convert_to_iri(t).map(Into::into)
    }

    /// Convert a Term to a ClassExpression or retrieve it if it is a BNode
    fn retrieve_to_ce(&mut self, tce: &Term<A>) -> Option<ClassExpression<A>> {
        match tce {
            Term::BNode(id) => {
                let ce = self.class_expression.get(id).cloned();
                if ce.is_some() {
                    self.used_class_expression.insert(id.clone());
                }
                ce
            }
            _ => self.convert_to_iri(tce).map(Into::into),
        }
    }

    /// Retrieve an RDF sequence to OWL entities or None. See also
    /// [`retrieve_to_ce_seq`] and related methods.
    fn retrieve_to_seq<E>(
        &mut self,
        bnodeid: &BNode<A>,
        f: fn(s: &mut Self, &Term<A>) -> Option<E>,
    ) -> Option<Vec<E>> {
        self.bnode_seq
            // Returns Option<Vec<Term<A>>>
            .remove(bnodeid)
            // Returns Option<&Vec<Term<A>>>
            .as_ref()?
            .iter()
            // Returns iter Option<E>.
            // We pass in self here rather than the rather clearer use
            // of self in closures in calling functions because of the
            // capture semantics of the closure.
            .map(|e| f(self, e))
            // Collections to Option<Vec<E>>
            .collect()
    }

    /// Retrieve a `Vec` of `ClassExpression`, or None.
    fn retrieve_to_ce_seq(&mut self, bnodeid: &BNode<A>) -> Option<Vec<ClassExpression<A>>> {
        // For retrieve_to_ce_seq we need to check first that the all
        // the elements of the seq are going to return class
        // expression.
        //
        // The reason for this is the `class_expressions` method
        // builds up the `class_expression` hash by a recursive
        // call. The first time we need a CE seq, all of the elements
        // might not resolve. So we need not to remove the seq from
        // the bnode_seq Vec, or it will be gone the next time around
        // when we might need it
        if !self.bnode_seq.get(bnodeid)?.iter().all(|tce| match tce {
            Term::BNode(id) => self.class_expression.contains_key(id),
            _ => true,
        }) {
            return None;
        }

        self.retrieve_to_seq(bnodeid, |slf, t| slf.retrieve_to_ce(t))
    }

    /// Retrieve a Vec of Individual or None.
    fn retrieve_to_ni_seq(&mut self, bnodeid: &BNode<A>) -> Option<Vec<Individual<A>>> {
        self.retrieve_to_seq(bnodeid, |slf, t| slf.convert_to_iri(t).map(Into::into))
    }

    /// Retrieve a Vec of DataRange or None.
    fn retrieve_to_dr_seq(&mut self, bnodeid: &BNode<A>) -> Option<Vec<DataRange<A>>> {
        if !self.bnode_seq.get(bnodeid)?.iter().all(|tdr| match tdr {
            Term::BNode(id) => self.data_range.contains_key(id),
            _ => true,
        }) {
            return None;
        }
        self.retrieve_to_seq(bnodeid, |slf, t| slf.retrieve_to_dr(t))
    }

    /// Retrieve a Vec of Literal or None.
    fn retrieve_to_literal_seq(&mut self, bnodeid: &BNode<A>) -> Option<Vec<Literal<A>>> {
        self.retrieve_to_seq(bnodeid, |slf, t| slf.convert_to_literal(t))
    }

    /// Retrieve a Vec of Atom or None.
    fn retrieve_to_atom_seq(&mut self, bnodeid: &BNode<A>) -> Option<Vec<Atom<A>>> {
        self.retrieve_to_seq(bnodeid, |slf, t| slf.atom.remove(t))
    }

    /// Retrieve a Vec of Dargument or None.
    fn retrieve_to_dargument_seq(&mut self, bnodeid: &BNode<A>) -> Option<Vec<DArgument<A>>> {
        self.retrieve_to_seq(bnodeid, |slf, t| slf.retrieve_to_dargument(t))
    }

    /// Retrieve a DataRange or None.
    fn retrieve_to_dr(&mut self, t: &Term<A>) -> Option<DataRange<A>> {
        match t {
            Term::Iri(iri) => {
                let dt: Datatype<_> = iri.into();
                Some(dt.into())
            }
            Term::BNode(id) => {
                let dr = self.data_range.get(id).cloned()?;
                self.used_data_range.insert(id.clone());
                Some(dr)
            }
            _ => None,
        }
    }

    /// Convert to u32 or None.
    fn convert_to_u32(&self, t: &Term<A>) -> Option<u32> {
        match t {
            Term::Literal(val) => val.literal().parse::<u32>().ok(),
            _ => None,
        }
    }

    /// Convert to Literal or None.
    fn convert_to_literal(&self, t: &Term<A>) -> Option<Literal<A>> {
        match t {
            Term::Literal(ob) => Some(ob.clone()),
            _ => None,
        }
    }

    /// Convert to an IArgument or None
    fn retrieve_to_iargument(&mut self, t: &Term<A>) -> Option<IArgument<A>> {
        match t {
            Term::BNode(bn) => Some(IArgument::Individual(self.anonymous_individual(bn).into())),
            Term::Iri(iri) => self
                // if it is a variable return it
                .variable
                .get(iri)
                .map(|var| var.clone().into())
                // or else it's an individual
                .or_else(|| Some(NamedIndividual(iri.clone()).into())),
            _ => None,
        }
    }

    /// Retrieve or Convert to a DArgument or None.
    fn retrieve_to_dargument(&self, t: &Term<A>) -> Option<DArgument<A>> {
        match t {
            Term::Literal(l) => Some(DArgument::Literal(l.clone())),
            Term::Iri(i) => self.variable.get(i).map(|v| DArgument::Variable(v.clone())),
            _ => None,
        }
    }

    /// Give a Term, return the NamedOWLEntityKind that it represents,
    /// or a Class if we do not know.
    fn distinguish_term_kind(&mut self, term: &Term<A>, ic: &[&O]) -> Option<NamedOWLEntityKind> {
        match term {
            Term::Iri(iri) if crate::vocab::is_xsd_datatype(iri) => {
                Some(NamedOWLEntityKind::Datatype)
            }
            Term::Iri(iri) => self.distinguish_declaration_kind(iri, ic),
            // TODO: this might be too general. At the moment, I am
            // only using this function to distinguish between a
            // datatype and an class
            _ => Some(NamedOWLEntityKind::Class),
        }
    }

    /// Given an IRI work out its declaration kind, as defined in
    /// either this Ontology or any Ontology in the import closure.
    ///
    /// If there are multiple contradictory declarations, declarations
    /// in this Ontology will considered first, but otherwise the
    /// result is not defined.
    fn distinguish_declaration_kind(
        &mut self,
        iri: &IRI<A>,
        ic: &[&O],
    ) -> Option<NamedOWLEntityKind> {
        // KM patch: the built-in properties need no declaration.
        match iri.as_ref() {
            "http://www.w3.org/2002/07/owl#topObjectProperty"
            | "http://www.w3.org/2002/07/owl#bottomObjectProperty" => {
                return Some(NamedOWLEntityKind::ObjectProperty)
            }
            "http://www.w3.org/2002/07/owl#topDataProperty"
            | "http://www.w3.org/2002/07/owl#bottomDataProperty" => {
                return Some(NamedOWLEntityKind::DataProperty)
            }
            _ => {}
        }
        // For this ontology
        [&self.o]
            .iter()
            // and the import closure
            .chain(ic.iter())
            // find the first declaration
            .find_map(|o| {
                <O as AsRef<DeclarationMappedIndex<A, AA>>>::as_ref(o).declaration_kind(iri)
            })
    }

    /// Distinguish or retrieve the property kind using either a
    /// declaration or, for BNode the presence of an
    /// ObjectPropertyExpression.
    ///
    /// In lax mode, return an ObjectProperty if no declaration is
    /// known.
    fn distinguish_retrieve_property_kind(
        &mut self,
        term: &Term<A>,
        ic: &[&O],
    ) -> Option<PropertyExpression<A>> {
        match term {
            Term::OWL(vowl) => {
                let iri = self.b.iri(vowl.as_ref());
                self.distinguish_retrieve_property_kind(&Term::Iri(iri), ic)
            }
            Term::Iri(iri) => match self.distinguish_declaration_kind(iri, ic) {
                Some(NamedOWLEntityKind::AnnotationProperty) => {
                    Some(PropertyExpression::AnnotationProperty(iri.into()))
                }
                Some(NamedOWLEntityKind::DataProperty) => {
                    Some(PropertyExpression::DataProperty(iri.into()))
                }
                Some(NamedOWLEntityKind::ObjectProperty) => {
                    Some(PropertyExpression::ObjectPropertyExpression(iri.into()))
                }
                _ if self.config.rdf.lax => {
                    Some(PropertyExpression::ObjectPropertyExpression(iri.into()))
                }
                _ => None,
            },
            Term::BNode(id) => {
                let ope = self.object_property_expression.get(id).cloned()?;
                self.used_object_property_expression.insert(id.clone());
                Some(ope.into())
            }
            _ => None,
        }
    }

    /// Return the property kind of the pair of terms.
    ///
    /// If either or both of the pair is a known type return that.  If
    /// the pair are two different types, return an Error if parsing
    /// is strict or favour the first, if possible. If neither is
    /// known return None.
    #[allow(clippy::type_complexity)]
    fn distinguish_retrieve_property_term_pair_kind(
        &mut self,
        a: &Term<A>,
        b: &Term<A>,
        ic: &[&O],
    ) -> Result<Option<(PropertyExpression<A>, PropertyExpression<A>)>, HornedError> {
        let mut mix_match = |a: &BNode<A>, b| {
            let ope = self.object_property_expression.get(a).cloned();
            let decl = self.distinguish_declaration_kind(b, ic);
            match (ope, decl) {
                (Some(ope), Some(NamedOWLEntityKind::ObjectProperty)) | (Some(ope), None) => {
                    self.used_object_property_expression.insert(a.clone());
                    Ok(Some((ope.into(), ObjectProperty(b.clone()).into())))
                }
                (Some(ope), _any) if self.config.rdf.lax => {
                    self.used_object_property_expression.insert(a.clone());
                    Ok(Some((ope.into(), ObjectProperty(b.clone()).into())))
                }
                _ => Err(HornedError::invalid(format!(
                    "Types of two properties do not match: {:?} and {:?}",
                    a, b
                ))),
            }
        };

        match (a, b) {
            (Term::BNode(a), Term::BNode(b)) => {
                let pair = self
                    .object_property_expression
                    .get(a)
                    .cloned()
                    .zip(self.object_property_expression.get(b).cloned());
                if pair.is_some() {
                    self.used_object_property_expression.insert(a.clone());
                    self.used_object_property_expression.insert(b.clone());
                }
                Ok(pair.map(|(a, b)| {
                    (
                        PropertyExpression::ObjectPropertyExpression(a),
                        PropertyExpression::ObjectPropertyExpression(b),
                    )
                }))
            }
            (Term::BNode(a), Term::Iri(b)) => mix_match(a, b),
            (Term::Iri(a), Term::BNode(b)) => {
                let t = mix_match(b, a);
                t.map(|o| o.map(|t| (t.1, t.0)))
            }
            (Term::Iri(a), Term::Iri(b)) => self.distinguish_property_iri_pair_kind(a, b, ic),
            _ => Ok(None),
        }
    }

    /// Distinguish the type of a property pair. If one property has a
    /// known type, both are assumed to be the same; if there are
    /// contradictory types return an error or, in lax mode, favour
    /// the first.
    #[allow(clippy::type_complexity)]
    fn distinguish_property_iri_pair_kind(
        &mut self,
        a: &IRI<A>,
        b: &IRI<A>,
        ic: &[&O],
    ) -> Result<Option<(PropertyExpression<A>, PropertyExpression<A>)>, HornedError> {
        use crate::model::NamedOWLEntityKind as NEK;
        match (
            self.distinguish_declaration_kind(a, ic),
            self.distinguish_declaration_kind(b, ic),
        ) {
            (Some(NEK::ObjectProperty), Some(NEK::ObjectProperty))
            | (Some(NEK::ObjectProperty), None)
            | (None, Some(NEK::ObjectProperty)) => Ok(Some((
                ObjectProperty(a.clone()).into(),
                ObjectProperty(b.clone()).into(),
            ))),
            (Some(NEK::DataProperty), Some(NEK::DataProperty))
            | (Some(NEK::DataProperty), None)
            | (None, Some(NEK::DataProperty)) => Ok(Some((
                DataProperty(a.clone()).into(),
                DataProperty(b.clone()).into(),
            ))),
            (Some(NEK::AnnotationProperty), Some(NEK::AnnotationProperty))
            | (Some(NEK::AnnotationProperty), None)
            | (None, Some(NEK::AnnotationProperty)) => Ok(Some((
                AnnotationProperty(a.clone()).into(),
                AnnotationProperty(b.clone()).into(),
            ))),
            (Some(NEK::ObjectProperty), _) if self.config.rdf.lax => Ok(Some((
                ObjectProperty(a.clone()).into(),
                ObjectProperty(b.clone()).into(),
            ))),
            (Some(NEK::DataProperty), _) if self.config.rdf.lax => Ok(Some((
                DataProperty(a.clone()).into(),
                DataProperty(b.clone()).into(),
            ))),
            (Some(NEK::AnnotationProperty), _) if self.config.rdf.lax => Ok(Some((
                AnnotationProperty(a.clone()).into(),
                AnnotationProperty(b.clone()).into(),
            ))),
            _ => Err(HornedError::invalid(format!(
                "Types of two properties do not match: {:?} and {:?}",
                a, b
            ))),
        }
    }

    /// Returns an errorif spe is an AnnotationProperty or None if it
    /// is none.
    ///
    /// panics if spe is any other kind of property
    fn error_or_none_on_annotation<X>(
        spe: Option<PropertyExpression<A>>,
        pos: u64,
    ) -> Result<Option<X>, HornedError> {
        match spe {
            Some(PropertyExpression::AnnotationProperty(_)) => Err(HornedError::invalid_at(
                "Unexpected property kind in restriction",
                pos,
            )),
            None => Ok(None),
            // We should already have checked to see whether spe is an
            // Object or Data property meaning that the whole match is
            // exhaustive but we cannot express that in the type system.
            _ => panic!("error_or_none_on_annotation called with wrong type"),
        }
    }

    /// Process class expressions.
    fn class_expressions(&mut self, ic: &[&O]) -> Result<(), HornedError> {
        let mut parsed_new_ce = false;

        for (this_bnode, v) in std::mem::take(&mut self.bnode) {
            let ce: Result<_, HornedError> = match v.as_slice() {
                [
                    [_, Term::OWL(VOWL::OnProperty), pr],           //:
                    [_, Term::OWL(VOWL::SomeValuesFrom), ce_or_dr], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => match self.distinguish_retrieve_property_kind(pr, ic) {
                    Some(PropertyExpression::ObjectPropertyExpression(ope)) => {
                        ok_some!(ClassExpression::ObjectSomeValuesFrom {
                            ope,
                            bce: self.retrieve_to_ce(ce_or_dr)?.into()
                        })
                    }
                    Some(PropertyExpression::DataProperty(dp)) => {
                        ok_some!(ClassExpression::DataSomeValuesFrom {
                            dp,
                            dr: self.retrieve_to_dr(ce_or_dr)?
                        })
                    }
                    any => Self::error_or_none_on_annotation(any, v.position()),
                },
                [
                    [_, Term::OWL(VOWL::HasValue), val],  //:
                    [_, Term::OWL(VOWL::OnProperty), pr], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => match self.distinguish_retrieve_property_kind(pr, ic) {
                    Some(PropertyExpression::ObjectPropertyExpression(ope)) => {
                        ok_some!(ClassExpression::ObjectHasValue {
                            ope,
                            i: NamedIndividual(self.convert_to_iri(val)?).into()
                        })
                    }
                    Some(PropertyExpression::DataProperty(dp)) => {
                        ok_some!(ClassExpression::DataHasValue {
                            dp,
                            l: self.convert_to_literal(val)?
                        })
                    }
                    any => Self::error_or_none_on_annotation(any, v.position()),
                },
                [
                    [_, Term::OWL(VOWL::AllValuesFrom), ce_or_dr], //:
                    [_, Term::OWL(VOWL::OnProperty), pr],          //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => match self.distinguish_retrieve_property_kind(pr, ic) {
                    Some(PropertyExpression::ObjectPropertyExpression(ope)) => {
                        ok_some!(ClassExpression::ObjectAllValuesFrom {
                            ope,
                            bce: self.retrieve_to_ce(ce_or_dr)?.into()
                        })
                    }
                    Some(PropertyExpression::DataProperty(dp)) => {
                        ok_some!(ClassExpression::DataAllValuesFrom {
                            dp,
                            dr: self.retrieve_to_dr(ce_or_dr)?
                        })
                    }
                    any => Self::error_or_none_on_annotation(any, v.position()),
                },
                [
                    [_, Term::OWL(VOWL::OneOf), Term::BNode(bnodeid)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Class)],
                ] => Ok(self
                    .retrieve_to_ni_seq(bnodeid)
                    .map(ClassExpression::ObjectOneOf)),
                // KM patch: an untyped enumeration of individuals (OWL 1 / RL
                // style, `_:x owl:oneOf ( :X :Y )` without `rdf:type owl:Class`).
                [[_, Term::OWL(VOWL::OneOf), Term::BNode(bnodeid)]]
                    if self.bnode_seq.get(bnodeid).is_some_and(|seq| {
                        !seq.is_empty() && seq.iter().all(|t| matches!(t, Term::Iri(_)))
                    }) =>
                {
                    Ok(self.retrieve_to_ni_seq(bnodeid).map(ClassExpression::ObjectOneOf))
                }
                [
                    [_, Term::OWL(VOWL::HasSelf), _], //:
                    [_, Term::OWL(VOWL::OnProperty), pr],
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => Ok(self.retrieve_to_ope(pr).map(ClassExpression::ObjectHasSelf)),
                [
                    [_, Term::OWL(VOWL::IntersectionOf), Term::BNode(bnodeid)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Class)],
                ] => Ok(self
                    .retrieve_to_ce_seq(bnodeid)
                    .map(|ces| self.nary_ce(ces, true))),
                [
                    [_, Term::OWL(VOWL::UnionOf), Term::BNode(bnodeid)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Class)],
                ] => Ok(self
                    .retrieve_to_ce_seq(bnodeid)
                    .map(|ces| self.nary_ce(ces, false))),
                [
                    [_, Term::OWL(VOWL::ComplementOf), tce], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Class)],
                ] => Ok(self
                    .retrieve_to_ce(tce)
                    .map(|ce| ClassExpression::ObjectComplementOf(ce.into()))),
                [
                    [_, Term::OWL(VOWL::OnDataRange), dr],               //:
                    [_, Term::OWL(VOWL::OnProperty), Term::Iri(pr)],     //:
                    [_, Term::OWL(VOWL::QualifiedCardinality), literal], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => {
                    ok_some! {
                        ClassExpression::DataExactCardinality
                        {
                            n:self.convert_to_u32(literal)?,
                            dp: pr.into(),
                            dr: self.retrieve_to_dr(dr)?
                        }
                    }
                }
                [
                    [_, Term::OWL(VOWL::MaxQualifiedCardinality), literal], //:
                    [_, Term::OWL(VOWL::OnDataRange), dr],                  //:
                    [_, Term::OWL(VOWL::OnProperty), Term::Iri(pr)],        //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => {
                    ok_some! {
                        ClassExpression::DataMaxCardinality
                        {
                            n:self.convert_to_u32(literal)?,
                            dp: pr.into(),
                            dr: self.retrieve_to_dr(dr)?
                        }
                    }
                }
                [
                    [_, Term::OWL(VOWL::MinQualifiedCardinality), literal], //:
                    [_, Term::OWL(VOWL::OnDataRange), dr],                  //:
                    [_, Term::OWL(VOWL::OnProperty), Term::Iri(pr)],        //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => {
                    ok_some! {
                        ClassExpression::DataMinCardinality
                        {
                            n:self.convert_to_u32(literal)?,
                            dp: pr.into(),
                            dr: self.retrieve_to_dr(dr)?
                        }
                    }
                }
                //_:x rdf:type owl:Restriction .
                //_:x owl:cardinality NN_INT(n) .
                //_:x owl:onProperty y .
                //{ OPE(y) ≠ ε }
                [
                    [_, Term::OWL(VOWL::Cardinality), literal], //:
                    [_, Term::OWL(VOWL::OnProperty), pr],       //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => match self.distinguish_retrieve_property_kind(pr, ic) {
                    Some(PropertyExpression::ObjectPropertyExpression(ope)) => {
                        ok_some!(ClassExpression::ObjectExactCardinality {
                            n: self.convert_to_u32(literal)?,
                            ope,
                            bce: self.b.class(VOWL::Thing).into()
                        })
                    }
                    Some(PropertyExpression::DataProperty(dp)) => {
                        ok_some!(ClassExpression::DataExactCardinality {
                            n: self.convert_to_u32(literal)?,
                            dp,
                            dr: self.b.datatype(OWL2Datatype::Literal).into(),
                        })
                    }
                    any => Self::error_or_none_on_annotation(any, v.position()),
                },
                [
                    [_, Term::OWL(VOWL::OnClass), tce],                  //:
                    [_, Term::OWL(VOWL::OnProperty), Term::Iri(pr)],     //:
                    [_, Term::OWL(VOWL::QualifiedCardinality), literal], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => {
                    ok_some! {
                        ClassExpression::ObjectExactCardinality
                        {
                            n:self.convert_to_u32(literal)?,
                            ope: pr.into(),
                            bce: self.retrieve_to_ce(tce)?.into()
                        }
                    }
                }
                // KM patch: unqualified MinCardinality on a data property is a
                // DataMin cardinality over rdfs:Literal (as owl:cardinality
                // above); it was read as an object restriction.
                [
                    [_, Term::OWL(VOWL::MinCardinality), literal],   //:
                    [_, Term::OWL(VOWL::OnProperty), pr @ Term::Iri(_)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => match self.distinguish_retrieve_property_kind(pr, ic) {
                    Some(PropertyExpression::DataProperty(dp)) => ok_some!(ClassExpression::DataMinCardinality {
                        n: self.convert_to_u32(literal)?,
                        dp,
                        dr: self.b.datatype(OWL2Datatype::Literal).into(),
                    }),
                    Some(PropertyExpression::AnnotationProperty(_)) => Ok(None),
                    _ => {
                        let Term::Iri(pr) = pr else { unreachable!() };
                        ok_some! {
                            ClassExpression::ObjectMinCardinality
                            {
                                n:self.convert_to_u32(literal)?,
                                ope: pr.into(),
                                bce: self.b.class(VOWL::Thing).into()
                            }
                        }
                    }
                },
                [
                    [_, Term::OWL(VOWL::MinQualifiedCardinality), literal], //:
                    [_, Term::OWL(VOWL::OnClass), tce],                     //:
                    [_, Term::OWL(VOWL::OnProperty), Term::Iri(pr)],        //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => {
                    ok_some! {
                        ClassExpression::ObjectMinCardinality
                        {
                            n:self.convert_to_u32(literal)?,
                            ope: pr.into(),
                            bce: self.retrieve_to_ce(tce)?.into()
                        }
                    }
                }
                // KM patch: unqualified MaxCardinality on a data property is a
                // DataMax cardinality over rdfs:Literal (as owl:cardinality
                // above); it was read as an object restriction.
                [
                    [_, Term::OWL(VOWL::MaxCardinality), literal],   //:
                    [_, Term::OWL(VOWL::OnProperty), pr @ Term::Iri(_)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => match self.distinguish_retrieve_property_kind(pr, ic) {
                    Some(PropertyExpression::DataProperty(dp)) => ok_some!(ClassExpression::DataMaxCardinality {
                        n: self.convert_to_u32(literal)?,
                        dp,
                        dr: self.b.datatype(OWL2Datatype::Literal).into(),
                    }),
                    Some(PropertyExpression::AnnotationProperty(_)) => Ok(None),
                    _ => {
                        let Term::Iri(pr) = pr else { unreachable!() };
                        ok_some! {
                            ClassExpression::ObjectMaxCardinality
                            {
                                n:self.convert_to_u32(literal)?,
                                ope: pr.into(),
                                bce: self.b.class(VOWL::Thing).into()
                            }
                        }
                    }
                },
                [
                    [_, Term::OWL(VOWL::MaxQualifiedCardinality), literal], //:
                    [_, Term::OWL(VOWL::OnClass), tce],                     //:
                    [_, Term::OWL(VOWL::OnProperty), Term::Iri(pr)],        //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Restriction)],
                ] => {
                    ok_some! {
                        ClassExpression::ObjectMaxCardinality
                        {
                            n:self.convert_to_u32(literal)?,
                            ope: pr.into(),
                            bce: self.retrieve_to_ce(tce)?.into()
                        }
                    }
                }
                _a => Ok(None),
            };

            match ce? {
                Some(ce) => {
                    self.class_expression.insert(this_bnode, ce);
                    parsed_new_ce = true;
                }
                _ => {
                    self.bnode.insert(this_bnode, v);
                }
            }
        }

        if parsed_new_ce {
            self.class_expressions(ic)?
        }

        Ok(())
    }

    /// KM patch: OWL 1 files write `owl:intersectionOf` / `owl:unionOf` with
    /// one member (or none). OWL 2 needs two; one member is that member, an
    /// empty intersection owl:Thing and an empty union owl:Nothing.
    fn nary_ce(&self, mut ces: Vec<ClassExpression<A>>, intersection: bool) -> ClassExpression<A> {
        match ces.len() {
            0 => self.b.class(if intersection { VOWL::Thing } else { VOWL::Nothing }).into(),
            1 => ces.pop().unwrap(),
            _ if intersection => ClassExpression::ObjectIntersectionOf(ces),
            _ => ClassExpression::ObjectUnionOf(ces),
        }
    }

    /// KM patch: a triple that can only describe an anonymous individual
    /// (a class assertion on a blank node, or a non-vocabulary predicate).
    fn is_anonymous_individual_triple(t: &[Term<A>; 3]) -> bool {
        match t {
            [Term::BNode(_), Term::RDF(VRDF::Type), Term::Iri(_) | Term::BNode(_)] => true,
            [Term::BNode(_), Term::RDF(VRDF::Type), Term::OWL(VOWL::Thing | VOWL::NamedIndividual)] => true,
            [Term::BNode(_), Term::Iri(_), _] => true,
            _ => false,
        }
    }

    /// KM patch: the anonymous individual of blank node `x` (one per node).
    fn anonymous_individual(&self, x: &BNode<A>) -> AnonymousIndividual<A> {
        let raw: &str = x.0.borrow();
        if raw.starts_with("_:") {
            self.b.anon(raw)
        } else {
            self.b.anon(format!("_:{raw}"))
        }
    }

    /// KM patch: an IRI is a named individual, a blank node an anonymous one.
    fn term_individual(&self, t: &Term<A>) -> Individual<A> {
        match t {
            Term::BNode(x) => self.anonymous_individual(x).into(),
            Term::Iri(i) => NamedIndividual(i.clone()).into(),
            _ => unreachable!("term_individual on a non-individual term"),
        }
    }

    /// KM patch: a blank node not used as a class expression, property
    /// expression, data range or list (or not a blank node at all).
    fn is_plain_bnode(&self, t: &Term<A>) -> bool {
        match t {
            Term::BNode(x) => !self.class_expression.contains_key(x)
                && !self.object_property_expression.contains_key(x)
                && !self.data_range.contains_key(x)
                && !self.bnode_seq.contains_key(x),
            _ => true,
        }
    }

    /// KM patch: `pred` is declared (here or in the import closure) as an
    /// annotation property, or is a built-in annotation property.
    fn is_annotation_iri(&mut self, pred: &IRI<A>, ic: &[&O]) -> bool {
        is_annotation_builtin(pred.as_ref())
            || matches!(self.distinguish_declaration_kind(pred, ic), Some(NamedOWLEntityKind::AnnotationProperty))
    }

    fn axioms(&mut self, ic: &[&O]) -> Result<(), HornedError> {
        let mut single_bnodes = vec![];

        for (this_bnode, v) in std::mem::take(&mut self.bnode) {
            let axiom: Result<_, HornedError> = match v.as_slice() {
                [
                    [_, Term::OWL(VOWL::AssertionProperty), pr],          //:
                    [_, Term::OWL(VOWL::SourceIndividual), Term::Iri(i)], //:
                    [_, target_type, target],                             //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::NegativePropertyAssertion)], //:
                ] => match target_type {
                    Term::OWL(VOWL::TargetIndividual) => ok_some!(
                        NegativeObjectPropertyAssertion {
                            ope: self.retrieve_to_ope(pr)?,
                            from: i.into(),
                            to: self.convert_to_iri(target)?.into(),
                        }
                        .into()
                    ),
                    Term::OWL(VOWL::TargetValue) => ok_some!(
                        NegativeDataPropertyAssertion {
                            dp: self.convert_to_dp(pr)?,
                            from: i.into(),
                            to: self.convert_to_literal(target)?,
                        }
                        .into()
                    ),
                    _ => Err(HornedError::invalid_at(
                        "Unable to interpret negative property assertion",
                        v.position(),
                    )),
                },
                [
                    [_, Term::OWL(VOWL::Members), Term::BNode(bnodeid)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::AllDifferent)],
                ] => {
                    ok_some! {
                        DifferentIndividuals (
                            self.retrieve_to_ni_seq(bnodeid)?
                        ).into()
                    }
                }
                [
                    [_, Term::OWL(VOWL::DistinctMembers), Term::BNode(bnodeid)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::AllDifferent)],
                ] => {
                    ok_some! {
                        DifferentIndividuals (
                            self.retrieve_to_ni_seq(bnodeid)?
                        ).into()
                    }
                }
                // KM patch: owl:AllDisjointClasses (OWL 2 mapping, table 16);
                // the vocabulary has no variant for it, so it is an IRI term.
                [
                    [_, Term::OWL(VOWL::Members), Term::BNode(bnodeid)], //:
                    [_, Term::RDF(VRDF::Type), Term::Iri(kind)],
                ] if kind.as_ref() == "http://www.w3.org/2002/07/owl#AllDisjointClasses" => {
                    ok_some! {
                        DisjointClasses(self.retrieve_to_ce_seq(bnodeid)?).into()
                    }
                }
                // KM patch: owl:AllDisjointProperties, object or data properties.
                [
                    [_, Term::OWL(VOWL::Members), Term::BNode(bnodeid)], //:
                    [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::AllDisjointProperties)],
                ] => {
                    let terms = self.bnode_seq.get(bnodeid).cloned().unwrap_or_default();
                    let kinds: Option<Vec<PropertyExpression<A>>> = terms
                        .iter()
                        .map(|t| self.distinguish_retrieve_property_kind(t, ic))
                        .collect();
                    match kinds {
                        Some(ps) if ps.len() >= 2
                            && ps.iter().all(|p| matches!(p, PropertyExpression::ObjectPropertyExpression(_))) =>
                        {
                            self.bnode_seq.remove(bnodeid);
                            Ok(Some(DisjointObjectProperties(ps.into_iter().filter_map(|p| match p {
                                PropertyExpression::ObjectPropertyExpression(o) => Some(o),
                                _ => None,
                            }).collect()).into()))
                        }
                        Some(ps) if ps.len() >= 2
                            && ps.iter().all(|p| matches!(p, PropertyExpression::DataProperty(_))) =>
                        {
                            self.bnode_seq.remove(bnodeid);
                            Ok(Some(DisjointDataProperties(ps.into_iter().filter_map(|p| match p {
                                PropertyExpression::DataProperty(d) => Some(d),
                                _ => None,
                            }).collect()).into()))
                        }
                        _ => Ok(None),
                    }
                }
                _ => Ok(None),
            };

            match axiom? {
                Some(axiom) => self.merge(AnnotatedComponent {
                    component: axiom,
                    ann: BTreeSet::new(),
                }),
                _ => {
                    if v.len() == 1 {
                        single_bnodes.push(v[0].clone());
                    } else if v.iter().all(Self::is_anonymous_individual_triple) {
                        // KM patch: an anonymous individual described by
                        // several assertions; each is read on its own below.
                        single_bnodes.extend(v.iter().cloned());
                    } else {
                        self.bnode.insert(this_bnode, v);
                    }
                }
            }
        }

        for t in std::mem::take(&mut self.simple)
            .into_iter()
            .chain(single_bnodes.into_iter().map(|t| t.into()))
        {
            let axiom: Result<_, HornedError> = match t.triple() {
                [sub_tce, Term::RDFS(VRDFS::SubClassOf), sup_tce] => ok_some! {
                    SubClassOf {
                        sub: self.retrieve_to_ce(sub_tce)?,
                        sup: self.retrieve_to_ce(sup_tce)?,
                    }
                    .into()
                },
                // TODO: We need to check whether these
                // EquivalentClasses have any other EquivalentClasses
                // and add to that axiom
                [a, Term::OWL(VOWL::EquivalentClass), b] => match self.distinguish_term_kind(a, ic)
                {
                    Some(NamedOWLEntityKind::Class) => ok_some! {
                        EquivalentClasses(
                            vec![
                                self.retrieve_to_ce(a)?,
                                self.retrieve_to_ce(b)?,
                            ]).into()
                    },
                    Some(NamedOWLEntityKind::Datatype) => {
                        if let Term::Iri(iri) = a {
                            ok_some! {
                                DatatypeDefinition{
                                    kind: iri.clone().into(),
                                    range: self.retrieve_to_dr(b)?,
                                }.into()
                            }
                        } else {
                            Err(HornedError::invalid_at(
                                "Unexpected entity in equivalent datatype",
                                t.position(),
                            ))
                        }
                    }
                    _ => Err(HornedError::invalid_at(
                        format!(
                            "Unknown entity in equivalent class statement: {:?}",
                            t.triple()
                        ),
                        t.position(),
                    )),
                },
                // KM patch: a boolean or enumeration definition on a named
                // class, `:C owl:intersectionOf ( ... )` and the like (OWL 1
                // style, read by the OWL 2 mapping as EquivalentClasses; W3C
                // OWL 2 tests WebOnt-description-logic-*).
                [Term::Iri(c), Term::OWL(op @ (VOWL::IntersectionOf | VOWL::UnionOf | VOWL::OneOf | VOWL::ComplementOf)), arg]
                    if self.distinguish_term_kind(&Term::Iri(c.clone()), ic)
                        == Some(NamedOWLEntityKind::Class) =>
                {
                    let op = op.clone();
                    let c = c.clone();
                    let arg = arg.clone();
                    ok_some! {
                        {
                            let defined = match (&op, &arg) {
                                (VOWL::IntersectionOf, Term::BNode(seq)) =>
                                    { let ces = self.retrieve_to_ce_seq(seq)?; self.nary_ce(ces, true) },
                                (VOWL::UnionOf, Term::BNode(seq)) =>
                                    { let ces = self.retrieve_to_ce_seq(seq)?; self.nary_ce(ces, false) },
                                (VOWL::OneOf, Term::BNode(seq)) =>
                                    ClassExpression::ObjectOneOf(self.retrieve_to_ni_seq(seq)?),
                                (VOWL::ComplementOf, x) =>
                                    ClassExpression::ObjectComplementOf(Box::new(self.retrieve_to_ce(x)?)),
                                _ => None?,
                            };
                            EquivalentClasses(vec![Class(c).into(), defined]).into()
                        }
                    }
                }
                [class, Term::OWL(VOWL::HasKey), Term::BNode(bnodeid)] => {
                    ok_some! {
                        {
                            let vpe: Option<Vec<PropertyExpression<_>>> = self.bnode_seq
                                .remove(bnodeid)?
                                .into_iter()
                                .map(|pr| self.distinguish_retrieve_property_kind(&pr, ic))
                                .collect();

                            HasKey{
                                ce:self.retrieve_to_ce(class)?,
                                vpe: vpe?
                            }.into()
                        }
                    }
                }
                [
                    Term::Iri(iri),
                    Term::OWL(VOWL::DisjointUnionOf),
                    Term::BNode(bnodeid),
                ] => {
                    ok_some! {
                        DisjointUnion(
                            Class(iri.clone()),
                            self.retrieve_to_ce_seq(bnodeid)?
                        ).into()
                    }
                }
                [Term::Iri(p), Term::OWL(VOWL::InverseOf), Term::Iri(r)] => Ok(Some(
                    InverseObjectProperties(ObjectProperty(p.clone()), ObjectProperty(r.clone()))
                        .into(),
                )),
                [
                    pr,
                    Term::RDF(VRDF::Type),
                    Term::OWL(VOWL::TransitiveProperty),
                ] => {
                    ok_some! {
                        TransitiveObjectProperty(self.retrieve_to_ope(pr)?).into()
                    }
                }
                [pr, Term::RDF(VRDF::Type), Term::OWL(VOWL::FunctionalProperty)] //:
                   =>
                       match self.distinguish_retrieve_property_kind(pr, ic) {
                           Some(PropertyExpression::ObjectPropertyExpression(ope)) => {
                               Ok(Some(FunctionalObjectProperty(ope).into()))
                           },
                           Some(PropertyExpression::DataProperty(dp)) => {
                               Ok(Some(FunctionalDataProperty(dp).into()))
                           },
                           any => Self::error_or_none_on_annotation(any, t.position())
                       }
                [
                    pr,
                    Term::RDF(VRDF::Type),
                    Term::OWL(VOWL::AsymmetricProperty),
                ] => Ok(self
                    .retrieve_to_ope(pr)
                    .map(AsymmetricObjectProperty)
                    .map(Into::into)),
                [
                    pr,
                    Term::RDF(VRDF::Type),
                    Term::OWL(VOWL::SymmetricProperty),
                ] => Ok(self
                    .retrieve_to_ope(pr)
                    .map(SymmetricObjectProperty)
                    .map(Into::into)),
                [
                    pr,
                    Term::RDF(VRDF::Type),
                    Term::OWL(VOWL::ReflexiveProperty),
                ] => Ok(self
                    .retrieve_to_ope(pr)
                    .map(ReflexiveObjectProperty)
                    .map(Into::into)),
                [
                    pr,
                    Term::RDF(VRDF::Type),
                    Term::OWL(VOWL::IrreflexiveProperty),
                ] => Ok(self
                    .retrieve_to_ope(pr)
                    .map(IrreflexiveObjectProperty)
                    .map(Into::into)),
                [
                    pr,
                    Term::RDF(VRDF::Type),
                    Term::OWL(VOWL::InverseFunctionalProperty),
                ] => Ok(self
                    .retrieve_to_ope(pr)
                    .map(InverseFunctionalObjectProperty)
                    .map(Into::into)),
                [Term::Iri(sub), Term::RDF(VRDF::Type), cls] => ok_some! {
                    {
                        ClassAssertion {
                            ce: self.retrieve_to_ce(cls)?,
                            i: NamedIndividual(sub.clone()).into()
                        }.into()
                    }
                },
                [a, Term::OWL(VOWL::DisjointWith), b] => ok_some! {
                        DisjointClasses(vec![
                            self.retrieve_to_ce(a)?,
                            self.retrieve_to_ce(b)?,
                        ]).into()
                },
                [pr, Term::RDFS(VRDFS::SubPropertyOf), spr] => {
                    ok_some! {
                        match self.distinguish_retrieve_property_kind(spr, ic)? {
                            PropertyExpression::ObjectPropertyExpression(ope) =>
                                SubObjectPropertyOf {
                                    sup: ope,
                                    sub: self.retrieve_to_sope(pr)?,
                                }.into(),
                            PropertyExpression::DataProperty(dp) =>
                                SubDataPropertyOf {
                                    sup: dp,
                                    sub: self.convert_to_dp(pr)?
                                }.into(),
                            PropertyExpression::AnnotationProperty(ap) =>
                                SubAnnotationPropertyOf {
                                    sup: ap,
                                    sub: self.convert_to_ap(pr)?
                                }.into(),
                        }
                    }
                }
                [
                    Term::Iri(pr),
                    Term::OWL(VOWL::PropertyChainAxiom),
                    Term::BNode(id),
                ] => {
                    ok_some! {
                        SubObjectPropertyOf {
                            sub: SubObjectPropertyExpression::ObjectPropertyChain(
                                self.bnode_seq
                                    .remove(id)?
                                    .iter()
                                    .map(|t| self.retrieve_to_ope(t))
                                    .collect::<Option<Vec<_>>>()?
                            ),
                            sup: ObjectProperty(pr.clone()).into(),
                        }.into()
                    }
                }
                [pr, Term::RDFS(VRDFS::Domain), t] => {
                    ok_some! {
                        match self.distinguish_retrieve_property_kind(pr, ic)? {
                            PropertyExpression::ObjectPropertyExpression(ope) => ObjectPropertyDomain {
                                ope,
                                ce: self.retrieve_to_ce(t)?,
                            }
                            .into(),
                            PropertyExpression::DataProperty(dp) => DataPropertyDomain {
                                dp,
                                ce: self.retrieve_to_ce(t)?,
                            }
                            .into(),
                            PropertyExpression::AnnotationProperty(ap) => AnnotationPropertyDomain {
                                ap,
                                iri: self.convert_to_iri(t)?,
                            }
                            .into(),
                        }
                    }
                }
                [pr, Term::RDFS(VRDFS::Range), t] => ok_some! {
                    match self.distinguish_retrieve_property_kind(pr, ic)? {
                        PropertyExpression::ObjectPropertyExpression(ope) => ObjectPropertyRange {
                            ope,
                            ce: self.retrieve_to_ce(t)?,
                        }
                        .into(),
                        PropertyExpression::DataProperty(dp) => DataPropertyRange {
                            dp,
                            dr: self.retrieve_to_dr(t)?,
                        }
                        .into(),
                        PropertyExpression::AnnotationProperty(ap) => AnnotationPropertyRange {
                            ap,
                            iri: self.convert_to_iri(t)?,
                        }
                        .into(),
                    }
                },
                [r, Term::OWL(VOWL::PropertyDisjointWith), s] => {
                    match self.distinguish_retrieve_property_term_pair_kind(r, s, ic) {
                        Ok(Some((
                            PropertyExpression::ObjectPropertyExpression(r),
                            PropertyExpression::ObjectPropertyExpression(s),
                        ))) => Ok(Some(DisjointObjectProperties(vec![r, s]).into())),
                        Ok(Some((
                            PropertyExpression::DataProperty(r),
                            PropertyExpression::DataProperty(s),
                        ))) => Ok(Some(DisjointDataProperties(vec![r, s]).into())),
                        Ok(Some((
                            PropertyExpression::AnnotationProperty(r),
                            PropertyExpression::AnnotationProperty(s),
                        ))) => Err(HornedError::invalid(format!(
                            "Annotation properties cannot be disjoint: {:?}, {:?}",
                            r, s
                        ))),
                        Ok(None) => Err(HornedError::invalid(
                            "Cannot distinguish the types of {r} and {s}",
                        )),
                        Err(err) => Err(err),
                        _ => unreachable!("Unexpected error in disjoint property matching"),
                    }
                }
                [r, Term::OWL(VOWL::EquivalentProperty), s] => {
                    match self.distinguish_retrieve_property_term_pair_kind(r, s, ic) {
                        Ok(Some((
                            PropertyExpression::ObjectPropertyExpression(r),
                            PropertyExpression::ObjectPropertyExpression(s),
                        ))) => Ok(Some(EquivalentObjectProperties(vec![r, s]).into())),
                        Ok(Some((
                            PropertyExpression::DataProperty(r),
                            PropertyExpression::DataProperty(s),
                        ))) => Ok(Some(EquivalentDataProperties(vec![r, s]).into())),
                        Ok(Some((
                            PropertyExpression::AnnotationProperty(r),
                            PropertyExpression::AnnotationProperty(s),
                        ))) => Err(HornedError::invalid(format!(
                            "Annotation properties cannot be equivalent: {:?}, {:?}",
                            r, s
                        ))),
                        Ok(None) => Err(HornedError::invalid(
                            "Cannot distinguish the types of {r} and {s}",
                        )),
                        Err(err) => Err(err),
                        _ => unreachable!("Unexpected error in equivalent property matching"),
                    }
                }
                [Term::Iri(sub), Term::OWL(VOWL::SameAs), Term::Iri(obj)] => {
                    Ok(Some(SameIndividual(vec![sub.into(), obj.into()]).into()))
                }
                [Term::Iri(i), Term::OWL(VOWL::DifferentFrom), Term::Iri(j)] => {
                    Ok(Some(DifferentIndividuals(vec![i.into(), j.into()]).into()))
                }
                // KM patch: assertions on anonymous individuals (OWL 2
                // mapping, an individual may be a blank node; W3C OWL 2 tests
                // bnode2somevaluesfrom, WebOnt-description-logic-0xx).
                // KM patch: `_:x rdf:type owl:NamedIndividual` (an RL test
                // types an anonymous individual so): x is an individual.
                [Term::BNode(x), Term::RDF(VRDF::Type), Term::OWL(VOWL::NamedIndividual)] => {
                    let i = self.anonymous_individual(x);
                    Ok(Some(ClassAssertion { ce: self.b.class(VOWL::Thing).into(), i: i.into() }.into()))
                }
                [Term::BNode(x), Term::RDF(VRDF::Type), cls]
                    if !matches!(cls, Term::OWL(_) | Term::RDFS(_) | Term::RDF(_)) || matches!(cls, Term::OWL(VOWL::Thing) | Term::OWL(VOWL::Nothing)) =>
                {
                    let i = self.anonymous_individual(x);
                    ok_some! {
                        ClassAssertion { ce: self.retrieve_to_ce(cls)?, i: i.into() }.into()
                    }
                }
                [Term::BNode(x), Term::Iri(pred), t @ Term::Literal(_)] if !self.is_annotation_iri(pred, ic) => {
                    let i = self.anonymous_individual(x);
                    ok_some! {
                        DataPropertyAssertion { dp: pred.clone().into(), from: i.into(), to: self.convert_to_literal(t)? }.into()
                    }
                }
                [sub @ (Term::Iri(_) | Term::BNode(_)), Term::Iri(pred), obj @ (Term::Iri(_) | Term::BNode(_))]
                    if (matches!(sub, Term::BNode(_)) || matches!(obj, Term::BNode(_)))
                        && !self.is_annotation_iri(pred, ic)
                        && self.is_plain_bnode(sub) && self.is_plain_bnode(obj) =>
                {
                    let from = self.term_individual(sub);
                    let to = self.term_individual(obj);
                    Ok(Some(ObjectPropertyAssertion { ope: ObjectProperty(pred.clone()).into(), from, to }.into()))
                }
                [Term::Iri(sub), Term::Iri(pred), t @ Term::Literal(_)] => ok_some! {
                    DataPropertyAssertion {
                        dp: pred.clone().into(),
                        from: sub.into(),
                        to: self.convert_to_literal(t)?
                    }.into()
                },
                [Term::Iri(sub), Term::Iri(pred), Term::Iri(obj)] => Ok(Some(
                    ObjectPropertyAssertion {
                        ope: ObjectProperty(pred.clone()).into(),
                        from: sub.into(),
                        to: obj.into(),
                    }
                    .into(),
                )),
                _ => Ok(None),
            };

            match axiom? {
                Some(axiom) => {
                    let ann = self.ann_map.remove(t.triple()).unwrap_or_default();
                    self.merge(AnnotatedComponent {
                        component: axiom,
                        ann,
                    })
                }
                _ => self.simple.push(t),
            }
        }

        Ok(())
    }

    fn swrl(&mut self) -> Result<(), HornedError> {
        // identify variables first
        for t in std::mem::take(&mut self.simple) {
            match t.triple() {
                [Term::Iri(s), Term::RDF(VRDF::Type), Term::SWRL(VSWRL::Variable)] => {
                    self.variable.insert(s.clone(), Variable(s.clone()));
                }
                _ => {
                    self.simple.push(t);
                }
            }
        }

        // Next identify the atoms with a big pattern matcher over bnodes
        for (bnode, triple) in std::mem::take(&mut self.bnode) {
            let atom: Result<_, HornedError> = match triple.as_slice() {
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::ClassAtom)],
                    [_, Term::SWRL(VSWRL::Argument1), arg],
                    [_, Term::SWRL(VSWRL::ClassPredicate), pred],
                ] => {
                    ok_some! {
                        {
                            Atom::ClassAtom{
                                pred: self.retrieve_to_ce(pred)?,
                                arg: self.retrieve_to_iargument(arg)?
                            }
                        }
                    }
                }
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::DataRangeAtom)],
                    [_, Term::SWRL(VSWRL::Argument1), arg],
                    [_, Term::SWRL(VSWRL::DataRange), pred],
                ] => {
                    ok_some! {
                        {
                            Atom::DataRangeAtom{
                                pred: self.retrieve_to_dr(pred)?,
                                arg: self.retrieve_to_dargument(arg)?
                            }
                        }
                    }
                }
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::IndividualPropertyAtom)],
                    [_, Term::SWRL(VSWRL::Argument1), arg1],
                    [_, Term::SWRL(VSWRL::Argument2), arg2],
                    [_, Term::SWRL(VSWRL::PropertyPredicate), pred],
                ] => {
                    ok_some! {
                        Atom::ObjectPropertyAtom{
                            pred: self.retrieve_to_ope(pred)?,
                            args: (
                                self.retrieve_to_iargument(arg1)?,
                                self.retrieve_to_iargument(arg2)?,
                            )
                        }
                    }
                }
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::DatavaluedPropertyAtom)],
                    [_, Term::SWRL(VSWRL::Argument1), arg1],
                    [_, Term::SWRL(VSWRL::Argument2), arg2],
                    [_, Term::SWRL(VSWRL::PropertyPredicate), pred],
                ] => {
                    ok_some! {
                        Atom::DataPropertyAtom {
                            pred: self.convert_to_dp(pred)?,
                            args: (
                                self.retrieve_to_iargument(arg1)?,
                                self.retrieve_to_dargument(arg2)?,
                            )
                        }
                    }
                }
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::DifferentIndividualsAtom)],
                    [_, Term::SWRL(VSWRL::Argument1), arg1],
                    [_, Term::SWRL(VSWRL::Argument2), arg2],
                ] => {
                    ok_some! {
                        Atom::DifferentIndividualsAtom(
                            self.retrieve_to_iargument(arg1)?,
                            self.retrieve_to_iargument(arg2)?,
                        )
                    }
                }
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::SameIndividualAtom)],
                    [_, Term::SWRL(VSWRL::Argument1), arg1],
                    [_, Term::SWRL(VSWRL::Argument2), arg2],
                ] => {
                    ok_some! {
                        Atom::SameIndividualAtom(
                            self.retrieve_to_iargument(arg1)?,
                            self.retrieve_to_iargument(arg2)?,
                        )
                    }
                }
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::BuiltinAtom)],
                    [_, Term::SWRL(VSWRL::Arguments), Term::BNode(args)],
                    [_, Term::SWRL(VSWRL::Builtin), Term::Iri(iri)],
                ] => {
                    ok_some! {
                        Atom::BuiltInAtom{
                            pred: iri.clone(),
                            args: self.retrieve_to_dargument_seq(args)?
                        }
                    }
                }
                _ => Ok(None),
            };

            match atom? {
                Some(atom) => {
                    self.atom.insert(Term::BNode(bnode), atom);
                }
                _ => {
                    self.bnode.insert(bnode, triple);
                }
            }
        }

        // now identfy the rules using "imp" over the bnodes, we
        // should have everything else in place by then to build the
        // entire rule
        for (bnode, triple) in std::mem::take(&mut self.bnode) {
            let rule: Result<_, HornedError> = match triple.as_slice() {
                [
                    [_, Term::RDF(VRDF::Type), Term::SWRL(VSWRL::Imp)],
                    [_, Term::SWRL(VSWRL::Body), Term::BNode(body_bn)],
                    [_, Term::SWRL(VSWRL::Head), Term::BNode(head_bn)],
                ] => {
                    ok_some! {
                        Rule {
                            head: self.retrieve_to_atom_seq(head_bn)?,
                            body: self.retrieve_to_atom_seq(body_bn)?,
                        }
                    }
                }
                _ => Ok(None),
            };

            match rule? {
                Some(rule) => {
                    self.merge(rule);
                }
                _ => {
                    self.bnode.insert(bnode, triple);
                }
            }
        }

        Ok(())
    }

    fn is_reserved_non_annotation_iri(iri: &str) -> bool {
        !is_annotation_builtin(iri)
            && (iri.starts_with("http://www.w3.org/1999/02/22-rdf-syntax-ns#")
                || iri.starts_with("http://www.w3.org/2000/01/rdf-schema#")
                || iri.starts_with("http://www.w3.org/2002/07/owl#")
                || iri.starts_with("http://www.w3.org/2001/XMLSchema#"))
    }

    /// Collect IRIs that appear in unambiguous logical property positions
    /// (object/data property axioms or restrictions) even if undeclared, so
    /// ontology-header annotation fallback never swallows a logical assertion.
    fn collect_logical_property_iris(&self) -> BTreeSet<IRI<A>> {
        let mut props = BTreeSet::new();
        let mut observe = |triple: &[Term<A>; 3]| match triple {
            [
                Term::Iri(p),
                Term::RDF(VRDF::Type),
                Term::OWL(
                    VOWL::FunctionalProperty
                    | VOWL::TransitiveProperty
                    | VOWL::SymmetricProperty
                    | VOWL::AsymmetricProperty
                    | VOWL::ReflexiveProperty
                    | VOWL::IrreflexiveProperty
                    | VOWL::InverseFunctionalProperty,
                ),
            ] => {
                props.insert(p.clone());
            }
            [Term::Iri(p), Term::OWL(VOWL::InverseOf | VOWL::PropertyChainAxiom), _] => {
                props.insert(p.clone());
            }
            [_, Term::OWL(VOWL::InverseOf | VOWL::OnProperty | VOWL::AssertionProperty), Term::Iri(p)] => {
                props.insert(p.clone());
            }
            [Term::Iri(p), Term::OWL(VOWL::PropertyDisjointWith | VOWL::EquivalentProperty), Term::Iri(q)] => {
                props.insert(p.clone());
                props.insert(q.clone());
            }
            _ => {}
        };
        for t in &self.simple {
            observe(t.triple());
        }
        for v in self.bnode.values() {
            for t in v.as_slice() {
                observe(t);
            }
        }
        props
    }

    fn is_ontology_annotation_triple(
        &self,
        triple: &[Term<A>; 3],
        logical_props: &BTreeSet<IRI<A>>,
    ) -> bool {
        let valid_value = matches!(
            &triple[2],
            Term::Literal(_) | Term::Iri(_) | Term::BNode(_)
        );
        if !valid_value {
            return false;
        }
        match &triple[1] {
            Term::RDFS(rdfs) => rdfs.is_builtin(),
            Term::OWL(VOWL::VersionIRI) => matches!(&triple[2], Term::Literal(_)),
            Term::OWL(owl) => is_annotation_builtin(owl.as_ref()),
            Term::Iri(ap) => {
                if is_annotation_builtin(ap.as_ref()) {
                    return true;
                }
                let decl = <O as AsRef<DeclarationMappedIndex<A, AA>>>::as_ref(&self.o);
                if decl.is_annotation_property(ap) {
                    return true;
                }
                if decl.is_declaration_kind(ap, NamedOWLEntityKind::ObjectProperty)
                    || decl.is_declaration_kind(ap, NamedOWLEntityKind::DataProperty)
                    || logical_props.contains(ap)
                    || Self::is_reserved_non_annotation_iri(ap.as_ref())
                {
                    return false;
                }
                // Undeclared non-reserved user predicate on an ontology node
                // (common in OWL API / Protégé ontology headers like dc:title).
                true
            }
            _ => false,
        }
    }

    fn simple_annotations(&mut self, parse_all: bool) -> Result<(), HornedError> {
        let logical_props = if !self.ontology_iris.is_empty() || !self.ontology_bnodes.is_empty() {
            self.collect_logical_property_iris()
        } else {
            BTreeSet::new()
        };
        for t in std::mem::take(&mut self.simple) {
            let firi =
                |s: &mut OntologyParser<_, _, _>, t, iri: &IRI<_>| -> Result<(), HornedError> {
                    let ann = s.ann_map.remove(t).unwrap_or_default();
                    s.merge(AnnotatedComponent {
                        component: AnnotationAssertion {
                            subject: iri.into(),
                            ann: s.annotation(t)?,
                        }
                        .into(),
                        ann,
                    });
                    Ok(())
                };

            match t.triple() {
                // OWL 2 RDF Mapping Table 4: triples whose subject is an
                // ontology IRI are ontology annotations ONLY when the predicate
                // is an annotation property (built-in, declared, or an
                // undeclared non-reserved user IRI not used as a logical
                // property). Logical triples (rdf:type, rdfs:subClassOf,
                // declared DataProperty/ObjectProperty assertions, etc.) remain
                // in `self.simple` for `axioms()` as punned class/individual
                // axioms, uniformly across all ontology nodes in any order.
                [Term::Iri(iri), _, _]
                    if self.ontology_iris.contains(iri)
                        && self.is_ontology_annotation_triple(t.triple(), &logical_props) =>
                {
                    let ann = self.ann_map.remove(t.triple()).unwrap_or_default();
                    self.merge(AnnotatedComponent {
                        component: OntologyAnnotation(self.annotation(t.triple())?).into(),
                        ann,
                    });
                }
                [Term::Iri(iri), Term::RDFS(rdfs), _] if rdfs.is_builtin() => {
                    firi(self, t.triple(), iri)?
                }
                [Term::Iri(iri), Term::Iri(ap), _]
                    if parse_all
                        || <O as AsRef<DeclarationMappedIndex<A, AA>>>::as_ref(&self.o)
                            .is_annotation_property(ap)
                        || is_annotation_builtin(ap.as_ref()) =>
                {
                    firi(self, t.triple(), iri)?
                }
                _ => {
                    self.simple.push(t);
                }
            }
        }
        for (k, v) in std::mem::take(&mut self.bnode) {
            if self.ontology_bnodes.contains(&k) {
                let mut rest = Vec::new();
                for triple in v.0 {
                    if self.is_ontology_annotation_triple(&triple, &logical_props) {
                        let ann = self.ann_map.remove(&triple).unwrap_or_default();
                        self.merge(AnnotatedComponent {
                            component: OntologyAnnotation(self.annotation(&triple)?).into(),
                            ann,
                        });
                    } else {
                        rest.push(triple);
                    }
                }
                if !rest.is_empty() {
                    self.bnode.insert(k, VPosTriple(rest, v.1));
                }
                continue;
            }
            let fbnode =
                |s: &mut OntologyParser<_, _, _>, t, ind_bn: &BNode<A>| -> Result<_, HornedError> {
                    let ann = s.ann_map.remove(t).unwrap_or_default();
                    let ind: AnonymousIndividual<A> = s.anonymous_individual(ind_bn);
                    s.merge(AnnotatedComponent {
                        component: AnnotationAssertion {
                            subject: ind.into(),
                            ann: s.annotation(t)?,
                        }
                        .into(),
                        ann,
                    });
                    Ok(())
                };

            match v.as_slice() {
                [triple @ [Term::BNode(ind), Term::RDFS(rdfs), _]] if rdfs.is_builtin() => {
                    fbnode(self, triple, ind)?
                }
                [triple @ [Term::BNode(ind), Term::Iri(ap), _]]
                    if parse_all
                        || <O as AsRef<DeclarationMappedIndex<A, AA>>>::as_ref(&self.o)
                            .is_annotation_property(ap)
                        || is_annotation_builtin(ap) =>
                {
                    fbnode(self, triple, ind)?
                }
                _ => {
                    self.bnode.insert(k, v);
                }
            }
        }

        Ok(())
    }

    /// Parse all imports and add to the Ontology.
    /// Return an error is we are in the wrong state
    pub fn parse_imports(&mut self) -> Result<Vec<IRI<A>>, HornedError> {
        match self.state {
            OntologyParserState::New => {
                let triple = Self::owl1_compat(std::mem::take(&mut self.triple));
                Self::group_triples(triple, &mut self.simple, &mut self.bnode);

                // sort the triples, so that I can get a dependable order
                for (_, vec) in self.bnode.iter_mut() {
                    vec.sort();
                }

                self.stitch_seqs();

                // Table 10
                self.axiom_annotations()?;
                let v = self.resolve_imports();
                self.state = OntologyParserState::Imports;

                Ok(v)
            }
            _ => todo!(),
        }
    }

    /// Parse all declarations and add to the ontology.
    /// HornedError if we are not in the right state
    pub fn parse_declarations(&mut self) -> Result<(), HornedError> {
        match self.state {
            OntologyParserState::New => {
                self.parse_imports().and_then(|_| self.parse_declarations())
            }
            OntologyParserState::Imports => {
                self.backward_compat();

                // for t in bnode.values() {
                //     match t.as_slice()[0] {
                //         [BNode(s), RDF(VRDF::First), ob] => {
                //             //let v = vec![];
                //             // So, we have captured first (value of which is ob)
                //             // Rest of the sequence could be either in
                //             // bnode_seq or in bnode -- confusing
                //             //bnode_seq.insert(s.clone(), self.seq())
                //         }
                //     }
                // }

                // Then handle SEQ this should give HashMap<BNodeID,
                // Vec<[SpTerm]> where the BNodeID is the first node of the
                // seq, and the SpTerms are the next in order. This will
                // require multiple passes through the triples (This is Table
                // 3 in the structural Specification)

                // At this point we should have everything we need to be able
                // to make all the entities that we need, already grouped into
                // a place we can access it.

                // Now we work through the tables in the RDF serialization

                // Table 4: headers. To do this fully requires imports also,
                // but we need to fudge this a little. We need to be to able
                // to read an ontology just for declarations. At the moment, I
                // don't know how to get to another set of triples for these
                // -- we will need some kind of factory.
                self.headers();

                // Can we pull out annotations at this point and handle them
                // as we do in reader2? Transform them into a triple which we
                // handle normally, then bung the annotation on later?

                // Table 5: Backward compatibility -- skip this for now (maybe
                // for ever)

                // Table 6: Don't understand this

                // Table 7: Declarations (this should be simple, if we have a
                // generic solution for handling annotations, there is no
                // handling of bnodes).
                self.declarations();
                self.state = OntologyParserState::Declarations;
                Ok(())
            }
            _ => {
                todo!();
            }
        }
    }

    /// Complete the parse of the ontology.
    ///
    /// ic is a Vec of references to the import closure. These RDF
    /// ontologies do not need to be completely parsed, but will be
    /// relied on to resolve declarations.
    pub fn finish_parse(&mut self, ic: &[&O]) -> Result<(), HornedError> {
        // Table 10
        self.simple_annotations(false)?;

        self.data_ranges()?;

        // Table 8:
        self.object_property_expressions();

        // Table 13: Parsing of Class Expressions
        self.class_expressions(ic)?;

        // Table 16: Axioms without annotations
        self.axioms(ic)?;

        // SWRL rules
        self.swrl()?;

        if self.config.rdf.lax {
            self.simple_annotations(true)?;
        }
        self.state = OntologyParserState::Parse;
        Ok(())
    }

    /// Parse an Ontology or return an Error if this fails.
    pub fn parse(mut self) -> Result<(O, IncompleteParse<A>), HornedError> {
        match self.state {
            OntologyParserState::New => {
                // Ditch the vec that this might return as we don't
                // need it!
                self.parse_imports().and(Ok(()))?;
                self.parse()
            }
            OntologyParserState::Imports => {
                self.parse_declarations()?;
                self.parse()
            }
            OntologyParserState::Declarations => {
                self.finish_parse(vec![].as_slice())?;
                self.parse()
            }
            OntologyParserState::Parse => Ok(self.as_ontology_and_incomplete()),
        }
    }

    /// Return a reference to the Ontology
    ///
    /// The ontology will be incomplete or even empty if the parse has not been completed.
    /// See `parse` to ensure that this has happened.
    pub fn ontology_ref(&self) -> &O {
        &self.o
    }

    /// Return a mutable reference to the Ontology
    ///
    /// The ontology will be incomplete or even empty if the parse has not been completed.
    /// See `parse` to ensure that this has happened.
    pub fn mut_ontology_ref(&mut self) -> &mut O {
        &mut self.o
    }

    /// Consume the parser and return an Ontology.
    ///
    /// The ontology will be incomplete or even empty if the parse has not been completed.
    /// See `parse` to ensure that this has happened.
    pub fn as_ontology(self) -> O {
        self.o
    }

    /// Consume the parser and return an Ontology and any data
    /// structures that have not been fully parsed
    ///
    /// The ontology will be incomplete or even empty if the parse has not been completed.
    /// See `parse` to ensure that this has happened.
    pub fn as_ontology_and_incomplete(mut self) -> (O, IncompleteParse<A>) {
        // Regroup so that they print out nicer
        let mut simple = vec![];

        Self::group_triples(
            std::mem::take(&mut self.simple),
            &mut simple,
            &mut self.bnode,
        );

        // KM patch: a reified annotation (`owl:Annotation`, an annotation of
        // an annotation) or axiom annotation (`owl:Axiom`) left unmapped is
        // non-logical; the annotated axiom itself has its own triple.
        self.bnode.retain(|_, v| {
            !v.iter().any(|t| {
                matches!(t, [_, Term::RDF(VRDF::Type), Term::OWL(VOWL::Axiom)])
                    || matches!(t, [_, Term::RDF(VRDF::Type), Term::Iri(k)]
                        if k.as_ref() == "http://www.w3.org/2002/07/owl#Annotation")
            })
        });
        // KM patch: a blank-node class expression that nothing refers to (an
        // OWL 1 `<owl:Class><owl:intersectionOf ...>` on its own, W3C test
        // WebOnt-I5.26-001) states nothing. An axiom that failed to map keeps
        // its own triples, so dropping unreferenced expressions hides nothing.
        let _used = std::mem::take(&mut self.used_class_expression);
        let used_ope = std::mem::take(&mut self.used_object_property_expression);
        let used_dr = std::mem::take(&mut self.used_data_range);
        let referenced: BTreeSet<BNode<A>> = simple
            .iter()
            .flat_map(|t| t.0.iter())
            .chain(self.bnode.values().flat_map(|v| v.iter().flat_map(|t| t.iter())))
            .chain(self.bnode_seq.values().flatten())
            .filter_map(|term| match term {
                Term::BNode(b) => Some(b.clone()),
                _ => None,
            })
            .collect();
        let class_expression: Vec<_> = self
            .class_expression
            .into_iter()
            .filter(|(k, _)| referenced.contains(k))
            .map(|(_, v)| v)
            .collect();
        let bnode: Vec<_> = self.bnode.into_values().collect();
        let bnode_seq: Vec<_> = self.bnode_seq.into_values().collect();
        let object_property_expression: Vec<_> = self
            .object_property_expression
            .into_iter()
            .filter(|(k, _)| !used_ope.contains(k) || referenced.contains(k))
            .map(|(_, v)| v)
            .collect();
        let data_range = self
            .data_range
            .into_iter()
            .filter(|(k, _)| !used_dr.contains(k) || referenced.contains(k))
            .map(|(_, v)| v)
            .collect();

        (
            self.o,
            IncompleteParse {
                simple,
                bnode,
                bnode_seq,
                class_expression,
                object_property_expression,
                data_range,
                ann_map: self.ann_map,
                atom: self.atom,
            },
        )
    }
}

pub fn parser_with_build<'b, A: ForIRI, AA: ForIndex<A>, O: RDFOntology<A, AA>, R: BufRead>(
    bufread: &mut R,
    build: &'b Build<A>,
    config: ParserConfiguration,
) -> OntologyParser<'b, A, AA, O> {
    OntologyParser::from_bufread(build, bufread, config)
}

pub fn read_with_build<A: ForIRI, AA: ForIndex<A>, R: BufRead>(
    bufread: &mut R,
    build: &Build<A>,
    config: ParserConfiguration,
) -> Result<(ConcreteRDFOntology<A, AA>, IncompleteParse<A>), HornedError> {
    OntologyParser::try_from_bufread(build, bufread, config)?.parse()
}

pub fn read<R: BufRead>(
    bufread: &mut R,
    config: ParserConfiguration,
) -> Result<
    (
        ConcreteRDFOntology<RcStr, RcAnnotatedComponent>,
        IncompleteParse<RcStr>,
    ),
    HornedError,
> {
    let b = Build::new_rc();
    read_with_build(bufread, &b, config)
}

#[cfg(test)]
mod test {
    use super::*;

    use std::path::PathBuf;
    use std::rc::Rc;

    use crate::normalize::normalize;
    use crate::ontology::component_mapped::RcComponentMappedOntology;
    use pretty_assertions::assert_eq;
    use test_generator::test_resources;

    fn read_ok<R: BufRead>(
        bufread: &mut R,
    ) -> ConcreteRDFOntology<RcStr, Rc<AnnotatedComponent<RcStr>>> {
        let r = read(bufread, Default::default());

        if let Err(e) = r {
            panic!("Expected ontology, get failure: {e:?}",);
        }

        let (ont, incomp) = r.unwrap();
        dbg!(&ont, &incomp);
        assert!(incomp.is_complete());
        ont
    }

    fn compare(test: &str) {
        let dot = test.rfind('.').unwrap();
        let slash = test.rfind('/').unwrap();
        let stem = &test[(slash + 1)..dot];

        compare_two(stem, stem);
    }

    fn compare_two(testrdf: &str, testowl: &str) {
        let dir_path_buf = PathBuf::from(file!());
        let dir = dir_path_buf.parent().unwrap().to_string_lossy();

        compare_str(
            &slurp::read_all_to_string(format!("{dir}/../../ont/owl-rdf/{testrdf}.owl")).unwrap(),
            &slurp::read_all_to_string(format!("{dir}/../../ont/owl-xml/{testowl}.owx")).unwrap(),
        );
    }

    fn slurp_rdfont(testrdf: &str) -> std::string::String {
        let dir_path_buf = PathBuf::from(file!());
        let dir = dir_path_buf.parent().unwrap().to_string_lossy();

        slurp::read_all_to_string(format!("{dir}/../../ont/owl-rdf/{testrdf}.owl")).unwrap()
    }

    fn compare_str(rdfread: &str, xmlread: &str) {
        let rdfont: SetOntology<_> = read_ok(&mut rdfread.as_bytes()).into();
        let xmlont: SetOntology<_> = crate::io::owx::reader::test::read_ok(&mut xmlread.as_bytes())
            .0
            .into();

        let rdfont = normalize(rdfont.into_iter().collect());
        let xmlont = normalize(xmlont.into_iter().collect());
        dbg!(&xmlont);
        dbg!(&rdfont);
        assert_eq!(rdfont, xmlont);
    }

    // #[test]
    // fn read_iri() {
    //     let dir_path_buf = PathBuf::from(file!());
    //     let dir = dir_path_buf.parent().unwrap()
    //         .parent().unwrap()
    //         .parent().unwrap();
    //     let cdir = dir.canonicalize().unwrap();
    //     let b = Build::new();
    //     let i:IRI = b.iri(
    //         format!("file://{}/ont/owl-rdf/and.owl", cdir.to_string_lossy())
    //     );

    //     let op = OntologyParser::from_doc_iri(&b, &i);
    //     let _o = op.parse().unwrap();
    //     assert!(true);
    // }

    #[test_resources("src/ont/owl-rdf/*.owl")]
    fn compare_to_xml(resource: &str) {
        compare(resource)
    }

    #[test_resources("src/ont/owl-rdf/ambiguous/*.owl")]
    fn test_read_ok(resource: &str) {
        let resource = &slurp::read_all_to_string(resource).unwrap();

        read_ok(&mut resource.as_bytes());
    }

    #[test]
    fn one_some_reversed() {
        compare_two("manual/one-some-reversed-triples", "some");
    }

    #[test]
    fn one_some_property_filler_reversed() {
        compare_two("manual/one-some-property-filler-reversed", "some");
    }

    #[test]
    fn broken_ontology_annotation() {
        // Some verisons of the OWL API do not include an
        // AnnotationProperty declaration. We should make this work.
        let ont: SetOntology<_> =
            read_ok(&mut slurp_rdfont("manual/broken-ontology-annotation").as_bytes()).into();
        let ont: ComponentMappedOntology<_, RcAnnotatedComponent> = ont.into();
        assert_eq!(ont.i().ontology_annotation().count(), 1);
        assert_eq!(ont.i().declare_annotation_property().count(), 0);
    }

    #[test]
    fn non_deterministic_rdf_parse() {
        //    https://github.com/phillord/horned-owl/issues/123
        let mut vont: Vec<SetOntology<_>> = vec![];
        for _ in 0..10 {
            vont.push(read_ok(&mut slurp_rdfont("manual/oeo-snippet").as_bytes()).into());
        }

        let first = &vont[0];
        assert!(vont.iter().all(|ont| ont == first));
    }

    #[test]
    fn punning_in_ec() {
        //    https://github.com/phillord/horned-owl/issues/124
        //    https://github.com/phillord/horned-owl/issues/129

        let _ont: SetOntology<_> =
            read_ok(&mut slurp_rdfont("manual/ec_short_124_129").as_bytes()).into();
    }

    #[test]
    fn import_with_partial_parse() {
        let b = Build::new_rc();
        let mut p: OntologyParser<_, Rc<AnnotatedComponent<RcStr>>, ConcreteRDFOntology<_, _>> =
            parser_with_build(
                &mut slurp_rdfont("import").as_bytes(),
                &b,
                Default::default(),
            );
        p.parse_imports().unwrap();

        let rdfont = p.as_ontology();
        let so: SetOntology<_> = rdfont.into();
        let amont: RcComponentMappedOntology = so.into();
        assert_eq!(amont.i().import().count(), 1);
    }

    #[test]
    fn declaration_with_partial_parse() {
        let b = Build::new_rc();

        let mut p: OntologyParser<_, Rc<AnnotatedComponent<RcStr>>, ConcreteRDFOntology<_, _>> =
            parser_with_build(
                &mut slurp_rdfont("class").as_bytes(),
                &b,
                Default::default(),
            );
        let _ = p.parse_declarations();

        let rdfont = p.as_ontology();
        let so: SetOntology<_> = rdfont.into();
        let amont: RcComponentMappedOntology = so.into();
        assert_eq!(amont.i().declare_class().count(), 1);
    }

    #[test]
    fn import_property_in_bits() -> Result<(), HornedError> {
        let b = Build::new_rc();
        let p: OntologyParser<_, Rc<AnnotatedComponent<RcStr>>, ConcreteRDFOntology<_, _>> =
            parser_with_build(
                &mut slurp_rdfont("withimport/other-property").as_bytes(),
                &b,
                Default::default(),
            );
        let (family_other, incomplete) = p.parse()?;
        assert!(incomplete.is_complete());

        let mut p = parser_with_build(
            &mut slurp_rdfont("withimport/import-property").as_bytes(),
            &b,
            Default::default(),
        );
        p.parse_imports()?;
        p.parse_declarations()?;
        p.finish_parse(vec![&family_other].as_slice())?;

        let (_rdfont, incomplete) = p.as_ontology_and_incomplete();
        assert!(incomplete.is_complete());
        Ok(())
    }

    #[test]
    fn annotation_with_anonymous() {
        let s = slurp_rdfont("ambiguous/annotation-with-anonymous");
        let ont: ComponentMappedOntology<_, _> = read_ok(&mut s.as_bytes()).into();

        // We cannot do the usual "compare" because the anonymous
        // individuals break a direct comparision
        assert_eq!(ont.i().annotation_assertion().count(), 1);

        let _aa = ont.i().annotation_assertion().next();
    }

    #[test]
    fn error_on_some_broken() {
        // Check error handling on (some a c) where a is an annotation property
        let err = read(
            &mut slurp_rdfont("manual/some-broken").as_bytes(),
            Default::default(),
        )
        .unwrap_err();

        assert!(matches! {err, HornedError::ValidityError(_,_)})
    }

    fn read_from_format<R: BufRead>(
        bufread: &mut R,
        config: ParserConfiguration,
        format: oxrdfio::RdfFormat,
    ) {
        let (ont, incomp): (ConcreteRDFOntology<RcStr, Rc<AnnotatedComponent<RcStr>>>, _) =
            OntologyParser::from_bufread_with_format(&Build::new_rc(), bufread, config, format)
                .parse()
                .unwrap();

        dbg!(ont, incomp);
    }

    #[test]
    fn test_ttl() {
        let ont = r#"@prefix : <http://www.example.com/iri#> .
@prefix o: <http://www.example.com/iri#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix xml: <http://www.w3.org/XML/1998/namespace> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@base <http://www.example.com/iri> .

<http://www.example.com/iri> rdf:type owl:Ontology ;
                              owl:versionIRI <http://www.example.com/viri> .

#################################################################
#    Classes
#################################################################

###  http://www.example.com/iri#C
o:C rdf:type owl:Class .
"#;

        read_from_format(
            &mut ont.as_bytes(),
            Default::default(),
            oxrdfio::RdfFormat::Turtle,
        );

        assert!(true);
    }

    #[test]
    fn test_jsonld() {
        let ont = r#"[
  {
    "@id": "http://www.example.com/iri",
    "@type": [
      "http://www.w3.org/2002/07/owl#Ontology"
    ],
    "http://www.w3.org/2002/07/owl#versionIRI": [
      {
        "@id": "http://www.example.com/viri"
      }
    ]
  },
  {
    "@id": "http://www.example.com/iri#C",
    "@type": [
      "http://www.w3.org/2002/07/owl#Class"
    ]
  },
  {
    "@id": "http://www.example.com/viri"
  },
  {
    "@id": "http://www.w3.org/2002/07/owl#Class"
  },
  {
    "@id": "http://www.w3.org/2002/07/owl#Ontology"
  }
]"#;
        read_from_format(
            &mut ont.as_bytes(),
            Default::default(),
            oxrdfio::RdfFormat::JsonLd {
                profile: oxrdfio::JsonLdProfileSet::empty(),
            },
        );
    }

    // #[test]
    // fn import_property() {
    //     compare("import-property")
    // }

    // #[test]
    // fn family_import() -> Result<(),HornedError>{
    //     let b = Build::new();
    //     let p = parser_with_build(&mut slurp_rdfont("family-other").as_bytes(), &b);
    //     let (family_other, incomplete) = p.parse()?;
    //     assert!(incomplete.is_complete());

    //     let mut p = parser_with_build(&mut slurp_rdfont("family").as_bytes(), &b);
    //     p.parse_imports()?;
    //     p.parse_declarations()?;
    //     p.finish_parse(vec![&family_other])?;

    //     let (_rdfont, incomplete) = p.as_ontology_and_incomplete()?;

    //     assert!(incomplete.is_complete());
    //     Ok(())
    // }

    // #[test]
    // fn family() {
    //     compare("family");
    // }
}
