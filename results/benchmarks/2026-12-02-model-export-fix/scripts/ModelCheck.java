// Independent check of a KM model export (km-model-v1 JSON lines) against an ontology.
//   java -cp tools.jar:classes ModelCheck ONTOLOGY EXPORT.jsonl [hermit|openllet|none]
// 1. Reads the export as a finite interpretation (elements, classes, edges, individuals)
//    and evaluates every logical axiom of the ontology (OWL API objects) on it.
// 2. Optionally loads the ontology plus the export's diagram (positive and negative class
//    assertions over the signature, role assertions, negative role assertions when small,
//    all elements different) into HermiT or Openllet and asks for consistency.
// Prints one line: MODEL | NOT-A-MODEL <axiom> | CANNOT <reason>, then the reasoner verdict.
import java.io.*;
import java.nio.file.*;
import java.util.*;
import com.fasterxml.jackson.databind.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

public class ModelCheck {
    static int n;
    static List<Set<String>> labels = new ArrayList<>();
    static Map<String, Set<Long>> edges = new HashMap<>(); // role iri -> encoded (u*N+v)
    static Map<String, Integer> ind = new HashMap<>();
    static final long N = 1L << 31;

    static boolean edge(OWLObjectPropertyExpression p, int u, int v) {
        if (p.isOWLTopObjectProperty()) return true;
        if (p.isOWLBottomObjectProperty()) return false;
        if (p instanceof OWLObjectInverseOf) return edge(((OWLObjectInverseOf) p).getInverse(), v, u);
        Set<Long> s = edges.get(p.asOWLObjectProperty().getIRI().toString());
        return s != null && s.contains(u * N + v);
    }

    static int elemOf(OWLIndividual i) {
        String k = i.isNamed() ? i.asOWLNamedIndividual().getIRI().toString() : i.toStringID();
        Integer e = ind.get(k);
        if (e == null) throw new IllegalStateException("individual not interpreted: " + k);
        return e;
    }

    static boolean holds(OWLClassExpression c, int u) {
        if (c.isOWLThing()) return true;
        if (c.isOWLNothing()) return false;
        if (c instanceof OWLClass) return labels.get(u).contains(((OWLClass) c).getIRI().toString());
        if (c instanceof OWLObjectIntersectionOf) {
            for (OWLClassExpression d : ((OWLObjectIntersectionOf) c).getOperandsAsList()) if (!holds(d, u)) return false;
            return true;
        }
        if (c instanceof OWLObjectUnionOf) {
            for (OWLClassExpression d : ((OWLObjectUnionOf) c).getOperandsAsList()) if (holds(d, u)) return true;
            return false;
        }
        if (c instanceof OWLObjectComplementOf) return !holds(((OWLObjectComplementOf) c).getOperand(), u);
        if (c instanceof OWLObjectOneOf) {
            for (OWLIndividual i : ((OWLObjectOneOf) c).getOperandsAsList()) if (elemOf(i) == u) return true;
            return false;
        }
        if (c instanceof OWLObjectHasSelf) return edge(((OWLObjectHasSelf) c).getProperty(), u, u);
        if (c instanceof OWLObjectHasValue) {
            OWLObjectHasValue h = (OWLObjectHasValue) c;
            return edge(h.getProperty(), u, elemOf(h.getFiller()));
        }
        if (c instanceof OWLObjectSomeValuesFrom) {
            OWLObjectSomeValuesFrom s = (OWLObjectSomeValuesFrom) c;
            for (int v = 0; v < n; v++) if (edge(s.getProperty(), u, v) && holds(s.getFiller(), v)) return true;
            return false;
        }
        if (c instanceof OWLObjectAllValuesFrom) {
            OWLObjectAllValuesFrom s = (OWLObjectAllValuesFrom) c;
            for (int v = 0; v < n; v++) if (edge(s.getProperty(), u, v) && !holds(s.getFiller(), v)) return false;
            return true;
        }
        if (c instanceof OWLObjectCardinalityRestriction) {
            OWLObjectCardinalityRestriction r = (OWLObjectCardinalityRestriction) c;
            int k = 0;
            for (int v = 0; v < n; v++) if (edge(r.getProperty(), u, v) && holds(r.getFiller(), v)) k++;
            if (c instanceof OWLObjectMinCardinality) return k >= r.getCardinality();
            if (c instanceof OWLObjectMaxCardinality) return k <= r.getCardinality();
            return k == r.getCardinality();
        }
        throw new UnsupportedOperationException("class expression " + c.getClassExpressionType());
    }

    static boolean all(OWLClassExpression c) {
        for (int u = 0; u < n; u++) if (!holds(c, u)) return false;
        return true;
    }

    static boolean chain(List<OWLObjectPropertyExpression> ch, int u, int v) {
        Set<Integer> cur = Collections.singleton(u);
        for (OWLObjectPropertyExpression p : ch) {
            Set<Integer> nx = new HashSet<>();
            for (int x : cur) for (int y = 0; y < n; y++) if (edge(p, x, y)) nx.add(y);
            cur = nx;
        }
        return cur.contains(v);
    }

    static boolean checkAxiom(OWLAxiom ax, OWLDataFactory df) {
        if (ax instanceof OWLSubClassOfAxiom) {
            OWLSubClassOfAxiom a = (OWLSubClassOfAxiom) ax;
            for (int u = 0; u < n; u++) if (holds(a.getSubClass(), u) && !holds(a.getSuperClass(), u)) return false;
            return true;
        }
        if (ax instanceof OWLEquivalentClassesAxiom || ax instanceof OWLDisjointClassesAxiom || ax instanceof OWLDisjointUnionAxiom) {
            Collection<OWLSubClassOfAxiom> subs = ax instanceof OWLEquivalentClassesAxiom ? ((OWLEquivalentClassesAxiom) ax).asOWLSubClassOfAxioms()
                : ax instanceof OWLDisjointClassesAxiom ? ((OWLDisjointClassesAxiom) ax).asOWLSubClassOfAxioms() : null;
            if (ax instanceof OWLDisjointUnionAxiom) {
                OWLDisjointUnionAxiom d = (OWLDisjointUnionAxiom) ax;
                return checkAxiom(d.getOWLEquivalentClassesAxiom(), df) && checkAxiom(d.getOWLDisjointClassesAxiom(), df);
            }
            for (OWLSubClassOfAxiom s : subs) if (!checkAxiom(s, df)) return false;
            return true;
        }
        if (ax instanceof OWLSubClassOfAxiomShortCut) return checkAxiom(((OWLSubClassOfAxiomShortCut) ax).asOWLSubClassOfAxiom(), df);
        if (ax instanceof OWLSubObjectPropertyOfAxiom) {
            OWLSubObjectPropertyOfAxiom a = (OWLSubObjectPropertyOfAxiom) ax;
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++)
                if (edge(a.getSubProperty(), u, v) && !edge(a.getSuperProperty(), u, v)) return false;
            return true;
        }
        if (ax instanceof OWLSubPropertyChainOfAxiom) {
            OWLSubPropertyChainOfAxiom a = (OWLSubPropertyChainOfAxiom) ax;
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++)
                if (!edge(a.getSuperProperty(), u, v) && chain(a.getPropertyChain(), u, v)) return false;
            return true;
        }
        if (ax instanceof OWLEquivalentObjectPropertiesAxiom || ax instanceof OWLInverseObjectPropertiesAxiom) {
            Collection<OWLSubObjectPropertyOfAxiom> subs = ax instanceof OWLEquivalentObjectPropertiesAxiom
                ? ((OWLEquivalentObjectPropertiesAxiom) ax).asSubObjectPropertyOfAxioms()
                : ((OWLInverseObjectPropertiesAxiom) ax).asSubObjectPropertyOfAxioms();
            for (OWLSubObjectPropertyOfAxiom s : subs) if (!checkAxiom(s, df)) return false;
            return true;
        }
        if (ax instanceof OWLSymmetricObjectPropertyAxiom) {
            for (OWLSubObjectPropertyOfAxiom s : ((OWLSymmetricObjectPropertyAxiom) ax).asSubPropertyAxioms()) if (!checkAxiom(s, df)) return false;
            return true;
        }
        if (ax instanceof OWLAsymmetricObjectPropertyAxiom) {
            OWLObjectPropertyExpression p = ((OWLAsymmetricObjectPropertyAxiom) ax).getProperty();
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (edge(p, u, v) && edge(p, v, u)) return false;
            return true;
        }
        if (ax instanceof OWLReflexiveObjectPropertyAxiom) {
            OWLObjectPropertyExpression p = ((OWLReflexiveObjectPropertyAxiom) ax).getProperty();
            for (int u = 0; u < n; u++) if (!edge(p, u, u)) return false;
            return true;
        }
        if (ax instanceof OWLIrreflexiveObjectPropertyAxiom) {
            OWLObjectPropertyExpression p = ((OWLIrreflexiveObjectPropertyAxiom) ax).getProperty();
            for (int u = 0; u < n; u++) if (edge(p, u, u)) return false;
            return true;
        }
        if (ax instanceof OWLTransitiveObjectPropertyAxiom) {
            OWLObjectPropertyExpression p = ((OWLTransitiveObjectPropertyAxiom) ax).getProperty();
            for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (edge(p, u, v))
                for (int w = 0; w < n; w++) if (edge(p, v, w) && !edge(p, u, w)) return false;
            return true;
        }
        if (ax instanceof OWLDisjointObjectPropertiesAxiom) {
            List<OWLObjectPropertyExpression> ps = new ArrayList<>(((OWLDisjointObjectPropertiesAxiom) ax).getProperties());
            for (int i = 0; i < ps.size(); i++) for (int j = i + 1; j < ps.size(); j++)
                for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) if (edge(ps.get(i), u, v) && edge(ps.get(j), u, v)) return false;
            return true;
        }
        if (ax instanceof OWLObjectPropertyAssertionAxiom) {
            OWLObjectPropertyAssertionAxiom a = (OWLObjectPropertyAssertionAxiom) ax;
            return edge(a.getProperty(), elemOf(a.getSubject()), elemOf(a.getObject()));
        }
        if (ax instanceof OWLNegativeObjectPropertyAssertionAxiom) {
            OWLNegativeObjectPropertyAssertionAxiom a = (OWLNegativeObjectPropertyAssertionAxiom) ax;
            return !edge(a.getProperty(), elemOf(a.getSubject()), elemOf(a.getObject()));
        }
        if (ax instanceof OWLClassAssertionAxiom) {
            OWLClassAssertionAxiom a = (OWLClassAssertionAxiom) ax;
            return holds(a.getClassExpression(), elemOf(a.getIndividual()));
        }
        if (ax instanceof OWLSameIndividualAxiom) {
            Set<Integer> es = new HashSet<>();
            for (OWLIndividual i : ((OWLSameIndividualAxiom) ax).getIndividualsAsList()) es.add(elemOf(i));
            return es.size() <= 1;
        }
        if (ax instanceof OWLDifferentIndividualsAxiom) {
            List<OWLIndividual> is = ((OWLDifferentIndividualsAxiom) ax).getIndividualsAsList();
            Set<Integer> es = new HashSet<>();
            for (OWLIndividual i : is) es.add(elemOf(i));
            return es.size() == is.size();
        }
        throw new UnsupportedOperationException(ax.getAxiomType().getName());
    }

    public static void main(String[] a) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[0]));
        OWLDataFactory df = m.getOWLDataFactory();
        ObjectMapper om = new ObjectMapper();
        Map<String, Integer> id = new HashMap<>();
        String verdict = null;
        for (String line : Files.readAllLines(Path.of(a[1]))) {
            if (line.isBlank()) continue;
            JsonNode j = om.readTree(line);
            String k = j.get("kind").asText();
            if (k.equals("model")) {
                String st = j.get("status").asText();
                if (!st.equals("ok") && !st.equals("partial")) verdict = "CANNOT export status " + st + (j.has("reason") ? ": " + j.get("reason").asText() : "");
                else if (j.path("blocked").asInt(0) > 0) verdict = "CANNOT blocked nodes";
            } else if (k.equals("element")) {
                int e = labels.size();
                id.put(j.get("id").asText(), e);
                Set<String> l = new HashSet<>();
                for (JsonNode c : j.get("classes")) l.add(c.asText());
                labels.add(l);
                if (j.has("individuals")) for (JsonNode i : j.get("individuals")) ind.put(i.asText(), e);
            } else if (k.equals("edge")) {
                edges.computeIfAbsent(j.get("role").asText(), x -> new HashSet<>())
                    .add(id.get(j.get("from").asText()) * N + id.get(j.get("to").asText()));
            } else if (k.equals("value")) {
                verdict = "CANNOT data values";
            }
        }
        n = labels.size();
        if (verdict == null) {
            verdict = "MODEL";
            for (OWLAxiom ax : o.getLogicalAxioms()) {
                boolean ok;
                try { ok = checkAxiom(ax, df); }
                catch (UnsupportedOperationException | IllegalStateException e) { verdict = "CANNOT " + e.getMessage(); break; }
                if (!ok) { verdict = "NOT-A-MODEL " + ax; break; }
            }
        }
        System.out.println(verdict + "\t" + n + " elements");
        String rn = a.length > 2 ? a[2] : "none";
        if (rn.equals("none") || verdict.startsWith("CANNOT")) return;
        // diagram of the interpretation, as an ABox over fresh individuals e_i
        Set<OWLAxiom> d = new HashSet<>(o.getAxioms());
        List<OWLNamedIndividual> el = new ArrayList<>();
        for (int u = 0; u < n; u++) el.add(df.getOWLNamedIndividual(IRI.create("urn:km:model-check#e" + u)));
        Set<OWLClass> cls = new TreeSet<>(o.getClassesInSignature());
        Set<OWLObjectProperty> props = new TreeSet<>(o.getObjectPropertiesInSignature());
        for (Set<String> l : labels) for (String c : l) cls.add(df.getOWLClass(IRI.create(c)));
        for (String r : edges.keySet()) props.add(df.getOWLObjectProperty(IRI.create(r)));
        for (int u = 0; u < n; u++) for (OWLClass c : cls) {
            if (c.isOWLThing() || c.isOWLNothing()) continue;
            d.add(labels.get(u).contains(c.getIRI().toString()) ? df.getOWLClassAssertionAxiom(c, el.get(u))
                : df.getOWLClassAssertionAxiom(df.getOWLObjectComplementOf(c), el.get(u)));
        }
        boolean neg = (long) n * n * props.size() <= 20000;
        for (OWLObjectProperty p : props) for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) {
            if (edge(p, u, v)) d.add(df.getOWLObjectPropertyAssertionAxiom(p, el.get(u), el.get(v)));
            else if (neg) d.add(df.getOWLNegativeObjectPropertyAssertionAxiom(p, el.get(u), el.get(v)));
        }
        if (n > 1) d.add(df.getOWLDifferentIndividualsAxiom(el));
        for (Map.Entry<String, Integer> e : ind.entrySet())
            if (!e.getKey().startsWith("_:")) d.add(df.getOWLSameIndividualAxiom(df.getOWLNamedIndividual(IRI.create(e.getKey())), el.get(e.getValue())));
        OWLOntology o2 = OWLManager.createOWLOntologyManager().createOntology(d);
        String fac = rn.equals("hermit") ? "org.semanticweb.HermiT.ReasonerFactory" : "openllet.owlapi.OpenlletReasonerFactory";
        OWLReasonerFactory f = (OWLReasonerFactory) Class.forName(fac).getDeclaredConstructor().newInstance();
        OWLReasoner r = f.createReasoner(o2);
        System.out.println(rn + (neg ? " (full diagram)" : " (positive role facts)") + ": " + (r.isConsistent() ? "consistent" : "INCONSISTENT"));
        r.dispose();
    }
}
