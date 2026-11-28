import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.profiles.*;
import java.util.*;
public class Gap {
  public static void main(String[] a) throws Exception {
    OWLOntologyManager m = OWLManager.createOWLOntologyManager();
    OWLDataFactory f = m.getOWLDataFactory();
    OWLOntology o = m.createOntology(IRI.create("http://ex.org/gap"));
    String ns="http://ex.org/gap#";
    java.util.function.Function<String,OWLObjectProperty> p = s -> f.getOWLObjectProperty(IRI.create(ns+s));
    OWLObjectProperty A=p.apply("A"),B=p.apply("B"),C=p.apply("C"),D=p.apply("D"),P=p.apply("P"),Q=p.apply("Q");
    m.addAxiom(o,f.getOWLSubObjectPropertyOfAxiom(P,A));
    m.addAxiom(o,f.getOWLSubObjectPropertyOfAxiom(Q,B));
    m.addAxiom(o,f.getOWLSubPropertyChainOfAxiom(Arrays.asList(C,B,C),P));
    m.addAxiom(o,f.getOWLSubPropertyChainOfAxiom(Arrays.asList(A,D),Q));
    OWLProfileReport r = new OWL2DLProfile().checkOntology(o);
    System.out.println("OWL API OWL2DLProfile in profile: "+r.isInProfile());
    for (OWLProfileViolation v : r.getViolations()) System.out.println("  "+v);
    try {
      org.semanticweb.owlapi.reasoner.OWLReasoner h = new org.semanticweb.HermiT.ReasonerFactory().createReasoner(o);
      System.out.println("HermiT consistent: "+h.isConsistent());
    } catch (Throwable t) { System.out.println("HermiT: "+t); }
  }
}
