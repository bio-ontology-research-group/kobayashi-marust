// ClassCompare ONTOLOGY KM_LINES_OUTPUT : compare KM's classification (--lines --iris full)
// with HermiT's: consistency, unsatisfiable classes, and the entailed subsumptions between
// named classes (both closed transitively). Prints SAME or DIFF with the differences.
import java.io.File;
import java.nio.file.*;
import java.util.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

public class ClassCompare {
    public static void main(String[] a) throws Exception {
        OWLOntologyManager m = OWLManager.createOWLOntologyManager();
        OWLOntology o = m.loadOntologyFromOntologyDocument(new File(a[0]));
        OWLReasoner r = new org.semanticweb.HermiT.ReasonerFactory().createReasoner(o);
        String TOP = "http://www.w3.org/2002/07/owl#Thing";
        boolean hc = r.isConsistent();
        Set<String> classes = new TreeSet<>();
        for (OWLClass c : o.getClassesInSignature()) if (!c.isBuiltIn()) classes.add(c.getIRI().toString());
        Set<String> hs = new TreeSet<>(), hu = new TreeSet<>();
        if (hc) for (String c : classes) {
            OWLClass cc = m.getOWLDataFactory().getOWLClass(IRI.create(c));
            if (!r.isSatisfiable(cc)) { hu.add(c); continue; }
            for (OWLClass s : r.getSuperClasses(cc, false).getFlattened()) if (!s.isOWLThing()) hs.add(c + " " + s.getIRI());
            for (OWLClass s : r.getEquivalentClasses(cc).getEntities()) if (!s.getIRI().toString().equals(c) && !s.isOWLThing()) hs.add(c + " " + s.getIRI());
        }
        Boolean kc = null; Set<String> ks = new TreeSet<>(), ku = new TreeSet<>();
        Map<String, Set<String>> sup = new HashMap<>();
        for (String l : Files.readAllLines(Path.of(a[1]))) {
            String[] f = l.trim().split("\\s+");
            if (f[0].equals("CONSISTENT")) kc = f[1].equals("1");
            else if (f[0].equals("SUB")) sup.computeIfAbsent(f[1], x -> new HashSet<>()).add(f[2]);
            else if (f[0].equals("UNSAT")) ku.add(f[1]);
        }
        for (String c : classes) {
            if (ku.contains(c)) continue;
            Deque<String> st = new ArrayDeque<>(sup.getOrDefault(c, Set.of())); Set<String> seen = new HashSet<>();
            while (!st.isEmpty()) { String x = st.pop(); if (seen.add(x)) st.addAll(sup.getOrDefault(x, Set.of())); }
            for (String s : seen) if (!s.equals(c) && !s.equals(TOP) && classes.contains(s)) ks.add(c + " " + s);
        }
        ku.retainAll(classes);
        List<String> diff = new ArrayList<>();
        if (kc == null || kc != hc) diff.add("consistency km=" + kc + " hermit=" + hc);
        if (hc && Boolean.TRUE.equals(kc)) {
            for (String x : hu) if (!ku.contains(x)) diff.add("unsat missed " + x);
            for (String x : ku) if (!hu.contains(x)) diff.add("unsat extra " + x);
            for (String x : hs) if (!ks.contains(x)) diff.add("sub missed " + x);
            for (String x : ks) if (!hs.contains(x)) diff.add("sub extra " + x);
        }
        System.out.println(diff.isEmpty() ? "SAME " + hs.size() + " subsumptions, " + hu.size() + " unsat" : "DIFF " + diff);
    }
}
