package org.kmbenchmark;
import java.io.File;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.profiles.OWLProfile;
import org.semanticweb.owlapi.profiles.Profiles;
/** Untimed: OWL 2 profile membership of each input (OWL API profile checkers). Prints name<TAB>EL<TAB>QL<TAB>RL<TAB>DL<TAB>logical axioms. */
public final class ProfileCheck {
    private ProfileCheck() {}
    public static void main(String[] args) {
        for (int i = 0; i + 1 < args.length; i += 2) {
            StringBuilder line = new StringBuilder(args[i]);
            try {
                OWLOntology o = OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(new File(args[i + 1]));
                for (Profiles p : new Profiles[] {Profiles.OWL2_EL, Profiles.OWL2_QL, Profiles.OWL2_RL, Profiles.OWL2_DL}) {
                    line.append('\t').append(p.checkOntology(o).isInProfile());
                }
                line.append('\t').append(o.getLogicalAxiomCount());
            } catch (Throwable t) {
                line.append("\terror\t").append(t.getClass().getSimpleName());
            }
            System.out.println(line);
            System.out.flush();
        }
    }
}
