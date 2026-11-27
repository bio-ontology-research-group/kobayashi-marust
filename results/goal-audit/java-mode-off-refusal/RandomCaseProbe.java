package org.bioontology.kobayashimarust.protege;
import java.nio.file.*;
public final class RandomCaseProbe {
 public static void main(String[] args) throws Exception {
  int index=Integer.parseInt(args[0]);Path out=Paths.get(args[1]);Files.createDirectories(out);
  RandomOntologyGenerator.GeneratedOntology generated=RandomOntologyGenerator.generate(RandomDifferentialTest.SEED,index);
  Files.writeString(out.resolve("original.ofn"),FlattenedOntology.functionalSyntax(generated.ontology));
  System.out.println("seed="+RandomDifferentialTest.SEED+" index="+index+" archetype="+generated.archetype);
  KMReasoner r=(KMReasoner)new KMReasonerFactory().createReasoner(generated.ontology);
  try {System.out.println("consistent="+r.isConsistent());System.out.println("top properties="+r.getTopObjectPropertyNode());}
  finally {r.dispose();}
 }
}
