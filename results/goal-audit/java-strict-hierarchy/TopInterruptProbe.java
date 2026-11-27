package org.bioontology.kobayashimarust.protege;
import java.util.*;
public class TopInterruptProbe {
 public static void main(String[] args) throws Exception {
  final Process[] held={null};
  try {
   Classifier.checkedTopClasses("Ontology(Declaration(Class(<urn:A>)))",Collections.singletonMap("urn:A","Ontology(ClassAssertion(<urn:A> <urn:fresh>))"),process->{
    if(process!=null){held[0]=process;Thread.currentThread().interrupt();}
   });
   throw new AssertionError("interruption did not fail");
  } catch(InterruptedException expected) {
   System.out.println("interrupted=true aliveAfterFailure="+held[0].isAlive()+" tracked="+NativeProcessTree.liveCount());
  } finally { Thread.interrupted(); NativeProcessTree.terminateAndWait(held[0]); }
 }
}
