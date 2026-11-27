package org.bioontology.kobayashimarust.protege;

import org.junit.*;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;
import java.util.*;
import static org.junit.Assert.*;

/** Adversarial adapter controls; the scripted producer is not a semantic oracle. */
public class StrictReasonerBoundaryTest {
    private Path dir, mode, source, log;
    private String oldBin;
    private KMReasoner reasoner;
    private OWLOntology ontology;
    private OWLDataFactory df;
    private OWLClass a, b;
    private OWLNamedIndividual x, y;
    private OWLObjectProperty role;

    @Before public void setUp() throws Exception {
        Assume.assumeTrue(Boolean.getBoolean("km.strict.boundary"));
        assertTrue("Run this suite with KM_CLASSIFICATION_CHECK=1", Classifier.strictMode());
        dir = Files.createTempDirectory(TempFiles.directory(), "strict-java-");
        mode=dir.resolve("mode"); source=dir.resolve("source"); log=dir.resolve("queries");
        Files.writeString(mode,"true");
        Path script=dir.resolve("km.py");
        String py="#!/usr/bin/env python3\nimport json,os,sys,pathlib\n"
          + "root=pathlib.Path(__file__).parent\nmode=lambda:(root/'mode').read_text()\n"
          + "args=sys.argv[1:]\n"
          + "if args[0]=='incremental-source':\n"
          + " assert os.environ.get('KM_CLASSIFICATION_CHECK')=='1'\n"
          + " assert '--lenient=false' in args and '--unknown-datatypes=strict' in args\n"
          + " rev=0\n"
          + " for line in sys.stdin:\n"
          + "  cmd=json.loads(line)\n"
          + "  if cmd['op']=='close': break\n"
          + "  if cmd['op'] in ('init','replace'):\n"
          + "   assert cmd['lenient']==False and cmd['unknown_datatypes']=='strict'\n"
          + "   if mode()=='failreplace' and cmd['op']=='replace':\n"
          + "    print(json.dumps({'status':'error','error':'controlled replacement refusal'}),flush=True);continue\n"
          + "   (root/'source').write_text(cmd['functional_syntax']);rev+=1\n"
          + "  print(json.dumps({'status':'ok','revision':rev,'receipt':{},'result':{'consistent':True,'dropped':0,'subsumptions':[],'unsatisfiable':[]}}),flush=True)\n"
          + "elif args[0]=='classify':\n"
          + " assert os.environ.get('KM_CLASSIFICATION_CHECK')!='1'\n"
          + " assert '--lenient=false' in args and '--unknown-datatypes=strict' in args\n"
          + " if '--top' in args and mode()=='slowcandidate':\n"
          + "  (root/'candidate-started').write_text(str(os.getpid()));__import__('time').sleep(30)\n"
          + " print('CONSISTENT '+('1' if '--top' in args or mode()=='false' else '0'));print('DROPPED 0')\n"
          + " if '--top' in args and mode()=='toptrue':print('TOP\\turn:strict:A')\n"
          + "elif args[0]=='check-query':\n"
          + " assert os.environ.get('KM_CLASSIFICATION_CHECK')=='1'\n"
          + " src=pathlib.Path(args[1]).read_text();q=pathlib.Path(args[2]).read_text();ans=args[4]=='true'\n"
          + " assert src==(root/'source').read_text()\n"
          + " with (root/'queries').open('a') as f:f.write(json.dumps({'source':src,'query':q,'answer':ans})+'\\n')\n"
          + " if mode()=='slow':\n"
          + "  (root/'checker-started').write_text(str(os.getpid()));__import__('time').sleep(30)\n"
          + " if mode()=='refuse':sys.exit(3)\n"
          + " print(json.dumps({'format':'owl-typed-query-publication-v1','accepted':True,'source':src+(' ' if mode()=='forged' else ''),'query':q,'answer':ans}))\n"
          + "else:sys.exit(2)\n";
        Files.writeString(script,py,StandardCharsets.UTF_8);
        assertTrue(script.toFile().setExecutable(true));
        oldBin=System.getProperty("km.bin");System.setProperty("km.bin",script.toString());
        ontology=OWLManager.createOWLOntologyManager().createOntology(); df=ontology.getOWLOntologyManager().getOWLDataFactory();
        a=df.getOWLClass(IRI.create("urn:strict:A"));b=df.getOWLClass(IRI.create("urn:strict:B"));
        x=df.getOWLNamedIndividual(IRI.create("urn:strict:x"));y=df.getOWLNamedIndividual(IRI.create("urn:strict:y"));
        role=df.getOWLObjectProperty(IRI.create("urn:strict:r"));
        ontology.getOWLOntologyManager().addAxioms(ontology,new HashSet<>(Arrays.asList(
            df.getOWLDeclarationAxiom(b),df.getOWLClassAssertionAxiom(a,x),df.getOWLObjectPropertyAssertionAxiom(role,x,y))));
        reasoner=(KMReasoner)new KMReasonerFactory().createReasoner(ontology);
    }
    @After public void cleanUp() throws Exception {
        if(dir==null)return; // an opt-in assumption must not change global test properties
        if(reasoner!=null)reasoner.dispose();
        if(oldBin==null)System.clearProperty("km.bin");else System.setProperty("km.bin",oldBin);
        if(dir!=null)try(java.util.stream.Stream<Path> paths=Files.walk(dir)) {
            for(Path p:(Iterable<Path>)paths.sorted(Comparator.reverseOrder())::iterator)Files.deleteIfExists(p);
        }
    }
    private List<OWLAxiom> queries() {
        return Arrays.asList(df.getOWLSubClassOfAxiom(a,b),df.getOWLClassAssertionAxiom(a,x),
            df.getOWLSameIndividualAxiom(x,y),df.getOWLDifferentIndividualsAxiom(x,y),
            df.getOWLObjectPropertyAssertionAxiom(role,x,y),df.getOWLNegativeObjectPropertyAssertionAxiom(role,x,y));
    }
    @Test public void everyTrueFalseAndAssertedAnswerHasFinalOriginalSourceCheck() throws Exception {
        for(String bit:Arrays.asList("true","false")) {
            Files.writeString(mode,bit);
            for(OWLAxiom q:queries())assertEquals(Boolean.parseBoolean(bit),reasoner.isEntailed(q));
        }
        assertEquals(14,Files.readAllLines(log).size()); // two checked initial top bits
        String committed=Files.readString(source);
        assertTrue(committed.contains("ClassAssertion("));
        assertTrue(committed.contains("ObjectPropertyAssertion("));
        assertFalse(committed.contains("urn:km:indproxy:"));
        assertTrue(reasoner.isConsistent());
        assertTrue(reasoner.isSatisfiable(a));
        assertFalse(reasoner.isSatisfiable(df.getOWLNothing()));
    }
    @Test public void refusalAndForgedAcceptanceNeverBecomeFalseOrCachedAnswers() throws Exception {
        assertTrue(reasoner.isConsistent());
        Files.delete(log);
        OWLAxiom q=df.getOWLClassAssertionAxiom(a,x); // even explicitly asserted
        for(String failure:Arrays.asList("refuse","forged")) {
            Files.writeString(mode,failure);
            assertThrows(ReasonerInternalException.class,()->reasoner.isEntailed(q));
        }
        Files.writeString(mode,"false");assertFalse(reasoner.isEntailed(q));
        assertEquals(3,Files.readAllLines(log).size());
    }
    @Test public void bufferingFailedReplacementAndRecoveryBindTheCommittedBytes() throws Exception {
        assertTrue(reasoner.isConsistent());String first=Files.readString(source);
        OWLAxiom extra=df.getOWLSubClassOfAxiom(a,b);
        ontology.getOWLOntologyManager().addAxiom(ontology,extra);
        reasoner.isEntailed(extra);assertEquals(first,Files.readString(source));
        Files.writeString(mode,"failreplace");assertThrows(ReasonerInternalException.class,()->reasoner.flush());
        reasoner.isEntailed(extra);assertEquals(first,Files.readString(source));
        Files.writeString(mode,"true");reasoner.flush();reasoner.isEntailed(extra);
        assertNotEquals(first,Files.readString(source));
        assertTrue(Files.readString(source).contains("SubClassOf("));
    }
    @Test public void interruptDuringFinalCheckerKillsItAndPublishesNoAnswer() throws Exception {
        assertTrue(reasoner.isConsistent());
        Files.writeString(mode,"slow");
        java.util.concurrent.ExecutorService worker=java.util.concurrent.Executors.newSingleThreadExecutor();
        try(WatchService watch=FileSystems.getDefault().newWatchService()) {
            dir.register(watch,StandardWatchEventKinds.ENTRY_CREATE);
            java.util.concurrent.Future<Boolean> answer=worker.submit(()->reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,x)));
            long deadline=System.nanoTime()+java.util.concurrent.TimeUnit.SECONDS.toNanos(10);
            while(!Files.exists(dir.resolve("checker-started"))) {
                long remaining=deadline-System.nanoTime();
                assertTrue("Final checker must start",remaining>0);
                WatchKey key=watch.poll(remaining,java.util.concurrent.TimeUnit.NANOSECONDS);
                assertNotNull("Final checker must start",key);key.pollEvents();key.reset();
            }
            long pid=Long.parseLong(Files.readString(dir.resolve("checker-started")));
            reasoner.interrupt();
            java.util.concurrent.ExecutionException error=assertThrows(java.util.concurrent.ExecutionException.class,
                    ()->answer.get(5,java.util.concurrent.TimeUnit.SECONDS));
            assertTrue(error.getCause() instanceof ReasonerInterruptedException);
            assertFalse(ProcessHandle.of(pid).map(ProcessHandle::isAlive).orElse(false));
            Files.writeString(mode,"true");assertTrue(reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,x)));
        } finally {worker.shutdownNow();}
    }
    @Test public void threadInterruptDuringTopCandidateCommitsNoHierarchyAndCanRetry() throws Exception {
        Files.writeString(mode,"slowcandidate");
        java.util.concurrent.ExecutorService worker=java.util.concurrent.Executors.newSingleThreadExecutor();
        try(WatchService watch=FileSystems.getDefault().newWatchService()) {
            dir.register(watch,StandardWatchEventKinds.ENTRY_CREATE);
            java.util.concurrent.atomic.AtomicReference<Thread> owner=new java.util.concurrent.atomic.AtomicReference<>();
            java.util.concurrent.Future<?> answer=worker.submit(()->{owner.set(Thread.currentThread());return reasoner.getTopClassNode();});
            long deadline=System.nanoTime()+java.util.concurrent.TimeUnit.SECONDS.toNanos(10);
            while(!Files.exists(dir.resolve("candidate-started"))) {
                long remaining=deadline-System.nanoTime();assertTrue(remaining>0);
                WatchKey key=watch.poll(remaining,java.util.concurrent.TimeUnit.NANOSECONDS);
                assertNotNull(key);key.pollEvents();key.reset();
            }
            long pid=Long.parseLong(Files.readString(dir.resolve("candidate-started")));
            owner.get().interrupt();
            java.util.concurrent.ExecutionException error=assertThrows(java.util.concurrent.ExecutionException.class,
                    ()->answer.get(5,java.util.concurrent.TimeUnit.SECONDS));
            assertTrue(error.getCause() instanceof ReasonerInterruptedException);
            assertFalse(ProcessHandle.of(pid).map(ProcessHandle::isAlive).orElse(false));
            assertFalse(reasoner.isPrecomputed(InferenceType.CLASS_HIERARCHY));
            Files.writeString(mode,"toptrue");
            assertTrue(reasoner.getTopClassNode().contains(a));
            assertTrue(reasoner.isPrecomputed(InferenceType.CLASS_HIERARCHY));
        } finally {worker.shutdownNow();}
    }
    @Test public void taskTimeoutDuringFinalCheckerPublishesNoAnswer() throws Exception {
        reasoner.dispose();
        reasoner=(KMReasoner)new KMReasonerFactory().createReasoner(ontology,new SimpleConfiguration(700));
        assertTrue(reasoner.isConsistent());Files.writeString(mode,"slow");
        assertThrows(TimeOutException.class,()->reasoner.isEntailed(df.getOWLClassAssertionAxiom(a,x)));
        long pid=Long.parseLong(Files.readString(dir.resolve("checker-started")));
        assertFalse(ProcessHandle.of(pid).map(ProcessHandle::isAlive).orElse(false));
    }
    @Test public void sourceRulesStayInTheOriginalRevisionAndAllRefusalFamiliesAreGuarded() throws Exception {
        SWRLVariable v=df.getSWRLVariable(IRI.create("urn:strict:v"));
        SWRLRule ruleAxiom=df.getSWRLRule(Collections.singleton(df.getSWRLClassAtom(a,v)),
                Collections.singleton(df.getSWRLClassAtom(b,v)));
        ontology.getOWLOntologyManager().addAxiom(ontology,ruleAxiom);
        assertTrue(reasoner.isConsistent());
        assertTrue(Files.readString(source).contains("DLSafeRule("));
        assertTrue(reasoner.getCommittedOntologySnapshot().containsAxiom(ruleAxiom));
        reasoner.isEntailed(df.getOWLClassAssertionAxiom(b,x));
        OWLDataProperty data=df.getOWLDataProperty(IRI.create("urn:strict:data"));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getDataPropertyValues(x,data));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getObjectPropertyDomains(role,false));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getDataPropertyDomains(data,false));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getDisjointClasses(a));
        assertTrue(reasoner.getEquivalentClasses(a).contains(a));
        assertTrue(reasoner.getSubClasses(a,true).isBottomSingleton());
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        assertTrue(reasoner.isPrecomputed(InferenceType.CLASS_HIERARCHY));
        assertThrows(UnsupportedOperationException.class,()->reasoner.precomputeInferences(InferenceType.CLASS_ASSERTIONS));
        assertThrows(UnsupportedOperationException.class,()->Classifier.realize("Ontology()",null));
        assertThrows(UnsupportedOperationException.class,()->Classifier.properties("Ontology()",null));
        assertThrows(UnsupportedOperationException.class,()->Classifier.topClasses("Ontology()",null));
    }
    @Test public void checkedTopBitsRefreshEvenWhenNamedRowsStayUnchanged() throws Exception {
        assertFalse(reasoner.getTopClassNode().contains(a));
        assertTrue(reasoner.getSuperClasses(a,true).isTopSingleton());
        String oldSource=Files.readString(source);
        ontology.getOWLOntologyManager().addAxiom(ontology,df.getOWLSubClassOfAxiom(df.getOWLThing(),a));
        assertFalse(reasoner.getTopClassNode().contains(a)); // buffered old bits
        Files.writeString(mode,"toptrue");reasoner.flush();
        assertTrue(reasoner.getTopClassNode().contains(a));
        assertFalse(reasoner.getTopClassNode().contains(b));
        assertTrue(reasoner.getEquivalentClasses(a).contains(df.getOWLThing()));
        assertTrue(reasoner.getSuperClasses(a,false).isEmpty());
        assertTrue(reasoner.getSubClasses(df.getOWLThing(),true).containsEntity(b));
        assertNotEquals(oldSource,Files.readString(source));
        List<String> checks=Files.readAllLines(log);
        assertEquals(4,checks.size());
        assertTrue(checks.stream().allMatch(q->q.contains("ClassAssertion(")));
        assertFalse(Files.readString(source).contains("urn:kobayashi-marust:fresh:"));
    }
    @Test public void refusedTopRevisionRetainsPreviousHierarchyAndCanRecover() throws Exception {
        assertFalse(reasoner.getTopClassNode().contains(a));
        OWLAxiom top=df.getOWLSubClassOfAxiom(df.getOWLThing(),a);
        ontology.getOWLOntologyManager().addAxiom(ontology,top);
        Files.writeString(mode,"refuse");
        assertThrows(ReasonerInternalException.class,()->reasoner.flush());
        assertFalse(reasoner.getTopClassNode().contains(a));
        assertFalse(reasoner.getCommittedOntologySnapshot().containsAxiom(top));
        Files.writeString(mode,"toptrue");reasoner.flush();
        assertTrue(reasoner.getTopClassNode().contains(a));
        assertTrue(reasoner.getCommittedOntologySnapshot().containsAxiom(top));
    }
    @Test public void additionalBooleanShapesCheckCanonicalAssertionsOnOriginalBytes() throws Exception {
        assertTrue(reasoner.isConsistent());Files.delete(log);
        OWLDataProperty p=df.getOWLDataProperty(IRI.create("urn:strict:p"));
        OWLNamedIndividual queryOnly=df.getOWLNamedIndividual(IRI.create("urn:strict:queryOnly"));
        List<OWLAxiom> added=Arrays.asList(
            df.getOWLDataPropertyAssertionAxiom(p,x,df.getOWLLiteral("value")),
            df.getOWLNegativeDataPropertyAssertionAxiom(p,x,df.getOWLLiteral("value")),
            df.getOWLSubClassOfAxiom(df.getOWLThing(),a),
            df.getOWLSubClassOfAxiom(a,df.getOWLObjectComplementOf(a)),
            df.getOWLSubClassOfAxiom(df.getOWLObjectOneOf(queryOnly),df.getOWLObjectOneOf(x)));
        for(String bit:Arrays.asList("true","false")) {
            Files.writeString(mode,bit);
            for(OWLAxiom q:added)assertEquals(Boolean.parseBoolean(bit),reasoner.isEntailed(q));
        }
        List<String> checked=Files.readAllLines(log);assertEquals(10,checked.size());
        String original=Files.readString(source);
        assertFalse(original.contains("queryOnly"));
        for(int i=0;i<checked.size();i++) {
            com.google.gson.JsonObject row=com.google.gson.JsonParser.parseString(checked.get(i)).getAsJsonObject();
            assertEquals(original,row.get("source").getAsString());
            String query=row.get("query").getAsString();
            assertTrue(query.contains("ClassAssertion("));assertFalse(query.contains("SubClassOf("));
            assertFalse(query.contains("DataPropertyAssertion("));
            OWLOntology parsed=OWLManager.createOWLOntologyManager().loadOntologyFromOntologyDocument(
                    new org.semanticweb.owlapi.io.StringDocumentSource(query));
            OWLClassAssertionAxiom assertion=parsed.getAxioms(AxiomType.CLASS_ASSERTION).iterator().next();
            if(i%5>=2) {
                assertFalse(ontology.getIndividualsInSignature().contains(assertion.getIndividual()));
                assertNotEquals(queryOnly,assertion.getIndividual());
            }
        }
        Files.writeString(mode,"refuse");
        assertThrows(ReasonerInternalException.class,()->reasoner.isEntailed(added.get(0)));
        Files.writeString(mode,"forged");
        assertThrows(ReasonerInternalException.class,()->reasoner.isEntailed(added.get(2)));
    }
    @Test public void unsupportedShapesAndPublicSemanticCollectionsRefuseBeforeShortcuts() throws Exception {
        assertFalse(reasoner.isEntailmentCheckingSupported(AxiomType.EQUIVALENT_CLASSES));
        assertTrue(reasoner.isEntailmentCheckingSupported(AxiomType.CLASS_ASSERTION));
        assertEquals(Collections.singleton(InferenceType.CLASS_HIERARCHY), reasoner.getPrecomputableInferenceTypes());
        assertThrows(UnsupportedOperationException.class,()->reasoner.getEquivalentClasses(df.getOWLObjectComplementOf(a)));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getSuperClasses(df.getOWLObjectComplementOf(a),false));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getSubClasses(df.getOWLObjectComplementOf(a),false));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getTypes(x,false));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getInstances(a,false));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getSameIndividuals(x));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getDifferentIndividuals(x));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getObjectPropertyValues(x,role));
        assertThrows(UnsupportedOperationException.class,()->reasoner.getTopObjectPropertyNode());
        assertThrows(UnsupportedOperationException.class,()->reasoner.getTopDataPropertyNode());
        assertThrows(UnsupportedOperationException.class,()->reasoner.createExplanationGenerator());
        assertThrows(UnsupportedOperationException.class,()->new KMExplanationGeneratorFactory().createExplanationGenerator(ontology));
        assertTrue(reasoner.isEntailmentCheckingSupported(AxiomType.DATA_PROPERTY_ASSERTION));
        assertTrue(reasoner.isEntailmentCheckingSupported(AxiomType.NEGATIVE_DATA_PROPERTY_ASSERTION));
        assertThrows(UnsupportedEntailmentTypeException.class,()->reasoner.isEntailed(df.getOWLEquivalentClassesAxiom(a,b)));
        assertThrows(UnsupportedEntailmentTypeException.class,()->reasoner.isEntailed(df.getOWLDeclarationAxiom(a)));
        Set<OWLAxiom> mixed=new LinkedHashSet<>(Arrays.asList(df.getOWLSubClassOfAxiom(a,b),df.getOWLDeclarationAxiom(a)));
        assertThrows(UnsupportedEntailmentTypeException.class,()->reasoner.isEntailed(mixed));
        assertFalse(Files.exists(log));assertFalse(Files.exists(source));
    }
}
