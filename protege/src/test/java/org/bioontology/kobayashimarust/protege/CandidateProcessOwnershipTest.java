package org.bioontology.kobayashimarust.protege;

import org.junit.*;
import java.nio.file.*;
import java.util.Collections;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicReference;
import static org.junit.Assert.*;

/** Top-decision and candidate-verification processes remain owned on every failure. */
public class CandidateProcessOwnershipTest {
    private Path script;
    private String oldBin;
    private final AtomicReference<Process> process=new AtomicReference<>();
    @Before public void setUp() throws Exception {
        script=TempFiles.create("candidate-sleeper", ".py");
        Files.writeString(script,"#!/usr/bin/env python3\nimport time\ntime.sleep(30)\n");
        assertTrue(script.toFile().setExecutable(true));
        oldBin=System.getProperty("km.bin");System.setProperty("km.bin",script.toString());
    }
    @After public void restore() {
        Thread.interrupted();
        NativeProcessTree.terminateAndWait(process.get());
        TempFiles.delete(script);
        if(oldBin==null)System.clearProperty("km.bin");else System.setProperty("km.bin",oldBin);
    }
    @Test public void interruptedTopDecisionIsReapedAndInterruptIsPreserved() {
        AtomicBoolean ended=new AtomicBoolean();
        assertThrows(InterruptedException.class,()->Classifier.checkedTopClasses("Ontology()",
                Collections.singletonMap("urn:A","Ontology()"),p->{
                    if(p==null)ended.set(true);
                    else {process.set(p);Thread.currentThread().interrupt();}
                }));
        assertTrue(Thread.currentThread().isInterrupted());
        assertTrue(ended.get());assertNotNull(process.get());assertFalse(process.get().isAlive());
    }
    @Test public void failingStartHookCannotLeaveItsTopDecisionAlive() {
        AtomicBoolean ended=new AtomicBoolean();
        assertThrows(IllegalStateException.class,()->Classifier.checkedTopClasses("Ontology()",
                Collections.singletonMap("urn:A","Ontology()"),p->{
                    if(p==null)ended.set(true);
                    else {process.set(p);throw new IllegalStateException("controlled start callback failure");}
                }));
        assertTrue(ended.get());assertNotNull(process.get());assertFalse(process.get().isAlive());
    }
    @Test public void interruptedFinalCheckerIsReapedAndInterruptIsPreserved() {
        assertThrows(InterruptedException.class,()->CheckedQuery.verify("Ontology()","Ontology()",false,p->{
            if(p!=null){process.set(p);Thread.currentThread().interrupt();}
        }));
        assertTrue(Thread.currentThread().isInterrupted());
        assertNotNull(process.get());assertFalse(process.get().isAlive());
    }

}
