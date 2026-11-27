package org.bioontology.kobayashimarust.protege;

import com.google.gson.*;
import org.junit.*;
import java.nio.file.*;
import java.util.*;
import java.util.concurrent.atomic.AtomicReference;
import static org.junit.Assert.*;

/** Explicit decision protocol: false requires a complete accepted Boolean field. */
public class CheckedQueryDecisionTest {
    private static final String SOURCE="Ontology(\n Declaration(Class(<urn:α>))\n)";
    private static final String QUERY="Ontology(ClassAssertion(<urn:α> _:b))";
    private static JsonObject good(boolean answer) {
        JsonObject value=new JsonObject();value.addProperty("format","owl-typed-query-publication-v1");
        value.addProperty("accepted",true);value.addProperty("source",SOURCE);
        value.addProperty("query",QUERY);value.addProperty("answer",answer);return value;
    }
    @Test public void readsBothActualBitsAndPreservesExpectedAnswerChecks() throws Exception {
        for(boolean answer:new boolean[]{false,true}) {
            String wire=good(answer).toString();
            assertEquals(answer,CheckedQuery.decisionAnswer(wire,SOURCE,QUERY));
            CheckedQuery.validate(wire,SOURCE,QUERY,answer);
            assertThrows(java.io.IOException.class,()->CheckedQuery.validate(wire,SOURCE,QUERY,!answer));
            assertThrows(java.io.IOException.class,()->CheckedQuery.decisionAnswer(wire,SOURCE+" ",QUERY));
            assertThrows(java.io.IOException.class,()->CheckedQuery.decisionAnswer(wire,SOURCE,QUERY+" "));
        }
    }
    @Test public void missingUnknownDuplicateAndMistypedFieldsCannotDefaultToFalse() {
        List<String> bad=new ArrayList<>();
        for(String field:Arrays.asList("format","accepted","source","query","answer")) {
            JsonObject value=good(false);value.remove(field);bad.add(value.toString());
        }
        JsonObject value=good(false);value.addProperty("extra",true);bad.add(value.toString());
        value=good(false);value.addProperty("accepted",false);bad.add(value.toString());
        value=good(false);value.addProperty("answer","false");bad.add(value.toString());
        value=good(false);value.add("answer",JsonNull.INSTANCE);bad.add(value.toString());
        value=good(false);value.addProperty("format","wrong");bad.add(value.toString());
        String wire=good(false).toString();
        bad.add("{\"answer\":true,"+wire.substring(1));
        bad.add("{\"\\u0061nswer\":true,"+wire.substring(1));
        bad.add(wire+"{}");bad.add("[]");bad.add("");
        for(String text:bad)assertThrows(java.io.IOException.class,()->CheckedQuery.decisionAnswer(text,SOURCE,QUERY));
    }
    @Test public void decisionProcessHasNoAnswerArgumentAndNeverPublishesOnFailure() throws Exception {
        String oldBin=System.getProperty("km.bin"),oldTimeout=System.getProperty("km.query.timeout.seconds");
        Path script=Files.createTempFile(TempFiles.directory(),"query-decision-", ".py");
        int before=TempFiles.liveCount();
        try {
            System.setProperty("km.bin",script.toString());
            for(String mode:Arrays.asList("false","true","refuse","nonzero-output","mismatch","duplicate","missing","timeout")) {
                System.setProperty("km.query.timeout.seconds",mode.equals("timeout")?"0.02":"1.5");
                String code="#!/usr/bin/env python3\nimport json,sys,pathlib,time\n"
                    +"assert len(sys.argv)==4 and sys.argv[1]=='decide-query'\n"
                    +"source=pathlib.Path(sys.argv[2]).read_text();query=pathlib.Path(sys.argv[3]).read_text()\n"
                    +"mode='"+mode+"'\nif mode=='timeout':time.sleep(30)\nif mode=='refuse':sys.exit(3)\n"
                    +"v=dict(format='owl-typed-query-publication-v1',accepted=True,source=source,query=query,answer=mode=='true')\n"
                    +"if mode=='mismatch':v['query']+=' '\nif mode=='missing':del v['answer']\n"
                    +"out=json.dumps(v)\nif mode=='duplicate':out=out[:-1]+',\\\"answer\\\":false}'\n"
                    +"print(out)\nif mode=='nonzero-output':sys.exit(1)\n";
                Files.writeString(script,code);assertTrue(script.toFile().setExecutable(true));
                if(mode.equals("true")||mode.equals("false"))assertEquals(mode.equals("true"),CheckedQuery.decide(SOURCE,QUERY));
                else assertThrows(java.io.IOException.class,()->CheckedQuery.decide(SOURCE,QUERY));
                assertEquals(before,TempFiles.liveCount());
            }
        } finally {
            if(oldBin==null)System.clearProperty("km.bin");else System.setProperty("km.bin",oldBin);
            if(oldTimeout==null)System.clearProperty("km.query.timeout.seconds");else System.setProperty("km.query.timeout.seconds",oldTimeout);
            Files.deleteIfExists(script);
        }
    }
    @Test public void interruptedDecisionReapsItsProcessAndKeepsInterruptStatus() throws Exception {
        String old=System.getProperty("km.bin");Path script=TempFiles.create("decision-sleeper", ".py");
        AtomicReference<Process> process=new AtomicReference<>();
        try {
            Files.writeString(script,"#!/usr/bin/env python3\nimport time\ntime.sleep(30)\n");assertTrue(script.toFile().setExecutable(true));
            System.setProperty("km.bin",script.toString());
            assertThrows(InterruptedException.class,()->CheckedQuery.decide(SOURCE,QUERY,p->{if(p!=null){process.set(p);Thread.currentThread().interrupt();}}));
            assertTrue(Thread.currentThread().isInterrupted());assertNotNull(process.get());assertFalse(process.get().isAlive());
        } finally {
            Thread.interrupted();NativeProcessTree.terminateAndWait(process.get());TempFiles.delete(script);
            if(old==null)System.clearProperty("km.bin");else System.setProperty("km.bin",old);
        }
    }
}
