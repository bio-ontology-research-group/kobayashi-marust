package org.bioontology.kobayashimarust.protege;

import com.google.gson.Gson;
import com.google.gson.JsonObject;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.attribute.PosixFilePermissions;
import java.util.Arrays;
import org.junit.Test;
import static org.junit.Assert.*;

public class CheckedQueryTest {
    private static final String SOURCE = "Ontology(\n Declaration(Class(<urn:α>))\n)";
    private static final String QUERY = "Ontology(ClassAssertion(<urn:α> _:anonymous))";

    private static String response(boolean answer) {
        JsonObject value = new JsonObject();
        value.addProperty("format", "owl-typed-query-publication-v1");
        value.addProperty("accepted", true);
        value.addProperty("source", SOURCE);
        value.addProperty("query", QUERY);
        value.addProperty("answer", answer);
        return new Gson().toJson(value);
    }

    @Test public void bothBooleansBindExactUnicodeAndAnonymousQuery() throws Exception {
        for (boolean answer : new boolean[]{false, true}) {
            CheckedQuery.validate(response(answer), SOURCE, QUERY, answer);
        }
    }

    @Test public void malformedOrUnboundAcceptancesNeverReturnAnAnswer() throws Exception {
        String good = response(true);
        for (String bad : Arrays.asList(
                good.replace("\"accepted\":true", "\"accepted\":false"),
                good.replace("\"accepted\":true", "\"accepted\":\"true\""),
                good.replace("\"answer\":true", "\"answer\":false"),
                good.replace("\"answer\":true", "\"answer\":1"),
                good.replace("\"answer\":true", "\"answer\":true,\"answer\":true"),
                good.replace("\"answer\":true", "\"answer\":true,\"an\\u0073wer\":true"),
                good.replace("\"answer\":true", "\"extra\":true"),
                good.replace("owl-typed-query-publication-v1", "wrong-format"),
                good.replace("_:anonymous", "<urn:anonymous>"),
                good.replace("\\n Declaration", " Declaration"),
                good + " {}", "[]", "", "null")) {
            try {
                CheckedQuery.validate(bad, SOURCE, QUERY, true);
                fail("Unexpected acceptance: " + bad);
            } catch (java.io.IOException expected) { }
        }
    }

    @Test public void processBoundaryPreservesBytesAndCleansEveryPath() throws Exception {
        String oldBin = System.getProperty("km.bin");
        String oldTimeout = System.getProperty("km.query.timeout.seconds");
        Path script = Files.createTempFile(TempFiles.directory(), "checked-query-fixture-", ".py");
        int initialFiles = TempFiles.liveCount();
        try {
            System.setProperty("km.bin", script.toString());
            System.setProperty("km.query.timeout.seconds", "1");
            for (String mode : Arrays.asList("true", "false", "mismatch", "refuse", "timeout", "duplicate")) {
                System.setProperty("km.query.timeout.seconds", mode.equals("timeout") ? "0.02" : "1.5");
                String program = "#!/usr/bin/env python3\nimport sys,json,pathlib,time\n"
                        + "assert sys.argv[1]=='check-query' and sys.argv[4]=='--answer'\n"
                        + "source=pathlib.Path(sys.argv[2]).read_text(encoding='utf-8')\n"
                        + "query=pathlib.Path(sys.argv[3]).read_text(encoding='utf-8')\n"
                        + "mode='" + mode + "'\n"
                        + "if mode=='timeout': time.sleep(30)\n"
                        + "if mode=='refuse': sys.exit(3)\n"
                        + "value=dict(format='owl-typed-query-publication-v1',accepted=True,source=source,query=query,answer=sys.argv[5]=='true')\n"
                        + "if mode=='mismatch': value['source'] += ' '\n"
                        + "out=json.dumps(value)\n"
                        + "if mode=='duplicate': out=out[:-1]+',\"accepted\":true}'\n"
                        + "print(out)\n";
                Files.write(script, program.getBytes(StandardCharsets.UTF_8));
                Files.setPosixFilePermissions(script, PosixFilePermissions.fromString("rwx------"));
                boolean passes = mode.equals("true") || mode.equals("false");
                try {
                    boolean answer = !mode.equals("false");
                    assertEquals(answer, CheckedQuery.verify(SOURCE, QUERY, answer));
                    assertTrue("Failed mode must throw: " + mode, passes);
                } catch (java.io.IOException expected) {
                    assertFalse("Accepted mode must succeed: " + mode, passes);
                }
                assertEquals("No registered temporary files after " + mode, initialFiles, TempFiles.liveCount());
            }
        } finally {
            if (oldBin == null) System.clearProperty("km.bin"); else System.setProperty("km.bin", oldBin);
            if (oldTimeout == null) System.clearProperty("km.query.timeout.seconds"); else System.setProperty("km.query.timeout.seconds", oldTimeout);
            Files.deleteIfExists(script);
        }
    }
    @Test public void nonfiniteAndNonpositiveBudgetsRefuseBeforeStartingAProcess() throws Exception {
        String oldTimeout=System.getProperty("km.query.timeout.seconds");
        try {
            for(String budget:Arrays.asList("NaN","Infinity","-Infinity","0","-0.1")) {
                System.setProperty("km.query.timeout.seconds",budget);
                assertThrows(IllegalArgumentException.class,()->CheckedQuery.verify(SOURCE,QUERY,true));
            }
        } finally {
            if(oldTimeout==null)System.clearProperty("km.query.timeout.seconds");
            else System.setProperty("km.query.timeout.seconds",oldTimeout);
        }
    }

}
