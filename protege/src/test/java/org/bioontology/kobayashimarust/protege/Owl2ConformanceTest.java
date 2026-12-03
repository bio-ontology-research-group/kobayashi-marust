package org.bioontology.kobayashimarust.protege;

import org.junit.BeforeClass;
import org.junit.Test;

import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.*;

import static org.junit.Assert.*;

/**
 * The W3C OWL 2 test cases (approved, proposed and unlabelled; species DL,
 * direct semantics; not the "extra credit" tests) through the plugin's
 * OWLReasoner: {@code isConsistent} and {@code isEntailed}.
 *
 * <p>Fails on any answer that contradicts a test, and on any test in
 * {@code conformance/owl2/expected-plugin.txt} (the tests the plugin passed
 * when the list was made) that no longer passes. A refusal of a test outside
 * that list is allowed: KM declines what it cannot decide.
 */
public class Owl2ConformanceTest {

    static final File ROOT = new File("../conformance/owl2");

    @BeforeClass
    public static void setUp() {
        HermitDifferentialTest.locateKm();
    }

    @Test
    public void noWrongAnswerAndNoRegression() throws Exception {
        File cases = new File(ROOT, "cases");
        assertTrue("missing " + cases, cases.isDirectory());
        Set<String> expected = new TreeSet<>();
        for (String line : Files.readAllLines(new File(ROOT, "expected-plugin.txt").toPath(), StandardCharsets.UTF_8)) {
            if (!line.isEmpty() && !line.startsWith("#")) expected.add(line.trim());
        }
        List<Owl2Conformance.Row> rows = Owl2Conformance.run(cases, new KMReasonerFactory(), 60,
                status -> !status.equals("Extracredit"));
        List<String> wrong = new ArrayList<>();
        Set<String> passed = new TreeSet<>();
        for (Owl2Conformance.Row r : rows) {
            String key = r.test + " " + r.kind;
            if (r.outcome.equals("fail")) wrong.add(key + ": " + r.detail);
            if (r.outcome.equals("pass")) passed.add(key);
        }
        assertTrue("answers that contradict the W3C tests: " + wrong, wrong.isEmpty());
        Set<String> lost = new TreeSet<>(expected);
        lost.removeAll(passed);
        assertTrue("tests that passed before and no longer pass: " + lost, lost.isEmpty());
    }
}
