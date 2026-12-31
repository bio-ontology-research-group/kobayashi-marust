package org.bioontology.kobayashimarust.protege;

import org.junit.After;
import org.junit.Assume;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

import java.io.File;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;

import static org.junit.Assert.*;

/**
 * The plugin runs only a {@code km} of its own version.
 *
 * <p>Plugin and executable are two halves of one reasoner. The plugin of
 * 2.1.5 with the executable of 2.1.6 answered "not entailed" for an entailed
 * property range (issue #15), and nothing stopped a user from combining them
 * with {@code -Dkm.bin}, {@code KM_BIN} or a {@code km} on {@code PATH}.
 */
public class VersionCheckTest {

    @Rule
    public TemporaryFolder folder = new TemporaryFolder();

    private String savedBin;
    private String savedAny;

    @Before
    public void save() {
        Assume.assumeFalse(System.getProperty("os.name", "").toLowerCase().startsWith("windows"));
        savedBin = System.getProperty("km.bin");
        savedAny = System.getProperty(KMExecutable.ANY_VERSION_PROPERTY);
    }

    @After
    public void restore() {
        if (savedBin == null) System.clearProperty("km.bin"); else System.setProperty("km.bin", savedBin);
        if (savedAny == null) System.clearProperty(KMExecutable.ANY_VERSION_PROPERTY);
        else System.setProperty(KMExecutable.ANY_VERSION_PROPERTY, savedAny);
    }

    private String stub(String name, String body) throws Exception {
        Path script = folder.newFolder(name).toPath().resolve("km");
        Files.write(script, ("#!/bin/sh\n" + body + "\n").getBytes(StandardCharsets.UTF_8));
        assertTrue(script.toFile().setExecutable(true));
        return script.toAbsolutePath().toString();
    }

    private static String refusal(String path, String pluginVersion) {
        try {
            KMExecutable.requireSameVersion(path, pluginVersion);
            return null;
        } catch (IllegalStateException refused) {
            return refused.getMessage();
        }
    }

    @Test
    public void theSameVersionIsAccepted() throws Exception {
        String km = stub("same", "echo 'km 7.8.9'");
        assertEquals("7.8.9", KMExecutable.reportedVersion(km));
        assertNull(refusal(km, "7.8.9"));
        // Accepted once, not asked again for the same file.
        assertNull(refusal(km, "7.8.9"));
    }

    @Test
    public void anotherVersionIsRefusedWithBothVersionsNamed() throws Exception {
        String km = stub("other", "echo 'km 7.8.8'");
        String message = refusal(km, "7.8.9");
        assertNotNull(message);
        assertTrue(message, message.contains("is version 7.8.8"));
        assertTrue(message, message.contains("this plugin is version 7.8.9"));
        assertTrue(message, message.contains(km));
        assertTrue(message, message.contains("km.bin") && message.contains("KM_BIN"));
        // A newer executable is refused as well as an older one.
        assertNotNull(refusal(stub("newer", "echo 'km 7.9.0'"), "7.8.9"));
    }

    /** Executables before 2.1.6 have no {@code --version}: they print their usage and exit 2. */
    @Test
    public void anExecutableWithoutAVersionIsRefused() throws Exception {
        String km = stub("old", "echo 'usage: km classify [--lines | --json-edges] <ontology>' >&2\n"
                + "echo '       km explain [OPTIONS] <ontology.ofn> subclass <SUB> <SUPER>' >&2\nexit 2");
        assertNull(KMExecutable.reportedVersion(km));
        String message = refusal(km, "7.8.9");
        assertNotNull(message);
        assertTrue(message, message.contains("does not report a version"));
        assertTrue(message, message.contains("this plugin is version 7.8.9"));
    }

    @Test
    public void outputThatOnlyStartsLikeAVersionIsRefused() throws Exception {
        assertNull(KMExecutable.reportedVersion(stub("more", "echo 'km 7.8.9'; echo 'and more'")));
        assertNull(KMExecutable.reportedVersion(stub("silent", "exit 0")));
        assertNull(KMExecutable.reportedVersion(stub("words", "echo 'km is a reasoner'; exit 0")));
        assertNotNull(refusal(stub("silent2", "exit 0"), "7.8.9"));
    }

    @Test
    public void aMissingExecutableIsRefusedWithTheReason() {
        String message = refusal(new File(folder.getRoot(), "no-such-km").getAbsolutePath(), "7.8.9");
        assertNotNull(message);
        assertTrue(message, message.contains("could not ask"));
        assertTrue(message, message.contains("7.8.9"));
    }

    @Test
    public void aDevelopmentBuildOfThePluginChecksNothing() throws Exception {
        assertNull(refusal(stub("dev", "echo 'km 0.0.1'"), "dev"));
    }

    /** The whole path: the plugin's own lookup refuses a foreign executable set with km.bin. */
    @Test
    public void resolveRefusesAForeignExecutable() throws Exception {
        Assume.assumeFalse("dev".equals(KMExecutable.pluginVersion()));
        System.setProperty("km.bin", stub("foreign", "echo 'km 0.0.1'"));
        System.clearProperty(KMExecutable.ANY_VERSION_PROPERTY);
        try {
            KMExecutable.resolve();
            fail("a km of version 0.0.1 was accepted by plugin " + KMExecutable.pluginVersion());
        } catch (IllegalStateException refused) {
            assertTrue(refused.getMessage(), refused.getMessage().contains("is version 0.0.1"));
        }
        // The development switch takes it.
        System.setProperty(KMExecutable.ANY_VERSION_PROPERTY, "true");
        assertEquals(System.getProperty("km.bin"), KMExecutable.resolve());
    }

    /** The executable the tests run with is of the plugin's version. */
    @Test
    public void theTestExecutableHasThePluginVersion() throws Exception {
        Assume.assumeNotNull(savedBin);
        Assume.assumeTrue(new File(savedBin).canExecute());
        Assume.assumeFalse("dev".equals(KMExecutable.pluginVersion()));
        assertEquals(KMExecutable.pluginVersion(), KMExecutable.reportedVersion(savedBin));
        System.clearProperty(KMExecutable.ANY_VERSION_PROPERTY);
        assertEquals(savedBin, KMExecutable.resolve());
    }
}
