package org.bioontology.kobayashimarust.protege;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;

import org.junit.Test;

/**
 * The plugin never runs km in anytime mode: limits found in the environment
 * of Protégé are removed, so no partial answer can reach the OWL API.
 */
public class AnytimeLimitsStrippedTest {
    @Test
    public void limitsAreRemovedFromTheEnvironmentOfKm() {
        ProcessBuilder builder = new ProcessBuilder("km");
        builder.environment().put("KM_TIME_LIMIT", "1");
        builder.environment().put("KM_MEMORY_LIMIT", "1");
        builder.environment().put("KM_ROUTE", "auto");
        NativeProcessTree.prepareEnvironment(builder);
        assertFalse(builder.environment().containsKey("KM_TIME_LIMIT"));
        assertFalse(builder.environment().containsKey("KM_MEMORY_LIMIT"));
        assertEquals("auto", builder.environment().get("KM_ROUTE"));
    }
}
