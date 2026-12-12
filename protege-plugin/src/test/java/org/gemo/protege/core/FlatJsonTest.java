package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNull;

import java.util.Map;

import org.junit.jupiter.api.Test;

class FlatJsonTest {

    @Test
    void flattensNestedObjects() {
        Map<String, Object> m = FlatJson.parse(
                "{\"status\": \"ok\", \"time_seconds\": 1.5, \"gm_star\": {\"clauses\": 3, \"x\": null},"
                        + " \"ignored_signature_names\": [\"a\", \"b]\"], \"flag\": true}");
        assertEquals("ok", m.get("status"));
        assertEquals(1.5, m.get("time_seconds"));
        assertEquals(3L, m.get("gm_star.clauses"));
        assertNull(m.get("gm_star.x"));
        assertEquals("[\"a\", \"b]\"]", m.get("ignored_signature_names"));
        assertEquals(Boolean.TRUE, m.get("flag"));
    }

    @Test
    void decodesEscapes() {
        Map<String, Object> m = FlatJson.parse("{\"message\": \"a\\nb \\\"q\\\" \\u00e9\"}");
        assertEquals("a\nb \"q\" \u00e9", m.get("message"));
    }

    @Test
    void emptyObject() {
        assertEquals(0, FlatJson.parse(" {} ").size());
    }
}
