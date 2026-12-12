package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;

import java.util.Arrays;
import java.util.Collections;

import org.junit.jupiter.api.Test;

class SignatureFileTest {

    @Test
    void rendersTwoLinesAndDropsDuplicates() {
        String s = SignatureFile.render(Arrays.asList("http://x#A", "http://x#B", "http://x#A"),
                Collections.singletonList("http://x#r"));
        assertEquals("http://x#A http://x#B\nhttp://x#r\n", s);
    }

    @Test
    void emptyRoleLineIsKept() {
        assertEquals("A\n\n", SignatureFile.render(Collections.singletonList("A"), Collections.emptyList()));
    }

    @Test
    void rejectsWhitespaceAndEmptyNames() {
        assertThrows(IllegalArgumentException.class,
                () -> SignatureFile.render(Collections.singletonList("a b"), Collections.emptyList()));
        assertThrows(IllegalArgumentException.class,
                () -> SignatureFile.render(Collections.singletonList(""), Collections.emptyList()));
    }
}
