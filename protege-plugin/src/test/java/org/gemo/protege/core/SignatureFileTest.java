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
        assertEquals("<http://x#A> <http://x#B>\n<http://x#r>\n", s);
    }

    @Test
    void emptyRoleLineIsKept() {
        assertEquals("<A>\n\n", SignatureFile.render(Collections.singletonList("A"), Collections.emptyList()));
    }

    @Test
    void aLeadingByteOrderMarkCharacterStaysPartOfTheName() {
        // io-api-plugin#15 (round 4): GeMo skips U+FEFF at the start of the file
        String s = SignatureFile.render(Arrays.asList("\uFEFFA", "urn:B"), Collections.emptyList());
        assertEquals("<\uFEFFA> <urn:B>\n\n", s);
    }

    @Test
    void rejectsWhitespaceAndEmptyNames() {
        assertThrows(IllegalArgumentException.class,
                () -> SignatureFile.render(Collections.singletonList("a b"), Collections.emptyList()));
        assertThrows(IllegalArgumentException.class,
                () -> SignatureFile.render(Collections.singletonList(""), Collections.emptyList()));
    }
}
