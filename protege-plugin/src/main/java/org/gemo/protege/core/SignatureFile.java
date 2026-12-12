package org.gemo.protege.core;

import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashSet;
import java.util.List;

/**
 * Renders a signature in the format read by GeMo: the first line holds the concept names, the
 * second line the role names, names separated by single spaces. Names are full IRIs.
 */
public final class SignatureFile {

    private SignatureFile() {
    }

    /** @throws IllegalArgumentException if a name is empty or contains whitespace */
    public static String render(Collection<String> concepts, Collection<String> roles) {
        return line(concepts, "concept") + "\n" + line(roles, "role") + "\n";
    }

    private static String line(Collection<String> names, String kind) {
        List<String> out = new ArrayList<>();
        for (String n : new LinkedHashSet<>(names)) {
            if (n == null || n.isEmpty()) {
                throw new IllegalArgumentException("Empty " + kind + " name in the signature.");
            }
            for (int i = 0; i < n.length(); i++) {
                if (Character.isWhitespace(n.charAt(i))) {
                    throw new IllegalArgumentException(
                            "The " + kind + " name '" + n + "' contains whitespace, which GeMo's signature format does not allow.");
                }
            }
            out.add(n);
        }
        return String.join(" ", out);
    }
}
