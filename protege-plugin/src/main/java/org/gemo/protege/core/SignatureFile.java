package org.gemo.protege.core;

import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashSet;
import java.util.List;

/**
 * Renders a signature in the format read by GeMo: the first line holds the concept names, the
 * second line the role names, names separated by single spaces. Names are full IRIs, written as
 * {@code <IRI>} (GeMo removes the first and last character of a name in angle brackets, whatever
 * the IRI): so no IRI is read as GeMo's shorthand owl:Thing / owl:Nothing, and an IRI that
 * begins with U+FEFF is not taken for the byte order mark that GeMo skips at the start of the
 * file. GeMo separates names by the ASCII characters space, tab, form feed and vertical tab only
 * (other Unicode spaces, e.g. U+00A0, may occur in IRIs), and lines by CR / LF.
 */
public final class SignatureFile {

    private SignatureFile() {
    }

    /** True for the characters that separate names or lines in GeMo's signature format. */
    public static boolean isSeparator(char c) {
        return c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f' || c == '\u000B';
    }

    /** Splits text into names at the separators of the signature format. */
    public static List<String> tokens(String text) {
        List<String> out = new ArrayList<>();
        StringBuilder cur = new StringBuilder();
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (isSeparator(c)) {
                if (cur.length() > 0) {
                    out.add(cur.toString());
                    cur.setLength(0);
                }
            } else {
                cur.append(c);
            }
        }
        if (cur.length() > 0) {
            out.add(cur.toString());
        }
        return out;
    }

    /** @throws IllegalArgumentException if a name is empty or contains a separator */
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
                if (isSeparator(n.charAt(i))) {
                    throw new IllegalArgumentException(
                            "The " + kind + " name '" + n + "' contains whitespace, which GeMo's signature format does not allow.");
                }
            }
            out.add("<" + n + ">");
        }
        return String.join(" ", out);
    }
}
