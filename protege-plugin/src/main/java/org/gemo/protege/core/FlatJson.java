package org.gemo.protege.core;

import java.util.LinkedHashMap;
import java.util.Map;

/**
 * Minimal JSON reader for GeMo's summary file. Nested objects are flattened with dotted keys
 * ({@code {"gm_star":{"axioms":3}}} gives {@code gm_star.axioms -> 3}); arrays are kept as their
 * raw text. Values are returned as Java strings, numbers, booleans or {@code null}.
 */
public final class FlatJson {

    private final String s;
    private int i;

    private FlatJson(String s) {
        this.s = s;
    }

    public static Map<String, Object> parse(String json) {
        FlatJson p = new FlatJson(json);
        Map<String, Object> out = new LinkedHashMap<>();
        p.ws();
        p.object("", out);
        return out;
    }

    private void object(String prefix, Map<String, Object> out) {
        expect('{');
        ws();
        if (peek() == '}') {
            i++;
            return;
        }
        while (true) {
            ws();
            String key = string();
            ws();
            expect(':');
            ws();
            String full = prefix.isEmpty() ? key : prefix + "." + key;
            char c = peek();
            if (c == '{') {
                object(full, out);
            } else if (c == '[') {
                int start = i;
                skipArray();
                out.put(full, s.substring(start, i));
            } else {
                out.put(full, scalar());
            }
            ws();
            char d = s.charAt(i++);
            if (d == '}') {
                return;
            }
            if (d != ',') {
                throw new IllegalArgumentException("Bad JSON at " + (i - 1));
            }
        }
    }

    private void skipArray() {
        int depth = 0;
        do {
            char c = s.charAt(i);
            if (c == '"') {
                string();
                continue;
            }
            if (c == '[' || c == '{') {
                depth++;
            } else if (c == ']' || c == '}') {
                depth--;
            }
            i++;
        } while (depth > 0);
    }

    private Object scalar() {
        char c = peek();
        if (c == '"') {
            return string();
        }
        int start = i;
        while (i < s.length() && ",}] \n\r\t".indexOf(s.charAt(i)) < 0) {
            i++;
        }
        String tok = s.substring(start, i);
        switch (tok) {
            case "true":
                return Boolean.TRUE;
            case "false":
                return Boolean.FALSE;
            case "null":
                return null;
            default:
                if (tok.contains(".") || tok.contains("e") || tok.contains("E")) {
                    return Double.parseDouble(tok);
                }
                return Long.parseLong(tok);
        }
    }

    private String string() {
        expect('"');
        StringBuilder b = new StringBuilder();
        while (true) {
            char c = s.charAt(i++);
            if (c == '"') {
                return b.toString();
            }
            if (c == '\\') {
                char e = s.charAt(i++);
                switch (e) {
                    case 'n': b.append('\n'); break;
                    case 't': b.append('\t'); break;
                    case 'r': b.append('\r'); break;
                    case 'b': b.append('\b'); break;
                    case 'f': b.append('\f'); break;
                    case 'u':
                        b.append((char) Integer.parseInt(s.substring(i, i + 4), 16));
                        i += 4;
                        break;
                    default: b.append(e);
                }
            } else {
                b.append(c);
            }
        }
    }

    private char peek() {
        return s.charAt(i);
    }

    private void expect(char c) {
        if (s.charAt(i) != c) {
            throw new IllegalArgumentException("Expected '" + c + "' at " + i);
        }
        i++;
    }

    private void ws() {
        while (i < s.length() && Character.isWhitespace(s.charAt(i))) {
            i++;
        }
    }
}
