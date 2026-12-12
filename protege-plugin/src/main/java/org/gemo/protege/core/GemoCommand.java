package org.gemo.protege.core;

import java.io.File;
import java.io.IOException;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

/** Builds the command line of the GeMo end-to-end program {@code python -m gemo}. */
public final class GemoCommand {

    public static final String GM_STAR = "gmStar.owl";
    public static final String DM = "dm.owl";
    public static final String GM = "gm.owl";
    public static final String SUMMARY = "summary.json";

    private GemoCommand() {
    }

    /**
     * The command line. Every path in it is absolute (relative ones are resolved against the
     * current directory of this JVM), because the process runs in another working directory.
     */
    public static List<String> build(GemoSettings s, Path ontology, Path signature, Path outDir) {
        outDir = absolute(outDir);
        List<String> cmd = new ArrayList<>();
        cmd.addAll(splitInterpreter(s.python.trim()));
        cmd.add("-m");
        cmd.add("gemo");
        cmd.add(absolute(ontology).toString());
        cmd.add(absolute(signature).toString());
        cmd.add("--output");
        cmd.add(outDir.resolve(GM_STAR).toString());
        if (s.deductiveModule) {
            cmd.add("--deductive-module");
            cmd.add(outDir.resolve(DM).toString());
        }
        if (s.generalModule) {
            cmd.add("--general-module");
            cmd.add(outDir.resolve(GM).toString());
        }
        cmd.add("--summary");
        cmd.add(outDir.resolve(SUMMARY).toString());
        if (s.timeoutSeconds > 0) {
            cmd.add("--timeout");
            cmd.add(Integer.toString(s.timeoutSeconds));
        }
        return cmd;
    }

    /** Environment additions: put the GeMo checkout on PYTHONPATH when one is configured. */
    public static Map<String, String> environment(GemoSettings s, Map<String, String> current) {
        Map<String, String> env = new HashMap<>();
        if (s.gemoHome != null && !s.gemoHome.trim().isEmpty()) {
            // the real path: Python's site module normalises sys.path entries lexically
            String home = absolute(Path.of(s.gemoHome.trim())).toString();
            String old = current == null ? null : current.get("PYTHONPATH");
            env.put("PYTHONPATH", old == null || old.isEmpty() ? home : home + java.io.File.pathSeparator + old);
        }
        return env;
    }

    /**
     * An absolute path that names the same file as {@code p} does for this JVM: the real path of
     * an existing file, otherwise {@code p} made absolute without lexical normalisation (which
     * would be wrong after a symbolic link: {@code link/..} is the parent of the link's target).
     */
    public static Path absolute(Path p) {
        try {
            return p.toRealPath();
        } catch (IOException e) {
            return p.toAbsolutePath();
        }
    }

    /**
     * The interpreter command: an executable followed by arguments, as in {@code "py -3"},
     * {@code "./venv/bin/python -u"} or {@code "conda run -n x python"}. Words are separated by
     * white space; a word may be quoted with {@code "} or {@code '} (a path that contains
     * spaces). An unquoted string that names an existing file as a whole is that file. An
     * executable given by a path is made absolute (resolved against the current directory of
     * this JVM: the process runs in another working directory); a bare command name is left to
     * the PATH lookup. The arguments are kept as they are.
     *
     * @throws IllegalArgumentException for an unterminated quote or an empty command
     */
    static List<String> splitInterpreter(String python) {
        String text = python.trim();
        List<String> parts = new ArrayList<>();
        if (!text.isEmpty() && isPath(text) && new File(text).isFile()) {
            // a path that may contain spaces
            parts.add(new File(text).getAbsolutePath());
            return parts;
        }
        parts = words(text);
        if (parts.isEmpty()) {
            throw new IllegalArgumentException("Please set the Python interpreter (e.g. python3).");
        }
        if (isPath(parts.get(0))) {
            parts.set(0, new File(parts.get(0)).getAbsolutePath());
        }
        return parts;
    }

    private static boolean isPath(String word) {
        return word.indexOf('/') >= 0 || word.indexOf(File.separatorChar) >= 0;
    }

    /** Splits at white space outside quotes; quotes are removed. */
    private static List<String> words(String text) {
        List<String> out = new ArrayList<>();
        StringBuilder cur = new StringBuilder();
        boolean inWord = false;
        char quote = 0;
        for (int i = 0; i < text.length(); i++) {
            char c = text.charAt(i);
            if (quote != 0) {
                if (c == quote) {
                    quote = 0;
                } else {
                    cur.append(c);
                }
            } else if (c == '"' || c == '\'') {
                quote = c;
                inWord = true;
            } else if (Character.isWhitespace(c)) {
                if (inWord) {
                    out.add(cur.toString());
                    cur.setLength(0);
                    inWord = false;
                }
            } else {
                cur.append(c);
                inWord = true;
            }
        }
        if (quote != 0) {
            throw new IllegalArgumentException("Unterminated quote in the Python interpreter command: " + text);
        }
        if (inWord) {
            out.add(cur.toString());
        }
        return out;
    }
}
