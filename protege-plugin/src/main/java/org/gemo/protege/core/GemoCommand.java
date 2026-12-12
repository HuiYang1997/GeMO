package org.gemo.protege.core;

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
        outDir = outDir.toAbsolutePath().normalize();
        List<String> cmd = new ArrayList<>();
        cmd.addAll(splitInterpreter(s.python.trim()));
        cmd.add("-m");
        cmd.add("gemo");
        cmd.add(ontology.toAbsolutePath().normalize().toString());
        cmd.add(signature.toAbsolutePath().normalize().toString());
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
            String home = new java.io.File(s.gemoHome.trim()).getAbsolutePath();
            String old = current == null ? null : current.get("PYTHONPATH");
            env.put("PYTHONPATH", old == null || old.isEmpty() ? home : home + java.io.File.pathSeparator + old);
        }
        return env;
    }

    /**
     * Allows interpreters such as {@code "py -3"} or {@code "conda run -n x python"}. An existing
     * file given by a path is made absolute (the process runs in another working directory); a
     * bare command name is left to the PATH lookup.
     */
    static List<String> splitInterpreter(String python) {
        List<String> parts = new ArrayList<>();
        java.io.File f = new java.io.File(python);
        if (f.exists()) {
            // a path that may contain spaces
            boolean isPath = python.indexOf('/') >= 0 || python.indexOf(java.io.File.separatorChar) >= 0;
            parts.add(isPath ? f.getAbsolutePath() : python);
            return parts;
        }
        for (String p : python.split("\\s+")) {
            if (!p.isEmpty()) {
                parts.add(p);
            }
        }
        return parts;
    }
}
