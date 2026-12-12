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

    public static List<String> build(GemoSettings s, Path ontology, Path signature, Path outDir) {
        List<String> cmd = new ArrayList<>();
        cmd.addAll(splitInterpreter(s.python.trim()));
        cmd.add("-m");
        cmd.add("gemo");
        cmd.add(ontology.toString());
        cmd.add(signature.toString());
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
            String home = s.gemoHome.trim();
            String old = current == null ? null : current.get("PYTHONPATH");
            env.put("PYTHONPATH", old == null || old.isEmpty() ? home : home + java.io.File.pathSeparator + old);
        }
        return env;
    }

    /** Allows interpreters such as {@code "py -3"} or {@code "conda run -n x python"}. */
    static List<String> splitInterpreter(String python) {
        List<String> parts = new ArrayList<>();
        if (new java.io.File(python).exists()) {
            parts.add(python); // a path that may contain spaces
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
