package org.gemo.protege.core;

/** User options for a GeMo run. */
public final class GemoSettings {

    /** Python interpreter used to run {@code python -m gemo}. */
    public String python = "python3";
    /**
     * Directory of a GeMo checkout (contains the {@code gemo} package). Empty: GeMo must be
     * installed into the interpreter, e.g. with {@code pip install .}.
     */
    public String gemoHome = "";
    /** Overall time limit in seconds (0 = none). */
    public int timeoutSeconds = 600;
    /** Also compute the deductive module dm. */
    public boolean deductiveModule = true;
    /** Also write the general module gm (before the optimisations Op1/Op2). */
    public boolean generalModule = false;

    public GemoSettings copy() {
        GemoSettings s = new GemoSettings();
        s.python = python;
        s.gemoHome = gemoHome;
        s.timeoutSeconds = timeoutSeconds;
        s.deductiveModule = deductiveModule;
        s.generalModule = generalModule;
        return s;
    }

    /** @throws IllegalArgumentException with a user-readable message */
    public void validate() {
        if (python == null || python.trim().isEmpty()) {
            throw new IllegalArgumentException("Please set the Python interpreter (e.g. python3).");
        }
        GemoCommand.splitInterpreter(python);  // rejects an unterminated quote
        if (timeoutSeconds < 0) {
            throw new IllegalArgumentException("The time limit must not be negative.");
        }
        if (gemoHome != null && !gemoHome.trim().isEmpty()) {
            java.io.File pkg = new java.io.File(gemoHome.trim(), "gemo");
            if (!new java.io.File(pkg, "__init__.py").isFile()) {
                throw new IllegalArgumentException("'" + gemoHome + "' is not a GeMo checkout (no gemo/__init__.py).");
            }
        }
    }
}
