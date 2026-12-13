package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.io.File;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.Arrays;
import java.util.Collections;
import java.util.List;
import java.util.Map;

import org.junit.jupiter.api.Test;

class GemoCommandTest {

    @Test
    void buildsTheFullCommand() {
        GemoSettings s = new GemoSettings();
        s.python = "conda run -n gemo python";
        s.timeoutSeconds = 30;
        s.deductiveModule = true;
        s.generalModule = true;
        Path out = Paths.get("out").toAbsolutePath();
        List<String> cmd = GemoCommand.build(s, Paths.get("o.owl"), Paths.get("s.txt"), Paths.get("out"));
        assertEquals(Arrays.asList("conda", "run", "-n", "gemo", "python", "-m", "gemo",
                Paths.get("o.owl").toAbsolutePath().toString(), Paths.get("s.txt").toAbsolutePath().toString(),
                "--output", out.resolve("gmStar.owl").toString(),
                "--deductive-module", out.resolve("dm.owl").toString(),
                "--general-module", out.resolve("gm.owl").toString(),
                "--summary", out.resolve("summary.json").toString(),
                "--timeout", "30"), cmd);
    }

    @Test
    void optionalPartsAreLeftOut() {
        GemoSettings s = new GemoSettings();
        s.deductiveModule = false;
        s.timeoutSeconds = 0;
        List<String> cmd = GemoCommand.build(s, Paths.get("o.owl"), Paths.get("s.txt"), Paths.get("out"));
        assertFalse(cmd.contains("--deductive-module"));
        assertFalse(cmd.contains("--general-module"));
        assertFalse(cmd.contains("--timeout"));
        assertTrue(cmd.contains("--summary"));
    }

    @Test
    void gemoHomeIsPrependedToPythonPath() {
        GemoSettings s = new GemoSettings();
        s.gemoHome = "/opt/GeMo";
        Map<String, String> env = GemoCommand.environment(s, Collections.singletonMap("PYTHONPATH", "/x"));
        assertEquals("/opt/GeMo" + File.pathSeparator + "/x", env.get("PYTHONPATH"));
        assertTrue(GemoCommand.environment(new GemoSettings(), Collections.emptyMap()).isEmpty());
        // a relative GeMo home is made absolute: the process runs in another directory
        s.gemoHome = "rel/GeMo";
        assertEquals(new File("rel/GeMo").getAbsolutePath(),
                GemoCommand.environment(s, Collections.emptyMap()).get("PYTHONPATH"));
    }

    @Test
    void everyPathInTheCommandIsAbsolute() {
        GemoSettings s = new GemoSettings();
        s.generalModule = true;
        List<String> cmd = GemoCommand.build(s, Paths.get("o.owl"), Paths.get("s.txt"), Paths.get("job/out"));
        for (int i = 3; i < cmd.size(); i++) {
            if (!cmd.get(i).startsWith("--") && !cmd.get(i - 1).equals("--timeout")) {
                assertTrue(Paths.get(cmd.get(i)).isAbsolute(), cmd.get(i));
            }
        }
    }

    @Test
    void aRelativeInterpreterPathIsMadeAbsolute(@org.junit.jupiter.api.io.TempDir Path dir) throws Exception {
        Path base = java.nio.file.Files.createDirectories(Paths.get("target"));
        Path rel = java.nio.file.Files.createTempFile(base, "python", "");
        try {
            assertEquals(Collections.singletonList(rel.toAbsolutePath().toString()),
                    GemoCommand.splitInterpreter(rel.toString()));
            assertEquals(Arrays.asList("python3"), GemoCommand.splitInterpreter("python3"));
        } finally {
            java.nio.file.Files.deleteIfExists(rel);
        }
    }

    @Test
    void aRelativeInterpreterPathWithArgumentsIsMadeAbsolute() throws Exception {
        Path base = java.nio.file.Files.createDirectories(Paths.get("target"));
        Path dir = java.nio.file.Files.createTempDirectory(base, "venv dir-");
        Path python = java.nio.file.Files.createFile(dir.resolve("python"));
        try {
            String abs = python.toAbsolutePath().toString();
            Path plain = java.nio.file.Files.createTempFile(base, "python", "");
            try {
                assertEquals(Arrays.asList(new File("./" + plain).getAbsolutePath(), "-u"),
                        GemoCommand.splitInterpreter("./" + plain + " -u"));
            } finally {
                java.nio.file.Files.deleteIfExists(plain);
            }
            // a path with a space, quoted, followed by arguments
            assertEquals(Arrays.asList(abs, "-X", "utf8"),
                    GemoCommand.splitInterpreter("\"" + python + "\" -X utf8"));
            assertEquals(Arrays.asList(abs, "-c", "a b"),
                    GemoCommand.splitInterpreter("'" + python + "' -c 'a b'"));
            // unquoted, as a whole
            assertEquals(Collections.singletonList(abs), GemoCommand.splitInterpreter(python.toString()));
            // bare command names are left to the PATH lookup
            assertEquals(Arrays.asList("py", "-3"), GemoCommand.splitInterpreter("py -3"));
            assertEquals(Arrays.asList("conda", "run", "-n", "gemo", "python"),
                    GemoCommand.splitInterpreter("  conda run  -n gemo python "));
            org.junit.jupiter.api.Assertions.assertThrows(IllegalArgumentException.class,
                    () -> GemoCommand.splitInterpreter("\"" + python + " -u"));
            GemoSettings s = new GemoSettings();
            s.python = "'unterminated";
            org.junit.jupiter.api.Assertions.assertThrows(IllegalArgumentException.class, s::validate);
        } finally {
            java.nio.file.Files.deleteIfExists(python);
            java.nio.file.Files.deleteIfExists(dir);
        }
    }

    @Test
    void pathsFollowSymbolicLinksLikeTheFileSystem(@org.junit.jupiter.api.io.TempDir Path dir) throws Exception {
        org.junit.jupiter.api.Assumptions.assumeTrue(!System.getProperty("os.name").toLowerCase().contains("win"));
        Path target = java.nio.file.Files.createDirectories(dir.resolve("x/sub"));
        Path w = java.nio.file.Files.createDirectories(dir.resolve("w"));
        java.nio.file.Files.createSymbolicLink(w.resolve("via"), target);
        java.nio.file.Files.createFile(dir.resolve("x/o.owl"));
        java.nio.file.Files.createDirectories(dir.resolve("x/GeMo"));
        // existing: the real path; w/via/.. is x, not w
        assertEquals(dir.resolve("x/o.owl").toRealPath(), GemoCommand.absolute(w.resolve("via/../o.owl")));
        // not existing: absolute, the ".." left to the file system
        assertEquals(w.resolve("via/../out"), GemoCommand.absolute(w.resolve("via/../out")));
        GemoSettings s = new GemoSettings();
        s.gemoHome = w.resolve("via/../GeMo").toString();
        assertEquals(dir.resolve("x/GeMo").toRealPath().toString(),
                GemoCommand.environment(s, Collections.emptyMap()).get("PYTHONPATH"));
        List<String> cmd = GemoCommand.build(s, w.resolve("via/../o.owl"), Paths.get("s.txt"), Paths.get("out"));
        assertTrue(cmd.contains(dir.resolve("x/o.owl").toRealPath().toString()), cmd.toString());
    }

    /** Round 7 (io#24): the settings accept only time limits that GeMo accepts. */
    @Test
    void timeLimitAboveTheLargestIsRefused() {
        GemoSettings s = new GemoSettings();
        s.timeoutSeconds = GemoSettings.MAX_TIMEOUT_SECONDS;
        s.validate();
        s.timeoutSeconds = GemoSettings.MAX_TIMEOUT_SECONDS + 1;
        org.junit.jupiter.api.Assertions.assertThrows(IllegalArgumentException.class, s::validate);
    }
}
