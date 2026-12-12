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
}
