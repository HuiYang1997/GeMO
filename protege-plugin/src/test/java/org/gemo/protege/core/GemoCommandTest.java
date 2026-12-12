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
        Path out = Paths.get("out");
        List<String> cmd = GemoCommand.build(s, Paths.get("o.owl"), Paths.get("s.txt"), out);
        assertEquals(Arrays.asList("conda", "run", "-n", "gemo", "python", "-m", "gemo", "o.owl", "s.txt",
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
    }
}
