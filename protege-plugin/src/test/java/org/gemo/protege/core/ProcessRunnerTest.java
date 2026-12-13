package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertFalse;
import static org.junit.jupiter.api.Assertions.assertTrue;
import static org.junit.jupiter.api.Assumptions.assumeTrue;

import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

/** io-api-plugin#15 (round 5): cancellation must also stop children started during termination. */
class ProcessRunnerTest {

    @Test
    void cancellationStopsChildrenStartedWhileTheTreeIsStopped(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").startsWith("Windows") && Files.isExecutable(Path.of("/bin/sh")));
        Path pids = dir.resolve("pids");
        // a wrapper that ignores SIGTERM and keeps starting children (as a launcher starting the
        // interpreter while it is being stopped would)
        String script = "trap '' TERM; echo started; while true; do sleep 60 & echo $! >> '" + pids + "'; sleep 0.1; done";
        ProcessRunner runner = new ProcessRunner(Arrays.asList("/bin/sh", "-c", script), dir, null);
        Thread t = new Thread(() -> {
            try {
                Thread.sleep(1000);
            } catch (InterruptedException e) {
                return;
            }
            runner.cancel();
        });
        t.start();
        ProcessRunner.Result r = runner.run(line -> { }, 120);
        t.join();
        assertTrue(r.cancelled);
        List<String> started = new ArrayList<>(Files.readAllLines(pids, StandardCharsets.UTF_8));
        assertFalse(started.isEmpty());
        Thread.sleep(300);
        List<Long> alive = new ArrayList<>();
        for (String pid : started) {
            ProcessHandle.of(Long.parseLong(pid.trim())).filter(ProcessHandle::isAlive).ifPresent(h -> alive.add(h.pid()));
        }
        for (Long pid : alive) {
            ProcessHandle.of(pid).ifPresent(ProcessHandle::destroyForcibly);
        }
        assertTrue(alive.isEmpty(), "children left running: " + alive);
    }

    /** Round 6 (io#22): an interrupted run returns only once the process tree is stopped. */
    @Test
    void interruptedRunReturnsOnceTheTreeIsStopped(@TempDir Path dir) throws Exception {
        assumeTrue(!System.getProperty("os.name").startsWith("Windows") && Files.isExecutable(Path.of("/bin/sh")));
        Path pid = dir.resolve("pid");
        // ignores SIGTERM (inherited by the exec'd sleep): stopping it takes the forced kill, 1.5 s later
        String script = "trap '' TERM; echo $$ > '" + pid + "'; exec sleep 600";
        ProcessRunner runner = new ProcessRunner(Arrays.asList("/bin/sh", "-c", script), dir, null);
        java.util.concurrent.atomic.AtomicReference<Throwable> thrown = new java.util.concurrent.atomic.AtomicReference<>();
        Thread t = new Thread(() -> {
            try {
                runner.run(line -> { }, 0);
            } catch (Throwable e) {
                thrown.set(e);
            }
        });
        t.start();
        for (int i = 0; i < 100 && !(Files.exists(pid) && Files.size(pid) > 0); i++) {
            Thread.sleep(100);
        }
        long p = Long.parseLong(new String(Files.readAllBytes(pid), StandardCharsets.UTF_8).trim());
        t.interrupt();
        t.join(30000);
        boolean alive = ProcessHandle.of(p).map(ProcessHandle::isAlive).orElse(false);
        ProcessHandle.of(p).ifPresent(ProcessHandle::destroyForcibly);
        assertTrue(thrown.get() instanceof InterruptedException, String.valueOf(thrown.get()));
        assertFalse(alive, "the process outlived the interrupted run");
    }
}
