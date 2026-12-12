package org.gemo.protege.core;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStream;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.stream.Collectors;

/**
 * Runs an external command and streams its output lines to a listener. Can be cancelled from any
 * thread; cancellation also terminates child processes (GeMo starts Java sub-processes).
 */
public final class ProcessRunner {

    public interface LineListener {
        void onLine(String line);
    }

    public static final class Result {
        public final int exitCode;
        public final boolean cancelled;
        public final boolean timedOut;

        Result(int exitCode, boolean cancelled, boolean timedOut) {
            this.exitCode = exitCode;
            this.cancelled = cancelled;
            this.timedOut = timedOut;
        }
    }

    private final List<String> command;
    private final Path workingDir;
    private final Map<String, String> extraEnv;
    private final AtomicBoolean cancelled = new AtomicBoolean();
    private volatile Process process;

    public ProcessRunner(List<String> command, Path workingDir, Map<String, String> extraEnv) {
        this.command = new ArrayList<>(command);
        this.workingDir = workingDir;
        this.extraEnv = extraEnv;
    }

    /**
     * Runs the command and waits for it. {@code hardLimitSeconds > 0} kills the process tree after
     * that many seconds (a safety net on top of GeMo's own --timeout).
     */
    public Result run(LineListener listener, long hardLimitSeconds) throws IOException, InterruptedException {
        if (cancelled.get()) {
            return new Result(-1, true, false);
        }
        ProcessBuilder pb = new ProcessBuilder(command);
        if (workingDir != null) {
            pb.directory(workingDir.toFile());
        }
        if (extraEnv != null) {
            pb.environment().putAll(extraEnv);
        }
        pb.environment().put("PYTHONUNBUFFERED", "1");
        pb.environment().put("PYTHONIOENCODING", "utf-8");
        pb.redirectErrorStream(true);
        Process p = pb.start();
        process = p;
        if (cancelled.get()) {
            cancel();
        }
        p.getOutputStream().close();
        Thread pump = pump(p.getInputStream(), listener);
        boolean timedOut = false;
        try {
            if (hardLimitSeconds > 0) {
                if (!p.waitFor(hardLimitSeconds, TimeUnit.SECONDS)) {
                    timedOut = true;
                    killTree(p);
                    p.waitFor();
                }
            } else {
                p.waitFor();
            }
            pump.join(5000);
        } catch (InterruptedException e) {
            cancel();
            throw e;
        }
        return new Result(p.exitValue(), cancelled.get(), timedOut);
    }

    public void cancel() {
        cancelled.set(true);
        Process p = process;
        if (p != null) {
            Thread t = new Thread(() -> killTree(p), "gemo-cancel");
            t.setDaemon(true);
            t.start();
        }
    }

    public boolean isCancelled() {
        return cancelled.get();
    }

    private static void killTree(Process p) {
        List<ProcessHandle> handles = p.descendants().collect(Collectors.toList());
        handles.add(p.toHandle());
        for (ProcessHandle h : handles) {
            h.destroy();
        }
        try {
            Thread.sleep(1500);
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        }
        for (ProcessHandle h : handles) {
            if (h.isAlive()) {
                h.destroyForcibly();
            }
        }
    }

    private static Thread pump(InputStream in, LineListener listener) {
        Thread t = new Thread(() -> {
            try (BufferedReader r = new BufferedReader(new InputStreamReader(in, StandardCharsets.UTF_8))) {
                String line;
                while ((line = r.readLine()) != null) {
                    listener.onLine(line);
                }
            } catch (IOException e) {
                listener.onLine("[plugin] lost process output: " + e.getMessage());
            }
        }, "gemo-output");
        t.setDaemon(true);
        t.start();
        return t;
    }
}
