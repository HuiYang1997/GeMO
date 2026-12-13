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
import java.util.concurrent.CompletableFuture;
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
    private Process process;   // guarded by this
    private volatile Thread killer;   // the thread of cancel() that stops the process tree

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
        // a fixed string-hash seed (GeMo's results do not depend on it; with it, every run of the
        // same input also takes the same course inside the interpreter)
        pb.environment().putIfAbsent("PYTHONHASHSEED", "0");
        pb.redirectErrorStream(true);
        if (cancelled.get()) {
            return new Result(-1, true, false);
        }
        Process p = pb.start();
        if (!register(p)) {
            return new Result(p.waitFor(), true, false);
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
            // a cancelled run returns once the whole tree is stopped (its files are then removed)
            Thread k = killer;
            if (k != null) {
                k.join();
            }
        } catch (InterruptedException e) {
            // the process tree is stopped before the interruption is passed on (the caller then
            // removes the run's files): cancel() stops it in its own thread, waited for here
            cancel();
            Thread k = killer;
            while (k != null && k.isAlive()) {
                try {
                    k.join();
                } catch (InterruptedException again) {
                    // keep waiting; the interruption is passed on below
                }
            }
            throw e;
        }
        return new Result(p.exitValue(), cancelled.get(), timedOut);
    }

    // Either cancel() sees the process or Cancel won during start() and we
    // stop the tree here, before any stream setup (which can itself fail).
    // The UI never waits on the lock for start() or termination.
    boolean register(Process p) {
        synchronized (this) {
            if (!cancelled.get()) {
                process = p;
                return true;
            }
        }
        killTree(p);
        return false;
    }

    public synchronized void cancel() {
        cancelled.set(true);
        Process p = process;
        if (p != null && killer == null) {
            Thread t = new Thread(() -> killTree(p), "gemo-cancel");
            t.setDaemon(true);
            killer = t;
            t.start();
        }
    }

    public boolean isCancelled() {
        return cancelled.get();
    }

    /**
     * Stops the process and all its descendants. Process.descendants() is a snapshot, and a
     * process may start children while the tree is being stopped (e.g. a wrapper script starting
     * the interpreter, or a process that ignores SIGTERM); a child whose parent has died is no
     * longer found as a descendant of the root. So the descendants are stopped first, round after
     * round while the root lives (a process started meanwhile is found in the next round); then
     * the root is asked to stop, and finally forced together with the descendants it has started
     * in the meantime, found just before. (Only a process that starts a child at the very moment
     * it is killed can escape; a process group or job object, which Java cannot create, would
     * be needed for that.)
     */
    static void killTree(Process p) {
        ProcessHandle root = p.toHandle();
        for (int round = 0; round < 50 && root.isAlive(); round++) {
            List<ProcessHandle> alive = liveDescendants(root);
            if (alive.isEmpty()) {
                break;
            }
            stop(alive);
        }
        root.destroy();
        try {
            root.onExit().get(1500, TimeUnit.MILLISECONDS);
        } catch (java.util.concurrent.TimeoutException | java.util.concurrent.ExecutionException e) {
            // forced below
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        }
        List<ProcessHandle> last = liveDescendants(root);
        root.destroyForcibly();
        stop(last);
        try {
            root.onExit().get(1500, TimeUnit.MILLISECONDS);
        } catch (Exception e) {
            // not reaped in time
        }
    }

    private static List<ProcessHandle> liveDescendants(ProcessHandle h) {
        return h.descendants().filter(ProcessHandle::isAlive).collect(Collectors.toList());
    }

    /** destroy(), up to 1.5 s for the processes to exit, then destroyForcibly() what is left. */
    private static void stop(List<ProcessHandle> handles) {
        for (ProcessHandle h : handles) {
            h.destroy();
        }
        try {
            CompletableFuture.allOf(handles.stream().map(ProcessHandle::onExit).toArray(CompletableFuture[]::new))
                    .get(1500, TimeUnit.MILLISECONDS);
        } catch (java.util.concurrent.TimeoutException | java.util.concurrent.ExecutionException e) {
            // forced below
        } catch (InterruptedException e) {
            Thread.currentThread().interrupt();
        }
        for (ProcessHandle h : handles) {
            if (h.isAlive()) {
                h.destroyForcibly();
            }
        }
        for (ProcessHandle h : handles) {
            try {
                h.onExit().get(1500, TimeUnit.MILLISECONDS);
            } catch (Exception e) {
                // not reaped in time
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
