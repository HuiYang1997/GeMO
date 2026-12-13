package org.gemo.protege;

import java.awt.BorderLayout;
import java.awt.FlowLayout;
import java.awt.Font;
import java.awt.GridBagConstraints;
import java.awt.GridBagLayout;
import java.awt.GridLayout;
import java.awt.Insets;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;

import javax.swing.BorderFactory;
import javax.swing.DefaultListModel;
import javax.swing.JButton;
import javax.swing.JCheckBox;
import javax.swing.JFileChooser;
import javax.swing.JLabel;
import javax.swing.JList;
import javax.swing.JOptionPane;
import javax.swing.JPanel;
import javax.swing.JScrollPane;
import javax.swing.JSpinner;
import javax.swing.JSplitPane;
import javax.swing.JTabbedPane;
import javax.swing.JTextArea;
import javax.swing.JTextField;
import javax.swing.SpinnerNumberModel;
import javax.swing.SwingWorker;

import org.gemo.protege.core.EntityLookup;
import org.gemo.protege.core.GemoJob;
import org.gemo.protege.core.GemoSettings;
import org.gemo.protege.core.SafeSave;
import org.gemo.protege.core.SignatureFile;
import org.protege.editor.core.prefs.Preferences;
import org.protege.editor.core.prefs.PreferencesManager;
import org.protege.editor.owl.OWLEditorKit;
import org.protege.editor.owl.model.OWLModelManager;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.StringDocumentSource;
import org.semanticweb.owlapi.model.AddAxiom;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyChange;
import org.semanticweb.owlapi.model.OWLOntologyID;
import org.semanticweb.owlapi.model.OWLOntologyManager;

/**
 * The GeMo user interface: signature editor, options, run/cancel, log and result tabs. Used by the
 * view component and by the Tools menu dialog.
 */
public final class GemoPanel extends JPanel {

    private static final long serialVersionUID = 1L;
    private static final String PREFS = "org.gemo.protege";

    private final OWLEditorKit editorKit;

    private final DefaultListModel<String> concepts = new DefaultListModel<>();
    private final DefaultListModel<String> roles = new DefaultListModel<>();
    private final JList<String> conceptList = new JList<>(concepts);
    private final JList<String> roleList = new JList<>(roles);
    private final JTextField nameField = new JTextField(30);

    private final JTextField pythonField = new JTextField(18);
    private final JTextField homeField = new JTextField(24);
    private final JSpinner timeout = new JSpinner(new SpinnerNumberModel(600, 0, 1_000_000, 60));
    private final JCheckBox dmBox = new JCheckBox("deductive module (dm)", true);
    private final JCheckBox gmBox = new JCheckBox("unoptimised general module (gm)", false);

    private final JButton runButton = new JButton("Compute general module");
    private final JButton cancelButton = new JButton("Cancel");
    private final JLabel status = new JLabel("Ready.");
    private final JTextArea log = mono();
    private final JTabbedPane tabs = new JTabbedPane();
    private final ResultTab gmStarTab = new ResultTab("gm*");
    private final ResultTab dmTab = new ResultTab("dm");
    private final ResultTab gmTab = new ResultTab("gm");

    private Worker worker;

    public GemoPanel(OWLEditorKit editorKit) {
        super(new BorderLayout());
        this.editorKit = editorKit;
        loadPreferences();

        JPanel top = new JPanel(new BorderLayout());
        top.add(signaturePanel(), BorderLayout.CENTER);
        JPanel south = new JPanel(new BorderLayout());
        south.add(optionsPanel(), BorderLayout.CENTER);
        JPanel buttons = new JPanel(new FlowLayout(FlowLayout.LEFT));
        buttons.add(runButton);
        buttons.add(cancelButton);
        buttons.add(status);
        south.add(buttons, BorderLayout.SOUTH);
        top.add(south, BorderLayout.SOUTH);

        cancelButton.setEnabled(false);
        runButton.addActionListener(e -> run());
        cancelButton.addActionListener(e -> cancel());

        tabs.addTab("Log", new JScrollPane(log));
        tabs.addTab("gm*", gmStarTab);
        tabs.addTab("dm", dmTab);
        tabs.addTab("gm", gmTab);

        JSplitPane split = new JSplitPane(JSplitPane.VERTICAL_SPLIT, new JScrollPane(top), tabs);
        split.setResizeWeight(0.45);
        add(split, BorderLayout.CENTER);
    }

    // ---- signature ---------------------------------------------------------------------------

    private JPanel signaturePanel() {
        JPanel p = new JPanel(new BorderLayout());
        p.setBorder(BorderFactory.createTitledBorder("Signature Σ (full IRIs)"));
        JPanel lists = new JPanel(new GridLayout(1, 2, 6, 0));
        lists.add(listBox("Concept names", conceptList, concepts));
        lists.add(listBox("Role names", roleList, roles));
        p.add(lists, BorderLayout.CENTER);

        JPanel add = new JPanel(new FlowLayout(FlowLayout.LEFT));
        JButton addClass = new JButton("Add selected class");
        JButton addSub = new JButton("Add class + subclasses");
        JButton addProp = new JButton("Add selected property");
        JButton addNames = new JButton("Add names");
        addClass.addActionListener(e -> addSelected(false, false));
        addSub.addActionListener(e -> addSelected(false, true));
        addProp.addActionListener(e -> addSelected(true, false));
        addNames.addActionListener(e -> addTypedNames());
        nameField.addActionListener(e -> addTypedNames());
        nameField.setToolTipText("Names separated by spaces: full IRIs (<http://...>, exact match only), "
                + "or short names (IRI fragments or rendered names)");
        add.add(addClass);
        add.add(addSub);
        add.add(addProp);
        add.add(nameField);
        add.add(addNames);
        p.add(add, BorderLayout.SOUTH);
        return p;
    }

    private JPanel listBox(String title, JList<String> list, DefaultListModel<String> model) {
        JPanel p = new JPanel(new BorderLayout());
        p.add(new JLabel(title), BorderLayout.NORTH);
        list.setVisibleRowCount(6);
        p.add(new JScrollPane(list), BorderLayout.CENTER);
        JPanel b = new JPanel(new FlowLayout(FlowLayout.LEFT));
        JButton remove = new JButton("Remove");
        JButton clear = new JButton("Clear");
        remove.addActionListener(e -> {
            for (String s : list.getSelectedValuesList()) {
                model.removeElement(s);
            }
        });
        clear.addActionListener(e -> model.clear());
        b.add(remove);
        b.add(clear);
        p.add(b, BorderLayout.SOUTH);
        return p;
    }

    private OWLModelManager mm() {
        return editorKit.getOWLModelManager();
    }

    private void addSelected(boolean property, boolean withSubclasses) {
        OWLEntity e = editorKit.getOWLWorkspace().getOWLSelectionModel().getSelectedEntity();
        if (property) {
            if (e == null || !e.isOWLObjectProperty()) {
                e = editorKit.getOWLWorkspace().getOWLSelectionModel().getLastSelectedObjectProperty();
            }
            if (e == null) {
                message("Select an object property in Protégé first.");
                return;
            }
            addUnique(roles, e.getIRI().toString());
            return;
        }
        if (e == null || !e.isOWLClass()) {
            e = editorKit.getOWLWorkspace().getOWLSelectionModel().getLastSelectedClass();
        }
        if (e == null) {
            message("Select a class in Protégé first.");
            return;
        }
        OWLClass c = e.asOWLClass();
        if (!c.isOWLThing() && !c.isOWLNothing()) {
            addUnique(concepts, c.getIRI().toString());
        }
        if (withSubclasses) {
            Set<OWLClass> desc = mm().getOWLHierarchyManager().getOWLClassHierarchyProvider().getDescendants(c);
            for (OWLClass d : desc) {
                if (!d.isOWLNothing() && !d.isOWLThing()) {
                    addUnique(concepts, d.getIRI().toString());
                }
            }
        }
    }

    private void addTypedNames() {
        String text = nameField.getText().trim();
        if (text.isEmpty()) {
            return;
        }
        OWLOntology ont = mm().getActiveOntology();
        List<String> unknown = new ArrayList<>();
        List<String> ambiguous = new ArrayList<>();
        for (String raw : SignatureFile.tokens(text)) {
            String n = EntityLookup.name(raw);
            List<OWLEntity> found = EntityLookup.resolve(ont, raw, mm()::getRendering);
            if (found.isEmpty()) {
                unknown.add(n);
            } else if (found.size() > 1 && !allSameIri(found)) {
                List<String> iris = new ArrayList<>();
                for (OWLEntity e : found) {
                    iris.add(e.getIRI().toString());
                }
                ambiguous.add(n + " (" + String.join(", ", iris) + ")");
            } else {
                // one entity, or one IRI used as a class and as a property (punning): add all
                for (OWLEntity e : found) {
                    addUnique(e.isOWLObjectProperty() ? roles : concepts, e.getIRI().toString());
                }
            }
        }
        nameField.setText("");
        List<String> msgs = new ArrayList<>();
        if (!unknown.isEmpty()) {
            msgs.add("Not found in the active ontology (imports closure): " + String.join(", ", unknown));
        }
        if (!ambiguous.isEmpty()) {
            msgs.add("Ambiguous, not added (type the full IRI in angle brackets): " + String.join("; ", ambiguous));
        }
        if (!msgs.isEmpty()) {
            message(String.join(". ", msgs));
        }
    }

    private static boolean allSameIri(List<OWLEntity> es) {
        Set<IRI> iris = new java.util.HashSet<>();
        for (OWLEntity e : es) {
            iris.add(e.getIRI());
        }
        return iris.size() == 1;
    }

    private static void addUnique(DefaultListModel<String> m, String s) {
        if (!m.contains(s)) {
            m.addElement(s);
        }
    }

    // ---- options -----------------------------------------------------------------------------

    private JPanel optionsPanel() {
        JPanel p = new JPanel(new GridBagLayout());
        p.setBorder(BorderFactory.createTitledBorder("Options"));
        GridBagConstraints c = new GridBagConstraints();
        c.insets = new Insets(2, 4, 2, 4);
        c.anchor = GridBagConstraints.WEST;
        c.gridy = 0;
        p.add(new JLabel("Python:"), c);
        p.add(pythonField, c);
        p.add(new JLabel("GeMo home (empty = installed package):"), c);
        p.add(homeField, c);
        JButton browse = new JButton("...");
        browse.addActionListener(e -> {
            JFileChooser fc = new JFileChooser(homeField.getText());
            fc.setFileSelectionMode(JFileChooser.DIRECTORIES_ONLY);
            if (fc.showOpenDialog(this) == JFileChooser.APPROVE_OPTION) {
                homeField.setText(fc.getSelectedFile().getAbsolutePath());
            }
        });
        p.add(browse, c);
        c.gridy = 1;
        p.add(new JLabel("Time limit (s, 0 = none):"), c);
        p.add(timeout, c);
        p.add(dmBox, c);
        p.add(gmBox, c);
        return p;
    }

    private GemoSettings settings() {
        GemoSettings s = new GemoSettings();
        s.python = pythonField.getText().trim();
        s.gemoHome = homeField.getText().trim();
        s.timeoutSeconds = (Integer) timeout.getValue();
        s.deductiveModule = dmBox.isSelected();
        s.generalModule = gmBox.isSelected();
        return s;
    }

    private Preferences prefs() {
        return PreferencesManager.getInstance().getApplicationPreferences(PREFS);
    }

    private void loadPreferences() {
        GemoSettings d = new GemoSettings();
        String envHome = System.getenv("GEMO_HOME");
        try {
            Preferences p = prefs();
            pythonField.setText(p.getString("python", d.python));
            homeField.setText(p.getString("home", envHome == null ? d.gemoHome : envHome));
            timeout.setValue(p.getInt("timeout", d.timeoutSeconds));
            dmBox.setSelected(p.getBoolean("dm", d.deductiveModule));
            gmBox.setSelected(p.getBoolean("gm", d.generalModule));
        } catch (RuntimeException e) {
            pythonField.setText(d.python);
            homeField.setText(envHome == null ? d.gemoHome : envHome);
        }
    }

    private void savePreferences() {
        try {
            Preferences p = prefs();
            GemoSettings s = settings();
            p.putString("python", s.python);
            p.putString("home", s.gemoHome);
            p.putInt("timeout", s.timeoutSeconds);
            p.putBoolean("dm", s.deductiveModule);
            p.putBoolean("gm", s.generalModule);
        } catch (RuntimeException e) {
            // preferences are a convenience only
        }
    }

    // ---- running -----------------------------------------------------------------------------

    private void run() {
        if (worker != null && !worker.isDone()) {
            return;
        }
        OWLOntology ont = mm().getActiveOntology();
        if (ont == null) {
            message("No active ontology.");
            return;
        }
        GemoSettings s = settings();
        try {
            s.validate();
        } catch (IllegalArgumentException e) {
            message(e.getMessage());
            return;
        }
        // the ontology as it is now, copied on the event dispatch thread (where Protégé edits it):
        // the background export must not see edits made while it runs
        List<OWLAxiom> axioms = GemoJob.snapshot(ont);
        // the local documents of the input, with their identities now: "Save as..." never writes
        // a result over one of them
        sourceDocuments = SafeSave.documents(mm().getOWLOntologyManager(), ont.getImportsClosure());
        savePreferences();
        log.setText("");
        gmStarTab.clear();
        dmTab.clear();
        gmTab.clear();
        tabs.setSelectedIndex(0);
        runButton.setEnabled(false);
        cancelButton.setEnabled(true);
        status.setText("Running GeMo...");
        if (concepts.isEmpty() && roles.isEmpty()) {
            // valid: the module then preserves only owl:Thing SubClassOf owl:Nothing (inconsistency)
            log.append("[plugin] The signature is empty: the module only preserves the inconsistency of the"
                    + " ontology (owl:Thing SubClassOf owl:Nothing), if it is inconsistent.\n");
        }
        worker = new Worker(axioms, s, list(concepts), list(roles));
        worker.execute();
    }

    /** The local documents of the input of the last run (see SafeSave). */
    private List<SafeSave.Document> sourceDocuments = new ArrayList<>();

    private void cancel() {
        if (worker != null && !worker.isDone()) {
            // not accepted if the job has just completed: its result is about to be shown
            if (worker.job.cancel()) {
                status.setText("Cancelling...");
            }
        }
    }

    /** Called when the hosting view/dialog is disposed. */
    public void dispose() {
        cancel();
        savePreferences();
    }

    private static List<String> list(DefaultListModel<String> m) {
        List<String> l = new ArrayList<>();
        for (int i = 0; i < m.size(); i++) {
            l.add(m.get(i));
        }
        return l;
    }

    private void message(String text) {
        JOptionPane.showMessageDialog(this, text, "GeMo", JOptionPane.INFORMATION_MESSAGE);
    }

    private final class Worker extends SwingWorker<GemoJob.GemoResult, String> {
        final GemoJob job;
        final List<OWLAxiom> axioms;
        final Collection<String> c;
        final Collection<String> r;
        Path workDir;

        Worker(List<OWLAxiom> axioms, GemoSettings s, Collection<String> c, Collection<String> r) {
            this.job = new GemoJob(s);
            this.axioms = axioms;
            this.c = c;
            this.r = r;
        }

        @Override
        protected GemoJob.GemoResult doInBackground() throws Exception {
            workDir = Files.createTempDirectory("gemo-protege-");
            return job.run(axioms, c, r, workDir, this::publish);
        }

        @Override
        protected void process(List<String> lines) {
            for (String l : lines) {
                log.append(l);
                log.append("\n");
            }
            log.setCaretPosition(log.getDocument().getLength());
        }

        @Override
        protected void done() {
            runButton.setEnabled(true);
            cancelButton.setEnabled(false);
            try {
                GemoJob.GemoResult res = get();
                String st = res.status();
                Map<String, Object> sum = res.summary;
                StringBuilder msg = new StringBuilder("GeMo: " + st);
                if (sum != null && sum.get("gm_star.clauses") != null) {
                    msg.append(" | gm*: ").append(sum.get("gm_star.clauses")).append(" axioms, length ")
                            .append(sum.get("gm_star.length"));
                }
                if (sum != null && sum.get("dm.axioms") != null) {
                    msg.append(" | dm: ").append(sum.get("dm.axioms")).append(" axioms");
                }
                if (sum != null && sum.get("time_seconds") != null) {
                    msg.append(" | ").append(String.format("%.2f s", ((Number) sum.get("time_seconds")).doubleValue()));
                }
                if (!res.ok() && "ok".equals(st)) {
                    msg.append(" | some requested result files are missing");
                }
                status.setText(msg.toString());
                // results are shown only for a complete, successful run
                gmStarTab.show(res.ok() ? res.gmStar : null);
                dmTab.show(res.ok() ? res.dm : null);
                gmTab.show(res.ok() ? res.gm : null);
                if (res.ok()) {
                    tabs.setSelectedIndex(1);
                }
            } catch (Exception e) {
                Throwable t = e.getCause() != null ? e.getCause() : e;
                status.setText("GeMo failed: " + t.getMessage());
                log.append("[plugin] " + t + "\n");
            } finally {
                // result texts are kept in memory by the tabs
                GemoJob.deleteQuietly(workDir);
            }
        }
    }

    // ---- result tabs -------------------------------------------------------------------------

    private final class ResultTab extends JPanel {
        private static final long serialVersionUID = 1L;
        private final String name;
        private final JTextArea text = mono();
        private final JButton open = new JButton("Open as new ontology");
        private final JButton save = new JButton("Save as...");
        private String content;

        ResultTab(String name) {
            super(new BorderLayout());
            this.name = name;
            add(new JScrollPane(text), BorderLayout.CENTER);
            JPanel b = new JPanel(new FlowLayout(FlowLayout.LEFT));
            b.add(open);
            b.add(save);
            add(b, BorderLayout.SOUTH);
            open.addActionListener(e -> openAsOntology());
            save.addActionListener(e -> saveAs());
            clear();
        }

        void clear() {
            content = null;
            text.setText("");
            open.setEnabled(false);
            save.setEnabled(false);
        }

        void show(Path file) {
            clear();
            if (file == null) {
                text.setText("(not computed)");
                return;
            }
            try {
                content = new String(Files.readAllBytes(file), StandardCharsets.UTF_8);
                text.setText(content);
                text.setCaretPosition(0);
                open.setEnabled(true);
                save.setEnabled(true);
            } catch (Exception e) {
                text.setText("Could not read " + file + ": " + e);
            }
        }

        private void saveAs() {
            if (content == null) {
                return;
            }
            JFileChooser fc = new JFileChooser();
            fc.setSelectedFile(new java.io.File(name.replace("*", "Star") + ".owl"));
            if (fc.showSaveDialog(this) != JFileChooser.APPROVE_OPTION) {
                return;
            }
            Path target = fc.getSelectedFile().toPath();
            // the documents of the input of the run and of every ontology open in Protégé
            List<SafeSave.Document> docs = new ArrayList<>(sourceDocuments);
            docs.addAll(SafeSave.documents(mm().getOWLOntologyManager(), mm().getOntologies()));
            SafeSave.Document source = SafeSave.sourceDocument(target, docs);
            if (source != null) {
                message(source.path != null
                        ? "Not saved: " + target + " is the document " + source.path
                          + " of an open ontology (or of the input of GeMo). Choose another file."
                        : "Not saved: the document " + source.iri + " of an open ontology (or of the input of GeMo)"
                          + " may be a local file that cannot be located, so no existing file is replaced."
                          + " Choose a new file.");
                return;
            }
            // the replacement confirmed is bound to the file seen now: a file created or changed
            // meanwhile is not replaced (see SafeSave.write)
            SafeSave.FileState confirmed = SafeSave.state(target);
            if (confirmed != null && JOptionPane.showConfirmDialog(this, target + " exists. Replace it?",
                    "GeMo", JOptionPane.YES_NO_OPTION, JOptionPane.WARNING_MESSAGE) != JOptionPane.YES_OPTION) {
                return;
            }
            try {
                SafeSave.write(target, content.getBytes(StandardCharsets.UTF_8), docs, confirmed);
            } catch (Exception e) {
                message("Could not save: " + e.getMessage());
            }
        }

        private void openAsOntology() {
            if (content == null) {
                return;
            }
            try {
                // parsed from the text in memory: no temporary file to leak when parsing fails
                OWLOntologyManager scratch = OWLManager.createOWLOntologyManager();
                OWLOntology parsed = scratch.loadOntologyFromOntologyDocument(new StringDocumentSource(content));
                Set<OWLAxiom> axioms = new TreeSet<>(parsed.getAxioms());
                IRI iri = IRI.create("urn:gemo:" + name.replace("*", "star") + ":" + System.currentTimeMillis());
                OWLOntology fresh = mm().createNewOntology(new OWLOntologyID(iri), java.net.URI.create(iri.toString()));
                List<OWLOntologyChange> changes = new ArrayList<>();
                for (OWLAxiom ax : axioms) {
                    changes.add(new AddAxiom(fresh, ax));
                }
                mm().applyChanges(changes);
                mm().setActiveOntology(fresh);
            } catch (Exception e) {
                message("Could not open the result as an ontology: " + e.getMessage());
            }
        }
    }

    private static JTextArea mono() {
        JTextArea a = new JTextArea();
        a.setEditable(false);
        a.setFont(new Font(Font.MONOSPACED, Font.PLAIN, 12));
        return a;
    }

}
