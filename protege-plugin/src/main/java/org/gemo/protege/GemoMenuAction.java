package org.gemo.protege;

import java.awt.Dimension;
import java.awt.event.ActionEvent;
import java.awt.event.WindowAdapter;
import java.awt.event.WindowEvent;

import javax.swing.JDialog;
import javax.swing.SwingUtilities;

import org.protege.editor.owl.ui.action.ProtegeOWLAction;

/** Tools &gt; "GeMo: compute general module...": opens the GeMo panel in a separate window. */
public class GemoMenuAction extends ProtegeOWLAction {

    private static final long serialVersionUID = 1L;

    @Override
    public void initialise() {
    }

    @Override
    public void dispose() {
    }

    @Override
    public void actionPerformed(ActionEvent e) {
        JDialog d = new JDialog(SwingUtilities.getWindowAncestor(getOWLWorkspace()), "GeMo: general module");
        GemoPanel panel = new GemoPanel(getOWLEditorKit());
        d.setContentPane(panel);
        d.setDefaultCloseOperation(JDialog.DISPOSE_ON_CLOSE);
        d.addWindowListener(new WindowAdapter() {
            @Override
            public void windowClosed(WindowEvent ev) {
                panel.dispose();
            }
        });
        d.setPreferredSize(new Dimension(1000, 760));
        d.pack();
        d.setLocationRelativeTo(getOWLWorkspace());
        d.setVisible(true);
    }
}
