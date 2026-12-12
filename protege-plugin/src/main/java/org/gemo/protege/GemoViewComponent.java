package org.gemo.protege;

import java.awt.BorderLayout;

import org.protege.editor.owl.ui.view.AbstractOWLViewComponent;

/** The "GeMo General Module" view registered in plugin.xml. */
public class GemoViewComponent extends AbstractOWLViewComponent {

    private static final long serialVersionUID = 1L;
    private GemoPanel panel;

    @Override
    protected void initialiseOWLView() {
        setLayout(new BorderLayout());
        panel = new GemoPanel(getOWLEditorKit());
        add(panel, BorderLayout.CENTER);
    }

    @Override
    protected void disposeOWLView() {
        if (panel != null) {
            panel.dispose();
        }
    }
}
