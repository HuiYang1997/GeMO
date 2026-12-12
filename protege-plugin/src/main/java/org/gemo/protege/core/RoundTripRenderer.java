package org.gemo.protege.core;

import java.io.IOException;
import java.io.UncheckedIOException;
import java.io.Writer;
import java.util.Collection;
import java.util.Iterator;

import org.semanticweb.owlapi.functional.renderer.FunctionalSyntaxObjectRenderer;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLAxiom;
import org.semanticweb.owlapi.model.OWLDataIntersectionOf;
import org.semanticweb.owlapi.model.OWLDataUnionOf;
import org.semanticweb.owlapi.model.OWLDifferentIndividualsAxiom;
import org.semanticweb.owlapi.model.OWLDisjointDataPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLDisjointObjectPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLDisjointUnionAxiom;
import org.semanticweb.owlapi.model.OWLEquivalentClassesAxiom;
import org.semanticweb.owlapi.model.OWLEquivalentDataPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLEquivalentObjectPropertiesAxiom;
import org.semanticweb.owlapi.model.OWLObject;
import org.semanticweb.owlapi.model.OWLObjectIntersectionOf;
import org.semanticweb.owlapi.model.OWLObjectUnionOf;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLSameIndividualAxiom;
import org.semanticweb.owlapi.util.DefaultPrefixManager;
import org.semanticweb.owlapi.vocab.OWLXMLVocabulary;

/**
 * The OWL API's functional-syntax object renderer, changed so that the text of an axiom parses
 * back to exactly that axiom:
 * <ul>
 * <li>IRIs are written in full: the renderer abbreviates an IRI with a prefix without checking
 * that the rest is a valid local name ({@code owl:a)b});</li>
 * <li>an n-ary construct whose operand set has one element, which the parser makes of e.g.
 * {@code ObjectIntersectionOf(B B)} or {@code EquivalentClasses(A A)}, is written with the operand
 * twice (the renderer writes {@code B}, resp. nothing at all, and {@code DisjointUnion(A B)},
 * which does not parse).</li>
 * </ul>
 * (A {@code DisjointClasses} axiom never has one operand: the OWL API's data factory makes
 * {@code DisjointClasses(C)} into {@code DisjointClasses(C owl:Thing)}.)
 */
final class RoundTripRenderer extends FunctionalSyntaxObjectRenderer {

    private final Writer out;

    RoundTripRenderer(OWLOntology ontology, Writer out) {
        super(ontology, out);
        this.out = out;
        setPrefixManager(new NoPrefixes());
    }

    /** Abbreviates nothing. */
    private static final class NoPrefixes extends DefaultPrefixManager {
        private static final long serialVersionUID = 1L;

        @Override
        public String getPrefixIRI(IRI iri) {
            return null;
        }

        @Override
        public String getPrefixIRIIgnoreQName(IRI iri) {
            return null;
        }
    }

    private void text(String s) {
        try {
            out.write(s);
        } catch (IOException e) {
            throw new UncheckedIOException(e);
        }
    }

    /** The single element of a one-element set, or null. */
    private static OWLObject single(Collection<? extends OWLObject> c) {
        if (c.size() != 1) {
            return null;
        }
        Iterator<? extends OWLObject> it = c.iterator();
        return it.next();
    }

    private void twice(OWLObject o) {
        o.accept(this);
        writeSpace();
        o.accept(this);
    }

    /** {@code name(o o)} for a class expression or data range. */
    private void expression(OWLXMLVocabulary name, OWLObject o) {
        text(name.getShortForm());
        writeOpenBracket();
        twice(o);
        writeCloseBracket();
    }

    /** {@code Name(annotations o o)} for an axiom. */
    private void axiom(OWLXMLVocabulary name, OWLAxiom ax, OWLObject o) {
        writeAxiomStart(name, ax);
        twice(o);
        writeAxiomEnd();
    }

    @Override
    public void visit(OWLObjectIntersectionOf ce) {
        OWLObject o = single(ce.getOperands());
        if (o == null) {
            super.visit(ce);
        } else {
            expression(OWLXMLVocabulary.OBJECT_INTERSECTION_OF, o);
        }
    }

    @Override
    public void visit(OWLObjectUnionOf ce) {
        OWLObject o = single(ce.getOperands());
        if (o == null) {
            super.visit(ce);
        } else {
            expression(OWLXMLVocabulary.OBJECT_UNION_OF, o);
        }
    }

    @Override
    public void visit(OWLDataIntersectionOf node) {
        OWLObject o = single(node.getOperands());
        if (o == null) {
            super.visit(node);
        } else {
            expression(OWLXMLVocabulary.DATA_INTERSECTION_OF, o);
        }
    }

    @Override
    public void visit(OWLDataUnionOf node) {
        OWLObject o = single(node.getOperands());
        if (o == null) {
            super.visit(node);
        } else {
            expression(OWLXMLVocabulary.DATA_UNION_OF, o);
        }
    }

    @Override
    public void visit(OWLEquivalentClassesAxiom ax) {
        OWLObject o = single(ax.getClassExpressions());
        if (o == null) {
            super.visit(ax);
        } else {
            axiom(OWLXMLVocabulary.EQUIVALENT_CLASSES, ax, o);
        }
    }

    @Override
    public void visit(OWLEquivalentObjectPropertiesAxiom ax) {
        OWLObject o = single(ax.getProperties());
        if (o == null) {
            super.visit(ax);
        } else {
            axiom(OWLXMLVocabulary.EQUIVALENT_OBJECT_PROPERTIES, ax, o);
        }
    }

    @Override
    public void visit(OWLEquivalentDataPropertiesAxiom ax) {
        OWLObject o = single(ax.getProperties());
        if (o == null) {
            super.visit(ax);
        } else {
            axiom(OWLXMLVocabulary.EQUIVALENT_DATA_PROPERTIES, ax, o);
        }
    }

    @Override
    public void visit(OWLSameIndividualAxiom ax) {
        OWLObject o = single(ax.getIndividuals());
        if (o == null) {
            super.visit(ax);
        } else {
            axiom(OWLXMLVocabulary.SAME_INDIVIDUAL, ax, o);
        }
    }

    @Override
    public void visit(OWLDifferentIndividualsAxiom ax) {
        OWLObject o = single(ax.getIndividuals());
        if (o == null) {
            super.visit(ax);
        } else {
            axiom(OWLXMLVocabulary.DIFFERENT_INDIVIDUALS, ax, o);
        }
    }

    @Override
    public void visit(OWLDisjointObjectPropertiesAxiom ax) {
        OWLObject o = single(ax.getProperties());
        if (o == null) {
            super.visit(ax);
        } else {
            axiom(OWLXMLVocabulary.DISJOINT_OBJECT_PROPERTIES, ax, o);
        }
    }

    @Override
    public void visit(OWLDisjointDataPropertiesAxiom ax) {
        OWLObject o = single(ax.getProperties());
        if (o == null) {
            super.visit(ax);
        } else {
            axiom(OWLXMLVocabulary.DISJOINT_DATA_PROPERTIES, ax, o);
        }
    }

    @Override
    public void visit(OWLDisjointUnionAxiom ax) {
        OWLObject o = single(ax.getClassExpressions());
        if (o == null) {
            super.visit(ax);
        } else {
            writeAxiomStart(OWLXMLVocabulary.DISJOINT_UNION, ax);
            ax.getOWLClass().accept(this);
            writeSpace();
            twice(o);
            writeAxiomEnd();
        }
    }
}
