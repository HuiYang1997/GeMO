package org.gemo.protege.core;

import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.function.Function;

import org.junit.jupiter.api.Test;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyManager;

class EntityLookupTest {

    private final OWLOntologyManager man = OWLManager.createOWLOntologyManager();
    private final OWLDataFactory df = man.getOWLDataFactory();
    private final OWLClass hostA = df.getOWLClass(IRI.create("http://host/http://e/A"));
    private final OWLClass hostUrn = df.getOWLClass(IRI.create("http://host/urn:e:X"));
    private final OWLClass b = df.getOWLClass(IRI.create("urn:B"));
    private final OWLClass c = df.getOWLClass(IRI.create("http://ex.org/onto#C"));
    private final OWLObjectProperty r = df.getOWLObjectProperty(IRI.create("http://ex.org/onto#r"));
    /** Renders like a prefix renderer with ex: = http://ex.org/onto# */
    private final Function<OWLEntity, String> render = e -> e.getIRI().toString().replace("http://ex.org/onto#", "ex:");

    private OWLOntology ontology() throws Exception {
        OWLOntology o = man.createOntology();
        man.addAxiom(o, df.getOWLSubClassOfAxiom(hostA, b));
        man.addAxiom(o, df.getOWLSubClassOfAxiom(hostUrn, df.getOWLObjectSomeValuesFrom(r, c)));
        return o;
    }

    private List<OWLEntity> resolve(OWLOntology o, String token) {
        return EntityLookup.resolve(o, token, render);
    }

    @Test
    void anExplicitFullIriIsLookedUpExactly() throws Exception {
        OWLOntology o = ontology();
        // http://host/http://e/A ends with /http://e/A, but is a different IRI
        assertEquals(Collections.emptyList(), resolve(o, "<http://e/A>"));
        assertEquals(Collections.emptyList(), resolve(o, "http://e/A"));
        assertEquals(Collections.singletonList(b), resolve(o, "<urn:B>"));
        assertEquals(Collections.singletonList(b), resolve(o, "urn:B"));
        assertEquals(Collections.singletonList(hostA), resolve(o, "<http://host/http://e/A>"));
        // a bracketed name is never matched by fragment or rendering
        assertEquals(Collections.emptyList(), resolve(o, "<C>"));
        assertEquals(Collections.emptyList(), resolve(o, "<ex:C>"));
    }

    @Test
    void shortNamesUseFragmentsAndRenderings() throws Exception {
        OWLOntology o = ontology();
        assertEquals(Collections.singletonList(c), resolve(o, "C"));
        assertEquals(Collections.singletonList(c), resolve(o, "#C"));
        assertEquals(Collections.singletonList(c), resolve(o, "ex:C"));
        assertEquals(Collections.singletonList(r), resolve(o, "r"));
        assertEquals(Collections.singletonList(hostA), resolve(o, "A"));
        // names with ':' or '/' are not matched against IRI endings
        assertEquals(Collections.emptyList(), resolve(o, "urn:e:X"));
        assertEquals(Collections.emptyList(), resolve(o, "e/A"));
    }

    @Test
    void punnedAndAmbiguousNamesReturnEveryCandidate() throws Exception {
        OWLOntology o = ontology();
        OWLClass otherC = df.getOWLClass(IRI.create("http://other/C"));
        OWLClass punned = df.getOWLClass(IRI.create("http://ex.org/onto#r"));
        man.addAxiom(o, df.getOWLSubClassOfAxiom(otherC, punned));
        assertEquals(new HashSet<>(Arrays.asList(c, otherC)), new HashSet<>(resolve(o, "C")));
        List<OWLEntity> rs = resolve(o, "<http://ex.org/onto#r>");
        assertEquals(new HashSet<>(Arrays.asList(r, punned)), new HashSet<>(rs));
        assertTrue(EntityLookup.isBracketed("<x>"));
        assertEquals("x", EntityLookup.name("<x>"));
    }
}
