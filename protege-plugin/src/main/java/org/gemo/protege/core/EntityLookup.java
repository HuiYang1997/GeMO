package org.gemo.protege.core;

import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;
import java.util.function.Function;

import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLDataFactory;
import org.semanticweb.owlapi.model.OWLEntity;
import org.semanticweb.owlapi.model.OWLObjectProperty;
import org.semanticweb.owlapi.model.OWLOntology;

/**
 * Finds the classes and object properties of an ontology's imports closure that a typed name
 * denotes.
 *
 * <ul>
 * <li>A full IRI denotes exactly the entities with that IRI, nothing else. A name is a full IRI
 * if it is written in angle brackets ({@code <http://e/A>}) or contains {@code ://}.</li>
 * <li>Any other name (a short name) denotes the entities with that IRI if there are any;
 * otherwise those whose rendering equals the name, or whose IRI ends with {@code #name} or
 * {@code /name}. The last two heuristics apply only to names without {@code /}, {@code #} or
 * {@code :} (a leading {@code #} is dropped), so that they never match a different IRI that
 * merely ends with the name.</li>
 * </ul>
 */
public final class EntityLookup {

    private EntityLookup() {
    }

    /** True if the token is written as {@code <IRI>}. */
    public static boolean isBracketed(String token) {
        return token.length() >= 2 && token.startsWith("<") && token.endsWith(">");
    }

    /** The name a token stands for (the IRI without its brackets). */
    public static String name(String token) {
        return isBracketed(token) ? token.substring(1, token.length() - 1) : token;
    }

    /**
     * The entities that {@code token} denotes in the imports closure of {@code ont}.
     *
     * @param renderer the rendering of an entity in the editor (e.g. its label or short form)
     */
    public static List<OWLEntity> resolve(OWLOntology ont, String token, Function<OWLEntity, String> renderer) {
        String n = name(token);
        Set<OWLEntity> exact = new LinkedHashSet<>();
        IRI iri = IRI.create(n);
        for (OWLOntology o : ont.getImportsClosure()) {
            OWLDataFactory df = o.getOWLOntologyManager().getOWLDataFactory();
            if (o.containsClassInSignature(iri)) {
                exact.add(df.getOWLClass(iri));
            }
            if (o.containsObjectPropertyInSignature(iri)) {
                exact.add(df.getOWLObjectProperty(iri));
            }
        }
        if (!exact.isEmpty() || isBracketed(token) || n.contains("://")) {
            return new ArrayList<>(exact);
        }
        String frag = n.startsWith("#") ? n.substring(1) : n;
        boolean fragmentOk = !frag.isEmpty() && frag.indexOf('/') < 0 && frag.indexOf('#') < 0
                && frag.indexOf(':') < 0;
        Set<OWLEntity> byName = new LinkedHashSet<>();
        for (OWLOntology o : ont.getImportsClosure()) {
            for (OWLClass c : o.getClassesInSignature()) {
                if (matches(c, n, frag, fragmentOk, renderer)) {
                    byName.add(c);
                }
            }
            for (OWLObjectProperty r : o.getObjectPropertiesInSignature()) {
                if (matches(r, n, frag, fragmentOk, renderer)) {
                    byName.add(r);
                }
            }
        }
        return new ArrayList<>(byName);
    }

    private static boolean matches(OWLEntity e, String n, String frag, boolean fragmentOk,
            Function<OWLEntity, String> renderer) {
        String iri = e.getIRI().toString();
        if (fragmentOk && (iri.endsWith("#" + frag) || iri.endsWith("/" + frag))) {
            return true;
        }
        return n.equals(renderer.apply(e));
    }
}
