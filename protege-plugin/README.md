# GeMo plugin for Protégé

A Protégé Desktop 5.x plugin that runs GeMo on the active ontology. You choose a signature Σ in
Protégé, and the plugin shows three results:

- the general module **gm\***;
- the deductive module **dm** (optional);
- the general module **gm** before the optimisations (optional).

Each result can be opened as a new ontology or saved to a file.

The plugin is a thin front end. It exports the ontology, writes the signature file and calls the
end-to-end program `python -m gemo` (see the main [README](../README.md)). The computation itself
is done by the Python package.

## Requirements

- Protégé Desktop 5.5 or 5.6 (Java 11 or later).
- Python 3.8 or later, with GeMo's dependencies installed:
  ```bash
  pip install /path/to/GeMo     # or: pip install -r /path/to/GeMo/requirements.txt
  ```
- Java on the `PATH` of the Python process, which runs the bundled jars.

## Build and install

```bash
cd protege-plugin
mvn package                      # add -o to build offline from ~/.m2
cp target/gemo-protege-plugin-1.0.0.jar /path/to/Protege/plugins/
```

Restart Protégé after copying the jar.

## Use

1. Open the view with **Window ▸ Views ▸ Ontology views ▸ GeMo General Module**, or with
   **Tools ▸ GeMo: compute general module...**.
2. Build Σ:
   - in the class hierarchy, select classes, then click *Add selected class* or *Add class +
     subclasses*;
   - select object properties, then click *Add selected property*;
   - or type names and click *Add names*. A full IRI, written in angle brackets
     (`<http://example.org/A>`) or containing `://`, selects exactly the entity with that IRI. A
     short name selects the entity with that IRI fragment (`A` or `#A`) or that rendering; if it
     matches several entities, nothing is added and the plugin asks for the full IRI.
3. Under *Options*:
   - **Python**: the interpreter. A path, or a command with arguments such as
     `conda run -n gemo python` or `./venv/bin/python -u`; quote a path that contains spaces
     (`"/opt/my env/bin/python" -u`).
   - **GeMo home**: a GeMo checkout, used when GeMo is not installed with pip.
   - **Time limit**: in seconds; 0 means no limit.
   - Tick **deductive module (dm)** and/or **unoptimised general module (gm)** to compute those too.
   The signature may be empty: the module then preserves only the inconsistency of the ontology
   (`owl:Thing SubClassOf owl:Nothing`), if it is inconsistent.
4. Click **Compute general module**. The *Log* tab shows GeMo's output, and **Cancel** stops the run. When the run
   ends, the *gm\**, *dm* and *gm* tabs show the results. **Save as...** never writes a result over the
   document of an open ontology or of an import of the input (the same file under any name, hard and
   symbolic links included; for an import from a `jar:` URL, its archive), and asks before it replaces
   another existing file. If a document may be a local file whose path cannot be determined (e.g. a
   `file:` URL with a host name), no existing file is replaced. The result is published only if the
   destination is still as it was when you chose it: a file created there in the meantime, or changed
   after you confirmed replacing it, is left alone (an error is shown). On a file system without hard
   links (e.g. FAT) a file created at the very moment of saving to a new name could still be replaced
   (not on Windows).

The plugin sends GeMo the logical axioms of the imports closure exactly as they are, with their
annotations, so the axioms of dm are axioms of the active ontology (or its imports), annotations
included. They are copied when you click the button: edits made while GeMo runs do not affect the
run. GeMo supports ALC: axioms outside ALC are ignored by its normaliser.

Each run uses a new temporary directory, deleted when the run ends; relative paths in the options
(Python, GeMo home) are resolved against Protégé's working directory, through symbolic links as
the file system does.

## Tests

```bash
mvn -o test                                         # unit tests
GEMO_E2E_PYTHON=/path/to/python mvn -o test         # also runs the real GeMo on Example 8 of the paper
```
