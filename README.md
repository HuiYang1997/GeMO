# GeMo — General Modules for ALC Ontologies

GeMo computes **general modules** of ALC ontologies, as described in

> Hui Yang, Patrick Koopmann, Yue Ma, Nicole Bidoit.
> *Efficient Computation of General Modules for ALC Ontologies.* IJCAI 2023, pp. 3356–3364.
> [paper](https://ijcai.org/proceedings/2023/0374.pdf) · [extended version](https://arxiv.org/abs/2305.09503)

Given an ontology **O** and a signature **Σ** (concept and role names), a general module **M**
satisfies (i) O ⊨ M and (ii) M preserves every entailment of O that uses only names of Σ.
Unlike classical modules, M may contain new axioms (often much shorter), and unlike uniform
interpolants it may use names outside Σ, so it never blows up triple-exponentially.

GeMo returns

| output | meaning | paper |
|---|---|---|
| `gm*` (default output) | optimised general module | Theorem 5 |
| `dm` (optional) | deductive module: a **subset of O** that preserves all Σ-entailments | Theorem 6 |
| `gm` (optional) | general module before the optimisations Op1/Op2 | Theorem 4 |

This repository is the cleaned-up and corrected version of the prototype published as the
Docker image [`yh1997/demo_gemo`](https://hub.docker.com/r/yh1997/demo_gemo)
(its original code is the first commit of this repository). The list of corrections is in
[`docs/CHANGES.md`](docs/CHANGES.md).

## Requirements

* Python ≥ 3.7 with `halp==1.0.0` (`pip install -r requirements.txt`)
* Java ≥ 8 on the `PATH` (the bundled jars normalise the ontology and extract locality modules)

## Installation

```bash
git clone <this repository> GeMo && cd GeMo
pip install .            # installs the 'gemo' command (or: pip install -r requirements.txt)
```

## End-to-end usage

```bash
gemo ONTOLOGY SIGNATURE                   # writes gm* to ./gmStar.owl
gemo ONTOLOGY SIGNATURE -o result.owl --deductive-module dm.owl --summary summary.json
python -m gemo ONTOLOGY SIGNATURE -o -    # print gm* to standard output
python main.py ONTOLOGY SIGNATURE         # command of the original prototype, still works
```

Example:

```bash
gemo examples/test.owl examples/sig_test -o -
```

Options: `--general-module FILE` (gm), `--timeout SECONDS` (one limit for the whole run,
including every Java call and writing the results: a destination that cannot take them in time,
e.g. a named pipe without a reader, makes the run a time-out; a number from 0 to 1000000, 0 = no
limit; with a limit, the diagnostics for a standard error that can block (a pipe, a terminal)
are written in the background, never delaying the run, and what it cannot take by the limit
plus a few seconds, e.g. a full pipe, is dropped), `--keep-workspace DIR` (keep the intermediate files, in a new
subdirectory `run-*` of DIR; by default every run uses a private temporary directory that is
removed at the end), `-v` (algorithm trace on stderr). Exit code: 0 ok, 3 time-out, 1 error,
2 usage error.

**Ontology**: any format the OWL API reads (functional syntax, RDF/XML, OWL/XML, ...).
The ALC part of the TBox is used (role hierarchies, number restrictions, ABox assertions etc.
are ignored by the normaliser). It is read at the path as given (made absolute, symbolic links
not resolved), so relative imports and IRIs of the document (RDF/XML without `xml:base`) resolve
against that path, as for any other OWL API reader of it, not against the file a link leads to.

**Signature file**: the first line holds the concept names, the second line the role names, as
full IRIs separated by spaces (`<...>` brackets are optional). The two lines are typed strictly:
a name on line 1 is used only as a concept name (class of the ontology), a name on line 2 only
as a role name (object property of the ontology). Names on further lines are classified with
the ontology's signature (a class if there is one with that IRI, else an object property).
Names that are not names of the ontology of the required type are ignored (a warning lists
them). `http://www.w3.org/2002/07/owl#Thing` and `...#Nothing` (also written `owl:Thing`,
`owl:Nothing` without brackets, unless the ontology has a name with that IRI) are always part of
the signature; `<owl:Thing>` is an IRI like any other.

**Outputs**: `-` as `-o`, `--deductive-module`, `--general-module` or `--summary` means
standard output (UTF-8; at most one of them; an empty destination is a usage error). No output
may be one of the input files, including the documents of the ontology's imports closure
(checked by file identity, so hard and symbolic links count as well, and so does a standard
output redirected to a file), and no two outputs may be the same file (`-` and `/dev/stdout`
included; terminals and `/dev/null` may take several). Each destination is checked again once it
is opened, before anything is written to it. If the documents of the imports closure are not
all known (the run stopped before the input was read, or an imported document could not be
located), an existing regular file is not overwritten: the summary (and the results) then go
only to new files or the standard output (unless it is a non-empty regular file, e.g. `>>`
appending to a file). The input files stay protected by their identity when they were read,
also if they are moved meanwhile, and an imported document that the OWL API reached through an
HTTP redirect to a local file counts as well; the identity of an imported file is the one of the
file that the OWL API read (taken when it started and finished reading it), and the signature
file is read once, into the run's directory. No output may be the file, named pipe or socket of
the standard error (where the diagnostics go; e.g. `--summary -` with `2>&1` is a usage error),
and the standard error may not be an input file (`2>>O.owl`: the run stops with exit code 2, or 1
if it is an imported document, without writing to it). While a regular file is the standard
error, the diagnostics are held back (from the start, also those of a usage error) until the
documents of the input are known; if the run ends before they are all known (usage error,
missing file, a time-out before the input was read, a signal, an error), they are dropped,
unless that file is empty (it was when the run started and still is: `2>log`): e.g. `2>>log`
with a non-empty log then gets nothing (the exit code and the summary still tell what happened).
GeMo's log messages go only through these diagnostics (logging handlers of a program that calls
`gemo.cli.main` are not used for them during the call; concurrent calls of `gemo.cli.main` in
one process run one at a time). Diagnostics never delay the run: with a
time limit, those that a pipe or terminal does not take in time (or beyond 4 MiB queued) are
dropped. The results are written in three steps: every destination is opened and checked (a
named pipe is opened only when its turn comes, after the files: the pipes are opened, written
and closed one after the other, so that one reader can read them in turn); an
output that did not exist when the run started (for a dangling symbolic link: the file it names,
whose directory must exist) is written to a private temporary file next to it (`.gemo-*.tmp`),
an existing destination in place; only once all results are written, before the time limit, are
the new files published, each only if its name is still free (a hard link, which never replaces
a file; without hard links, e.g. FAT, the file is created only if the name is free and then
written): a failed or timed-out run leaves no new result file behind and never removes or
replaces a file it did not create (an existing destination is written in place, and may be left
truncated); a new file that another program creates at an output's name during the run is never
replaced (that output is an error; the outputs published before it stay). Nothing is written
once the time limit is reached; a summary (e.g. of the time-out) gets a few more seconds. A
summary that cannot be written makes the exit code 1.
**Windows**: Java cannot read file identities there, so an imported document cannot be
recognised if it is moved: when the ontology imports local files, the documents of the input
never count as all known, and no existing regular file is overwritten (write the results to new
files). The ontology file itself is identified by GeMo before it is read, and must still be that
file (at its path) once it has been read, else the run fails. Pipes have no identity there: two
of them are never taken for one destination. Input file names must be UTF-8 (and, outside a
UTF-8 locale, ASCII): the Java tools must open exactly the file that GeMo checked, and the
ontology file read is checked to be that file.

**dm** consists of axioms of the imports closure exactly as the OWL API reads them, with their
annotations (anonymous individuals shared between axioms stay shared), plus the declaration
axioms of O for its entities and for the entities of these declarations (e.g. the annotation
properties of their annotations); GeMo checks that OWL functional syntax reproduces every axiom
it copies, declarations included (a declaration that it does not reproduce is left out). The
copy of the input that GeMo works on must reproduce the logical content of every logical axiom
of the input, otherwise the run fails.

**Reproducibility.** The results (gm*, gm, dm and the module statistics) do not depend on
Python's string-hash seed (`PYTHONHASHSEED`), the order of the input axioms or the speed or
load of the machine. GeMo sorts the axioms in the input snapshot and uses fixed iteration
orders to record derivations and choose between equally cheap proofs. It limits optimisations
by the amount of work done. For example, each clause-subsumption pass has a budget of
50 million steps (`SUBSUMPTION_WORK_LIMIT`). GeMo never re-executes the interpreter. The only
time limit on the computation is the user's `--timeout` (`timeout` in the Python API). A run
that reaches it fails. For the same input on the same Java version, successful runs give
byte-identical gm*, gm and dm (command line, Python API and plugin alike) with one exception.
When the OWL API repairs an axiom while parsing (e.g. `DisjointClasses(A A)`, read as
`DisjointClasses(A owl:Thing)`), it annotates the repaired axiom with a comment that contains
the time of parsing. If the axiom is selected for dm, GeMo copies it as the OWL API read it,
with that annotation, so its time stamp can differ between runs. On different JDKs the bundled
clausifier (`Ont2clauses.jar`) can order clauses and number definers differently. For example,
in hard40 case 1 of the test suite, dm has 2 axioms on JDK 17 and 3 on JDK 21. Both are
correct deductive modules.

### Python API

```python
from gemo import compute_general_module

res = compute_general_module("examples/test.owl", "examples/sig_test", deductive_module=True)
print(res.status)            # 'ok' | 'timeout' | 'error'
print(res.gm_star)           # gm* in OWL functional syntax
print(res.deductive_module)  # dm, a subset of the input ontology
print(res.stats)             # sizes / lengths
```

## How it works

1. **Normalisation** `cl(O)` with definers (`gemo/jars/Ont2clauses.jar`), and a locality-based
   ⊤⊥\*-module for Σ to restrict the input (`gemo/jars/locality-module.jar`).
2. **Role isolation** `RI_Σ`: the sets D_Σ(O) of definers whose conjunction is unsatisfiable,
   computed by resolution on a hypergraph encoding of the clauses.
3. **Role forgetting** `rolE_Σ` (r-Rule), then **concept forgetting** `conE_Σ` (A-Rule).
4. **Definer elimination**: conD-Elim and D-Prop (Op1/Op2), then every remaining definer D is
   replaced by the concept C_D it stands for → `gm*`.
5. **Deductive module**: inferences are Horn-encoded and traced back to the clauses of cl(O)
   and from there to the axioms of O → `dm`.

## Protégé plugin

`protege-plugin/` contains a Protégé Desktop 5.6 plugin (view *GeMo General Module* and menu
*Tools ▸ GeMo: compute general module...*). See [`protege-plugin/README.md`](protege-plugin/README.md).

## Tests

```bash
python tests/run_suite.py --generate 200 --seed 1 --dm   # random ALC ontologies, checked by HermiT
python -m pytest tests                                    # examples of the paper
```

The suite checks every result with `tests/oracle/GeMoOracle.java`: soundness (O ⊨ result, by
HermiT) and preservation of Σ-entailments (sampled Σ-axioms and LETHE's uniform interpolant).
For the dm subset check, the oracle ignores the time in the OWL API repair comment described
above. A user comment of exactly the same form on the same kind of axiom is indistinguishable
after parsing, so the oracle can miss a difference confined to that time.

## Citation

```bibtex
@inproceedings{YangKMB23,
  author    = {Hui Yang and Patrick Koopmann and Yue Ma and Nicole Bidoit},
  title     = {Efficient Computation of General Modules for {ALC} Ontologies},
  booktitle = {Proceedings of the Thirty-Second International Joint Conference on
               Artificial Intelligence, {IJCAI} 2023},
  pages     = {3356--3364},
  year      = {2023}
}
```
