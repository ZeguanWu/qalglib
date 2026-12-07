# QAlgLib

QAlgLib formalizes theorems from quantum-algorithm papers and textbooks in Lean 4, on top of Mathlib.

This repository holds two things:

- **The block library** (`index.html`) is the blueprint. It lists the algorithm families, the target theorem of each in a fixed version of its source, and the named results ("blocks") that the proofs are built from. For each block it says what it is built on, where the literature states it, and whether it is proved in Lean. Page: https://zeguanwu.github.io/qalglib/
- **The Lean source** (`lean/`) is one Lake project with the statements and proofs of every accepted item, on Lean `v4.35.0` and Mathlib `v4.35.0`.

[![The block library: families, and the whole blueprint as a graph](img/qalglib-home.png)](img/qalglib-graph.png)

This copy is library version 2026-12-06-2. The file `VERSION` gives the commit it was made from. That is a commit of the project's working repository, which is not public.

## What "formalized" means here

This is autoformalization, not new mathematics.

- Each target is a named theorem in a pinned version of its source.
- We formalize what the source proves, with the source's own assumptions, success guarantee and cost model.
- Oracles and assumptions that the source states stay hypotheses.
- Claims that a source makes without proof are left out. The page records them as open points.

Statements and proofs are written by AI coding agents that work under written rules. A result is accepted when all of these hold:

- the Lean kernel checks the proof, and each main theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`;
- the code has no `sorry`, no added axiom and none of the other constructs the rules forbid;
- the statement was frozen before it was proved, and its file has not changed since;
- an independent review, by a separate AI agent, has compared the Lean statement with the source theorem.

Three main theorems rest on one result that is not proved here: the Golden–Thompson inequality, `Tr e^{A+B} ≤ Tr(e^A e^B)` for Hermitian matrices `A` and `B`. Many papers use it and it has a proof in the literature, but no proof of it is readable in the project's sources, and Mathlib does not have one. It is stated as a proposition in `lean/QAlgLib/FLAGGED/GoldenThompson.lean`. It is not an axiom: `MMW.statement2`, `MMW.statement3` and `BSSDP.statement` take it as an explicit hypothesis, which their types show (`GoldenThompson → Statement2`).

For most records the check of the frozen statement by a person is still pending. The record of each block says so ("owner check pending"). The page's **About** view explains the steps and the terms that the records use.

## Checking it yourself

```
cd lean
lake exe cache get                 # prebuilt Mathlib
lake build QAlgLib.QPE.Main        # one item
lake build QAlgLib.QPE.Audit       # prints the axioms of that item's main theorem
lake build                         # every statement and proof: about 2,060 modules, which takes a long time
```

`lake build` builds what `QAlgLib.lean` imports, which is every module except the `Audit` ones. Build an `Audit` module by name, as above, to see the axioms.

On macOS, if `lake exe cache get` stops with `Too many open files`, run `ulimit -n 10240` in that shell first.

Each item is a folder `lean/QAlgLib/<ITEM>/`. In most of them:

- `Statement.lean` is the file to read. It states the theorem as a proposition `Statement`; the definitions it uses are in `Defs.lean` or `Model.lean`, or in the folders of the items it imports.
- `Main.lean` proves it: `theorem statement : Statement`.
- `Sanity.lean` shows that the hypotheses can hold together, so the statement is not vacuous.
- `Audit.lean` prints the axioms of the main theorem.

Some folders differ:

- **More than one statement file** (`Statement2.lean`, `Statement3.lean`, `StatementWalk.lean`). A frozen statement is never edited, so a later reading or a further claim goes into a new file and is proved under its own name (`statement2 : Statement2`). The header of the later file says how it differs from the earlier one.
- **`ODETAYLORLS`** is the one item that does not prove its `Statement.lean`. One clause of that file is a bound as the source prints it, and the source's proof does not give that bound. The item proves `Statement2`, which has the bound the proof gives, and `statement_of_theorem7` shows that `Statement` would follow from the printed clause.
- **Definitions only.** A few items formalize definitions and no theorem of the source, for example `PINVSTATE`, `GLSSOLVER` and `DILATION`. They have `Defs.lean` and `Sanity.lean` and no `Main.lean`, and the page shows their blocks as partly proved.

On the page, a proved block gives its Lean names and the file and line of each.

## Formalizing your own paper on top of QAlgLib

QAlgLib is designed to be imported and reused as a Lean 4 foundation for new quantum-algorithm and quantum-information papers — circuits, Born-rule measurements, black-box query access, QFT/QPE, amplitude amplification, block-encodings, LCU, qubitization, QSP, QSVT, Trotter and sparse Hamiltonian simulation, density operators, trace distance, fidelity, diamond norm, Pauli/Clifford/stabilizers, MBQC patterns, QLSP and MMW/SDP.

**Modeling conventions & fit at a glance:**
- **Underlying model:** Finite-dimensional `n`-qubit registers (`Qubits n := Fin n → Fin 2`), states `State n := EuclideanSpace ℂ (Qubits n)`, and operators `Op n := Matrix (Qubits n) (Qubits n) ℂ` with spectral (L2 operator) norm; general `N × M` matrices embed into top-left blocks via `BLOCKENC.pad`. Papers on circuits, query complexity, block-encodings/LCU/QSVT, sparse simulation, density matrices/channels, and MBQC reuse QAlgLib directly; infinite-dimensional or continuous-variable bosonic models require custom definitions on top of Mathlib.
- **Check block badges on the page:** Blocks marked *Proved in Lean* and most *Partly proved* blocks export kernel-checked theorems in `QAlgLib.<ITEM>.Main`; the few blocks tagged *Definitions only* provide definitions without a proved theorem.

To have an AI coding agent (**Claude Code**, **Codex**, **Antigravity**, **Cursor**, etc.) formalize your own paper (the entire paper by default, or specific theorems) on top of `lean/QAlgLib/`:

- Copy the ready-to-paste agent prompt in **[PROMPT.md](PROMPT.md)** (or customize and copy it interactively under **Reuse & Prompt** on https://zeguanwu.github.io/qalglib/), fill in your paper path / arXiv ID (leaving target scope blank formalizes the whole paper), and paste it into your agent.
- The prompt walks the agent through fast incremental Lake setup (`lake exe cache get` + building only your target module rather than all ~2,060 modules), searching and reusing QAlgLib's shared models, enforcing non-vacuity (`Sanity.lean`) and kernel axiom checks (`Audit.lean`), and producing **`AUDIT_REPORT.md`** plus an interactive **`DEPENDENCY_GRAPH.html`** showing `Paper ↔ Lean` fidelity, which QAlgLib blocks were reused, what new blocks had to be added, and the paper's full dependency graph.

## Names and references

- Earlier working records on the page refer to `QCertBench`, the project's name before December 2026; the Lean library and namespace were renamed to `QAlgLib` on 2026-12-06.
- Headers in the Lean files refer to `items/<ITEM>/ITEM.md`, to `items/FLAGGED_RESULTS.md`, to `AGENTS.md` and to review records. Those are files of the project's working repository, which is not part of this one.
- The Lean files cite open points in the sources by number (`QPE-5`, `MBS-15`). The page lists them under each family; type a number into the page's search box to open it.

## Licence

- Lean code: [Apache-2.0](LICENSE-APACHE-2.0).
- The block library (the page and the data in it): [CC BY 4.0](LICENSE-CC-BY-4.0).
- The page includes KaTeX, which is MIT-licensed; see [NOTICE](NOTICE).
