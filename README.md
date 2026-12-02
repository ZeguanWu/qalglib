# QAlgLib

QAlgLib formalizes theorems from quantum-algorithm papers and textbooks in Lean 4, on top of Mathlib.

This repository holds two things:

- **The block library** (`index.html`) is the blueprint. It lists the algorithm families, the target theorem of each in a fixed version of its source, and the named results ("blocks") that the proofs are built from. For each block it says what it is built on, where the literature states it, and whether it is proved in Lean. Page: https://zeguanwu.github.io/qalglib/
- **The Lean source** (`lean/`) is one Lake project with the statements and proofs of every accepted item, on Lean `v4.35.0` and Mathlib `v4.35.0`.

[![The block library: families, and the whole blueprint as a graph](img/qalglib-home.png)](img/qalglib-graph.png)

This copy is library version 2026-11-28-3. The file `VERSION` gives the commit it was made from.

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

For most records the check of the frozen statement by a person is still pending. The record of each block says so ("owner check pending"). The page's **About** view explains the steps and the terms that the records use.

## Checking it yourself

```
cd lean
lake exe cache get                 # prebuilt Mathlib
lake build QCertBench.QPE.Main     # one item
lake build                         # everything: about 2,300 modules, which takes a long time
```

Each item is a folder `lean/QCertBench/<ITEM>/`. In most of them:

- `Statement.lean` is the file to read. It states the theorem as a proposition `Statement`; the definitions it uses are in `Defs.lean` or `Model.lean`, or in the folders of the items it imports.
- `Main.lean` proves it: `theorem statement : Statement`.
- `Sanity.lean` shows that the hypotheses can hold together, so the statement is not vacuous.
- `Audit.lean` prints the axioms of the main theorem.

On the page, a proved block gives its Lean name and the file and line of the theorem.

## Names and references

- The Lean namespace is `QCertBench`, the project's earlier name. Accepted statements are frozen, so the namespace was not renamed.
- Headers in the Lean files refer to `items/<ITEM>/ITEM.md`, to `AGENTS.md` and to review records. Those are files of the project's working repository, which is not part of this one.

## Licence

- Lean code: [Apache-2.0](LICENSE-APACHE-2.0).
- The block library (the page and the data in it): [CC BY 4.0](LICENSE-CC-BY-4.0).
- The page includes KaTeX, which is MIT-licensed; see [NOTICE](NOTICE).
