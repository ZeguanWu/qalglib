# QAlgLib

QAlgLib is a Lean 4 library and dependency blueprint for quantum algorithms and quantum information, built on Lean `v4.35.0` and Mathlib `v4.35.0`.

- **Interactive blueprint** (`index.html`): 81 algorithm families from 161 papers and textbooks, decomposed into 287 shared building blocks with side-by-side paper and Lean statements. Page: https://zeguanwu.github.io/qalglib/
- **Lean 4 package** (`lean/`): one Lake project (`QAlgLib`) containing the statements, definitions, and proofs.

[![QAlgLib: algorithm families and dependency blueprint](img/qalglib-home.png)](img/qalglib-graph.png)

Library version: `2026-12-29` (see `VERSION`).

## Building and checking

```bash
cd lean
lake exe cache get                 # download prebuilt Mathlib v4.35.0
lake build QAlgLib.QPE.Main        # build one item
lake build QAlgLib.QPE.Audit       # print axioms of that item's main theorem
lake build                         # build all ~2,330 modules
```

On macOS/Linux, if `lake exe cache get` reports `Too many open files`, run `ulimit -n 10240` first.

Each module folder `lean/QAlgLib/<ITEM>/` typically contains:

- `Statement.lean` (plus optional `Defs.lean` or `Model.lean`): definitions and target proposition `Statement`.
- `Main.lean`: proof of `theorem statement : Statement`.
- `Sanity.lean`: satisfiability instances for the hypotheses.
- `Audit.lean`: `#print axioms` check (`propext`, `Classical.choice`, and `Quot.sound` only).

Notes on special cases:

- Items with multiple readings or parts use `Statement2.lean`, `Statement3.lean`, etc. In two items the first `Statement` is kept but not proved as it stands, and `Statement2` is the proved one: `ODETAYLORLS` (no proof of its claim `Theorem7`; the rest is `statement_of_theorem7`) and `BOOLORCL` (no proof of its claim `BooleanOracle`).
- Some theorems take a published result that is not proved in Lean as an explicit hypothesis, never as an axiom. These results are stated in `lean/QAlgLib/FLAGGED/`:
  - Golden–Thompson inequality (`GoldenThompson.lean`): `MMW.statement2`, `MMW.statement3`, `BSSDP.statement`.
  - Worst-case single-qubit Clifford+T approximation (`SingleQubitCliffordT.lean`): `TANPROD.statement`, `TANUCU.statement`, `TANUSYN.statement`, `LIUSELECT.statementPart3`, `LIUUSYN.statement`, and one claim each in `EXACTAMP.statement` (`LemmaV3`), `BLOCKDIL.statement` (`LemmaIV2`), `YZZUSYN.statement` (`TheoremV4`) and `LIUUSYN.statementPart1` (`synthesis`).
  - Lower bound on the covering numbers of the unitary group (`UnitaryCovering.lean`): `GKWPACK2.statement`, `GKWLOWER2.statement`.
- A few items provide definitions only: `PINVSTATE`, `GLSSOLVER` and `DILATION` (`Defs.lean`, `Sanity.lean`) and `CODEACCESS` (`Model.lean`).

## Reusing QAlgLib for new papers

QAlgLib exports shared finite-dimensional qubit models and theorems across circuits, Born-rule measurement, black-box query complexity, QFT/QPE, amplitude amplification, block-encodings, LCU, qubitization, QSP, QSVT, Trotter and sparse Hamiltonian simulation, density operators, CPTP channels, trace distance, fidelity, diamond norm, Pauli/Clifford stabilizers, MBQC patterns, QLSP, and MMW/SDP.

To formalize a new paper on top of `lean/QAlgLib/` with an AI coding agent (**Claude Code**, **Codex**, **Antigravity**, **Cursor**), use **[PROMPT.md](PROMPT.md)** or the interactive prompt builder under **Reuse & Prompt** on https://zeguanwu.github.io/qalglib/.

## Contributing and statement audits

- **Confirm a statement:** After comparing a block's side-by-side paper and Lean statements on https://zeguanwu.github.io/qalglib/, click **`✓ Confirm statement`** on the block card to record a human verification (credited with a `Human-verified` badge on the block).
- **Report a mismatch:** Click **`⚑ Report mismatch`** on any block card (or open an issue) to flag a narrowed assumption, definition discrepancy, or source typo.
- **Add new formalizations:** Pull requests adding new `lean/QAlgLib/<MODULE>/` packages with `Statement.lean`, `Sanity.lean`, `Main.lean`, and `Audit.lean` (see **[PROMPT.md](PROMPT.md)**) are welcome.

## Contributors

- [Zeguan Wu](https://github.com/ZeguanWu)
- [Dongwei Shi](https://github.com/DongDongShiShi)

## License

- Lean code: [Apache-2.0](LICENSE-APACHE-2.0).
- Blueprint and block data: [CC BY 4.0](LICENSE-CC-BY-4.0).
- Bundled KaTeX assets: MIT (see [NOTICE](NOTICE)).
