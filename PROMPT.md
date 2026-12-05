# Formalizing Your Own Quantum Paper on Top of QAlgLib — AI Agent Prompt

Copy the prompt block below into your AI coding agent (**Claude Code**, **Codex**, **Antigravity**, **Cursor**, etc.) and fill in your paper path / arXiv ID at the top. By default it instructs the agent to formalize the **entire paper** (all proved theorems, propositions, lemmas, and corollaries); you can optionally narrow `Target scope` to specific theorems.

The prompt gives your agent:
1. **Zero-friction Lean 4 + Mathlib `v4.35.0` setup** (reusing QAlgLib's prebuilt Mathlib cache and building only your target module rather than all ~2,060 library modules);
2. **An exact map of QAlgLib's shared quantum models & reusable theorems** (`QCertBench.*`) so the agent imports existing circuits, query models, block-encodings, LCU, QSP, QSVT, Trotter bounds, density matrices, trace distance, fidelity, Pauli/Clifford results, and MBQC patterns instead of reinventing them;
3. **Strict statement-fidelity, block-reuse accounting, and paper dependency graph** (non-vacuity proofs in `Sanity.lean`, universal oracle hypotheses, quantifier-order preservation, zero `sorry`/custom `axiom`s, plus `AUDIT_REPORT.md` and an interactive `DEPENDENCY_GRAPH.html` showing which QAlgLib blocks were reused, what new blocks had to be added, and the paper's full dependency DAG).

---

## Copy-Paste Prompt

```markdown
You are formalizing all proved results of a quantum-algorithms / quantum-information paper in Lean 4 on top of **QAlgLib** (`https://github.com/ZeguanWu/qalglib`, interactive block library: `https://zeguanwu.github.io/qalglib/`).

### Target to formalize
- **Paper (PDF / TeX path or arXiv ID):** [YOUR_PAPER_PATH_OR_ARXIV_ID]
- **Target scope:** Entire paper — formalize ALL main theorems, propositions, lemmas, and corollaries proved in the paper (and all definitions/constructions they rest on), in bottom-up dependency order *(or replace this line with specific theorem numbers, e.g. Theorem 1 and Corollary 2)*
- **New Lean module folder name:** `<MODULE>` *(choose a concise UPPERCASE identifier from the paper's topic, e.g. `MYPAPER`; files will live under `lean/QCertBench/<MODULE>/`)*

---

### 1. Environment & Fast Incremental Build Setup

1. **Workspace setup** (choose Option A unless the user explicitly asks for a standalone repository):
   - **Option A — Inside a clone of QAlgLib (recommended, fastest):**
     ```bash
     git clone https://github.com/ZeguanWu/qalglib.git qalglib   # skip if already cloned
     cd qalglib/lean
     ulimit -n 10240                  # macOS/Linux: avoids "Too many open files" when unpacking Mathlib cache (skip on Windows)
     lake exe cache get               # downloads prebuilt Mathlib v4.35.0 binaries (~4-6 GB)
     ```
     Place your new files in `lean/QCertBench/<MODULE>/` (`Defs.lean`, `Statement.lean`, `Sanity.lean`, proof helpers, `Main.lean`, `Audit.lean`). No edit to `lakefile.toml` is needed.
   - **Option B — Standalone Lake project depending on QAlgLib:**
     Pin `lean-toolchain` to `leanprover/lean4:v4.35.0` (matching QAlgLib's Lean `v4.35.0` and Mathlib `v4.35.0`), add to `lakefile.toml`:
     ```toml
     [[require]]
     name = "QCertBench"
     git = "https://github.com/ZeguanWu/qalglib.git"
     subDir = "lean"
     rev = "main"
     ```
     then run `ulimit -n 10240` (macOS/Linux), `lake update`, and `lake exe cache get`.

2. **Critical build rules:**
   - **NEVER run bare `lake build`** (it builds all ~2,060 modules in QAlgLib and takes a long time). Always build ONLY the specific module you are checking, e.g.:
     ```bash
     lake build QCertBench.<MODULE>.Statement
     lake build QCertBench.<MODULE>.Sanity
     lake build QCertBench.<MODULE>.Main
     lake build QCertBench.<MODULE>.Audit
     ```
     Lake automatically compiles only the transitive `QCertBench.*` dependencies your file imports.
   - **NEVER run `lake update` inside QAlgLib** or change `lean-toolchain` / `lake-manifest.json`. QAlgLib is pinned to Lean `v4.35.0` and Mathlib `v4.35.0`.
   - **NEVER edit existing `lean/QCertBench/<EXISTING_ITEM>/` files** — QAlgLib's accepted statements are frozen by SHA-256 hash. Import and reuse them as-is.

---

### 2. Reuse QAlgLib First — Shared Models & Entry Points

Before defining any quantum object or proving any background lemma, **search `lean/QCertBench/`** (245 formalized items) and Mathlib `v4.35.0`. Note that QAlgLib's Lean namespace is `QCertBench` (historical project name).

Start from QAlgLib's shared models whenever they match your paper's execution/access model:

| Domain | Import module | Namespace & key declarations to reuse |
|---|---|---|
| **Qubit registers, gates, circuits, Born-rule measurement** | `QCertBench.CIRCUIT.Model`, `QCertBench.CIRCUIT.Basic` | `namespace QCertBench.CIRCUIT`: `Qubits n`, `State n`, `Op n`, `ket`, `act`, `tensor`, `embed`, `op1`, `controlled`, `Gate`, `Instr`, `Circuit`, `Circuit.eval`, `Circuit.size`, `Circuit.count`, `measProj`, `prob` |
| **Black-box query model & access permissions** | `QCertBench.AA.Query` | `namespace QCertBench.Query`: `Access` (`inverse`, `controlled` flags), `BoxSym`, `QSym`, `Program`, `Program.eval`, `Program.run`, `Program.queries`, `Program.calls`, `bitOracle`, `phaseOracle` |
| **Amplitude amplification, QFT, Phase estimation** | `QCertBench.ROT2.Main`, `QCertBench.AA.Main`, `QCertBench.AAUNK.Main`, `QCertBench.QFT.Defs`, `QCertBench.QPE.Defs`, `QCertBench.QPE.Main` | `QCertBench.AA.statement`, `QCertBench.QFT.qftCircuit`, `QCertBench.QPE.qpeProgram`, `QCertBench.QPE.circDist`, `QCertBench.QPE.statement` |
| **Block-encodings & algebra of block-encodings** | `QCertBench.BLOCKENC.Model`, `QCertBench.BELINCOMB.Main`, `QCertBench.BEPROD.Main` | `namespace QCertBench.BLOCKENC`: `IsBlockEncoding α a ε A U`, `IsStandardForm`, linear combinations (`BELINCOMB`), products (`BEPROD`) |
| **LCU, Qubitization, QSP, QSVT** | `QCertBench.LCUEXACT.Main`, `QCertBench.QUBITIZATION.Model`, `QCertBench.QSPCHAR.Main`, `QCertBench.QSP.Main`, `QCertBench.QSVT.Main` | `QCertBench.QUBITIZATION.sig`, `IsIterate`; `QCertBench.QSP.theorem2`, `QCertBench.QSP.core`; `QCertBench.QSVT.statement` (both parities, real/complex polynomials) |
| **Product formulas, Sparse access & Hamiltonian simulation** | `QCertBench.TROTTER.Statement`, `QCertBench.TROTTER.Main`, `QCertBench.HAMSIM.Sparse`, `QCertBench.TAYLORSIM.Main`, `QCertBench.QUBSIM.Main` | `QCertBench.TROTTER.productFormula`, `IsOrder`; `namespace QCertBench.Sparse`: `IsRowSparse`, `ValueCode`, `IsRowOracle`, `IsValueOracle`, `IsPositionOracle` |
| **Density matrices, channels, trace distance, fidelity, diamond norm, SVD** | `QCertBench.DENSITY.Model`, `QCertBench.CPTP.Main`, `QCertBench.TRACEDIST.Main`, `QCertBench.FIDELITY.Main`, `QCertBench.UHLMANN.Main`, `QCertBench.HELSTROM.Main`, `QCertBench.DIAMOND.Main`, `QCertBench.SVD.Main` | `namespace QCertBench.DENSITY`: `IsDensity`, `trA`, `trB`, `IsPurification`; `QCertBench.TRACEDIST.traceNorm`, `traceDist`; `QCertBench.SVD.outer` |
| **Pauli strings, Clifford group, Stabilizers, MBQC** | `QCertBench.PAULI.Main`, `QCertBench.JORDANWIGNER.Main`, `QCertBench.PATTERN.Model`, `QCertBench.PATTERN.Main` | `QCertBench.PAULI` (`pauliMat`, `pauliString`, Clifford/stabilizer theorems); `QCertBench.PATTERN` (measurement-based patterns & semantics) |
| **Quantum linear systems & SDP / MMW** | `QCertBench.QLSP.Model`, `QCertBench.QLSP.StatePrep`, `QCertBench.MMW.Defs`, `QCertBench.MMW.Main` | `QCertBench.QLSP.IsQLSPMatrix`, `solState`, `Solves`; `QCertBench.MMW.SDP`, `mmwIterate` |

**Reuse rules:**
- Search `lean/QCertBench/` with `grep`/`rg` (or inspect `index.html`) to find existing items on related topics (e.g. `CHEBTRUNC`, `JACOBIANGER`, `FOURIERLOW`, `EFFGAP`, `MARKOV`, `ADVPOS`, `QUERYPOLY`, `HYBRID`, `DUHAMEL`, `RIESZ`, `ADIABATIC`, `DISCADIAB`, `SHADOWS`, `DFE`).
- **A matching name is not automatic reuse:** read `<ITEM>/Statement.lean` and `<ITEM>/Main.lean` to verify that hypotheses, normalization conventions, and cost units match your paper (note: a few items such as `PINVSTATE`, `GLSSOLVER`, `DILATION`, and `CODEACCESS` formalize definitions only and have no `Main.lean`). Do not force QAlgLib's model onto a paper whose theorem genuinely uses a different mathematical model — define what is specific to the paper cleanly on top of Mathlib/QAlgLib.
- Verify every Mathlib identifier with `#check` or grep in `.lake/packages/mathlib` rather than guessing names.

---

### 3. Non-Negotiable Fidelity & Anti-Cheating Rules

1. **Zero unproved code:** No `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `@[implemented_by]`, or `@[extern]`. `#print axioms` on every main theorem must list **only** `[propext, Classical.choice, Quot.sound]`.
2. **Oracles stay universally quantified hypotheses:** Anything the paper treats as a black-box oracle or input assumption must be universally quantified (`∀ U, ...`). Never instantiate an oracle as a concrete matrix, and never grant `inverse` or `controlled` access that the paper does not grant (`QCertBench.Query.Access` enforces this in syntax).
3. **Subroutines used by the proof must be proved (or imported from QAlgLib/Mathlib):** Never turn an internal lemma or cited subroutine into an `axiom` or hidden oracle.
   - *Exception:* If the paper relies on a major external theorem whose proof is outside the paper and not yet in QAlgLib/Mathlib, **ask the user first**; if approved as an explicit prerequisite, state that external theorem cleanly as a standalone `Prop` definition (verified non-vacuous) and pass it as an **explicit hypothesis** `ExternalThm → MainStatement` — **never** as an `axiom`.
4. **Unproved claims in the paper stay out & are disclosed:** If the paper asserts a remark or side complexity claim without proof (e.g. citing another paper for classical precomputation runtime), exclude that unproved clause rather than faking it, and document the exclusion explicitly. If a printed constant or inequality in the paper has a typo, formalize what the paper's own proof establishes, quote the printed formula alongside it, and provide a counterexample to the typo if applicable.
5. **Strict quantifier order & Big-O constants:**
   - Choose explicit Big-O constants (`∃ C > 0`) and public parameters **first** → then construct the algorithm/circuit/phases (`∃ prog` or explicit `def`, **independent** of hidden oracle internals or unknown amplitudes!) → then quantify universally over all valid oracles and inputs (`∀ W ψ, ...`).
   - Compute query counts (`Program.queries`, `Program.calls`) and gate counts (`Circuit.size`, `Circuit.count`) on the **exact same program** whose correctness and success probability are proved.
   - Return borrowed/ancilla registers **jointly** with the system state (`|0⟩ ⊗ ...`), not merely in marginal trace, whenever coherent composition matters.
6. **Non-vacuity (`Sanity.lean`) is mandatory:** Never hide conclusions inside `structure` fields or define placeholder predicates (`:= True` or unsatisfiable hypotheses). You MUST prove in `Sanity.lean` that **all hypotheses of every main theorem hold simultaneously** on concrete nontrivial instances across the paper's parameter range.

---

### 4. Step-by-Step Workflow & Required Deliverables

Work through these four phases in order:

#### Phase 1 — Read the Source, Decompose & Map to QAlgLib
1. Read the entire paper (or the specified target theorems and their full proofs/appendices) carefully. Check every formula against the TeX source or rendered PDF page images (plain `pdftotext` drops `√`, `†`, norms, subscripts, and minus signs).
2. Build a bottom-up dependency map of all definitions, lemmas, and main theorems in scope, identifying every QAlgLib module and Mathlib theorem you can reuse directly.
3. List every **reading / modeling choice** explicitly (implicit domain assumptions, register wire ordering, meaning of "success" and error norm, exact vs asymptotic counts, any excluded unproved clauses).

#### Phase 2 — Draft `Statement.lean` + `Sanity.lean` (Before Proving!)
Create `lean/QCertBench/<MODULE>/`:
1. `Defs.lean` *(optional, if shared definitions are sizable)* and **`Statement.lean`**:
   - Put a thorough top `/-! ... -/` module docstring quoting the paper's verbatim statements & numbered equations under `## Source` and listing all modeling choices under `## Model` and exclusions under `## Not stated`.
   - Give every `def` and every named `Prop` claim (e.g. `Theorem1`, `Lemma2`, `Corollary3`) a clear `/-- ... -/` docstring citing the exact theorem/equation number in the paper.
   - Assemble the top-level target proposition `def Statement : Prop := ...` as the conjunction of all target claims in scope (or split independent sections into `Statement.lean`, `Statement2.lean`, etc. if the paper has multiple standalone parts). Statement files define and state; they prove nothing.
2. **`Sanity.lean`**:
   - For **every** main claim in scope, prove simultaneous satisfiability of all its hypotheses (`hyps_hold`) on concrete nontrivial instances so vacuous truth is impossible, plus sanity lemmas checking key definitions on small examples.
3. Compile both (`lake build QCertBench.<MODULE>.Statement QCertBench.<MODULE>.Sanity`).
   - *If running interactively with the author:* pause briefly to show the Natural ↔ Lean statement comparison and reading choices, or record a SHA-256 hash of `Statement.lean` before starting Phase 3 so the statement is never silently weakened during proving!

#### Phase 3 — Modular Proof (`Main.lean`)
1. Prove the theorem following the paper's proof route in small, fast-compiling files (`Basic.lean`, `Core.lean`, etc., ideally `< 400` lines each) culminating in `Main.lean` (`theorem statement : Statement := ...`).
   - *Lean 4 tactic tips:* Avoid `nlinarith` in large contexts (it hits the 200,000-heartbeat limit; use `linarith` with explicit `mul_nonneg` / `sq_nonneg` facts). Note that `omega` treats `set` variables and their unfolded forms as distinct atoms — state index bounds as small standalone lemmas.
   - If you discover during proving that the paper's statement genuinely requires a corrected constant or missing hypothesis, **do NOT silently edit `Statement.lean`** — report the mathematical finding clearly (with a counterexample if the printed form is false) and put any revised statement in `Statement2.lean`.

#### Phase 4 — Kernel Audit, Block Decomposition Report & Paper Dependency Graph
1. **Kernel & axiom check:** Create **`Audit.lean`** importing `QCertBench.<MODULE>.Main` and `Sanity`, with `#print axioms QCertBench.<MODULE>.statement` (and each component theorem). Run `lake build QCertBench.<MODULE>.Audit` and verify that the ONLY axioms printed are `[propext, Classical.choice, Quot.sound]`, and grep your folder to confirm zero occurrences of `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `native_decide`, `implemented_by`, or `extern`.
2. **Write `lean/QCertBench/<MODULE>/AUDIT_REPORT.md`** for the paper's human author(s), containing ALL five sections below:
   - **(a) Side-by-side `Paper ↔ Lean` correspondence & quantifier check** mapping every definition, equation, hypothesis, lemma, theorem, and corollary in the paper to its Lean declaration (`file:line`), plus quantifier-order / cost-model verification and `#print axioms` output;
   - **(b) Reused QAlgLib Blocks (`Used Blocks`)**: a structured table listing every existing QAlgLib block and `QCertBench.*` module actually used by the proof (`| QAlgLib block ID | Lean module & declarations | Role in this paper's proof |`), plus key Mathlib theorems relied on;
   - **(c) Additional Blocks Needed Beyond QAlgLib (`New Blocks`)**: explicitly inventory everything that was NOT already in QAlgLib and had to be formalized fresh, split into:
     1. *New reusable building blocks* (general-purpose definitions, subroutines, or lemmas worthy of adding to QAlgLib — give each a proposed block ID/title, mathematical statement, Lean `file:line`, and upstream dependencies);
     2. *Paper-specific target theorems & assembly glue* (claims unique to this paper);
     3. *Explicit external hypotheses* (if any unformalized external theorem was passed as a `Prop` hypothesis);
   - **(d) Paper Dependency Graph (`Mermaid`)**: a bottom-up `mermaid` `flowchart BT` diagram (`A --> B` means "`B` is built on `A`", matching QAlgLib's blueprint convention) grounded strictly in the actual Lean proof dependencies, visually distinguishing **Reused QAlgLib blocks** (green), **Newly added reusable blocks** (blue), and **Paper target theorems** (dark);
   - **(e) Modeling choices, corrections & exclusions**: every reading choice, any corrected typo (with counterexample if false as printed), and any unproved side claim excluded from `Statement.lean`.
3. **Generate `lean/QCertBench/<MODULE>/DEPENDENCY_GRAPH.html`**: a self-contained single-file interactive HTML dependency graph of the paper (zero external network/CDN dependencies so it opens directly in any browser):
   - Color-code **● Reused QAlgLib blocks** (green), **★ Newly added blocks** (blue), and **◆ Paper target theorems** (dark), laid out bottom-up with every directed edge `A → B` verified against actual Lean definition/theorem references;
   - Support mouse-wheel zoom, drag-to-pan, hover to trace upstream/downstream dependencies, and clicking any block node to inspect its Natural statement, paper locator (e.g. `Lemma 2`, `Theorem 1`), Lean declaration (`file:line`), and reuse status (`Reused from QAlgLib` vs `New block` vs `Paper target`).
```
