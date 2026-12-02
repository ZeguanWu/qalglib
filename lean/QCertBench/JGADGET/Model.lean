import QCertBench.PATTERNSEM.Model

/-!
# JGADGET: the `J(α)` gadget (definitions)

Item `JGADGET` (`items/JGADGET/ITEM.md`), library block `jgadget` (family MCALC; used by blocks
`czcnotpat`, `juniv` and `circtopattern`). This file only defines. `QCertBench.JGADGET.Statement`
states the item's claims. Later items build on this file, so every definition below is part of the
frozen statement.

## Sources

* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library
  source `DKP07`): the pattern `𝓗 := ({1, 2}, {1}, {2}, X_2^{s_1} M_1^0 E_12 N_2)` (§2.2, p. 7);
  its computation, "we have just proved `H = U_𝓗`" (§3.3, p. 12); §4, Eq. (7),
  `𝔍(α) := X_2^{s_1} M_1^{-α} E_12` with `I = {1}`, `O = {2}` on `V = {1, 2}`, Proposition 8's
  proof with `J(α) := (1/√2) [[1, e^{iα}], [1, -e^{iα}]]` and footnote 4 (`J(α) = HP(α)`,
  `P(α) = [[1, 0], [0, e^{iα}]]`, `X_2^{s_1} M_1^{-α} E_12 = X_2^{s_1} M_1^0 P(α)_1 E_12 = 𝓗 P(α)_1`)
  (p. 13).
* V. Danos, E. Kashefi, P. Panangaden, *Robust and parsimonious realisations of unitaries in the
  one-way model*, arXiv:quant-ph/0411071v1 (`DKP05`), §2 and §2.1, p. 2: `H`, `P(α)` and `J(α)` as
  above.
* A. Broadbent, E. Kashefi, *Parallelizing quantum circuits*, arXiv:0704.1736v1 (`BK09`), §7,
  Eq. (13), p. 16: the same pattern, `J(α) := X_2^{s_1} M_1^{-α} E_12`.

Formulas checked against rendered PDF pages on 2026-11-12 (DKP07 pp. 7, 12, 13; DKP05 pp. 2–3;
BK09 p. 16).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Qubit names.** The gadget is defined on any two distinct qubits `i ≠ j` of any type `Q` with
  decidable equality (item `PATTERN`'s patterns). The source's `1, 2` is the instance `i = 1`,
  `j = 2` (`Sanity.lean`, on `ℕ`). Later items place the gadget on other qubits.
* **The pattern as printed.** `jPattern i j h α` is DKP07's Eq. (7), `X_j^{s_i} M_i^{-α} E_ij`,
  read right to left: item `PATTERN`'s `ofPrinted`, written out as the reversed printed sequence
  (equal by `rfl`, `Sanity.jPattern_eq_ofPrinted`). Eq. (7) prints
  no preparation; the output qubit `j`, a non-input with no `N` command, is prepared in `|+⟩` at the
  start (item `PATTERN`'s convention, issue PATTERN-3; DKP07 p. 7: "the non-input qubits are all
  set to the `|+⟩` state"). `hPattern i j h` is `𝓗` as printed on p. 7, with its `N_j`.
* **Commands** (item `PATTERN`): `M_i^{-α}` is the `(X, Y)`-plane measurement of `i` at the angle
  `-α` with zero signals, so its outcome `b` applies the bra `⟨b_{-α}| = (⟨0| + (-1)^b e^{iα} ⟨1|)/√2`
  (item `PATTERNSEM`'s run with block `opengraph`'s basis, equal to item `PATTERN`'s `ketPM`);
  `X_j^{s_i}` is the correction `X` on `j` with the signal `s_i` (`Signal.out i`).
* **Matrices.** `J(α)` is defined by its printed matrix (`jMat`). `H` and `P(α)` are item
  `CIRCUIT`'s `hadamardMat` and `phaseMat α` (`R_φ = diag(1, e^{iφ})`), the sources' matrices.
* **One-qubit registers.** A branch map of the gadget goes from the register of `{i}` to that of
  `{j}` (item `PATTERNSEM`'s `branchMat`). `liftMat i j U` is the `2 × 2` matrix `U` between these
  registers, each label read at its single qubit: entry `(y, x)` is `U (y_j) (x_i)`.
-/

namespace QCertBench.JGADGET

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM

noncomputable section

universe u

/-- **`J(α)`** (DKP07 Proposition 8's proof, p. 13; DKP05 §2.1, p. 2; BK09 §7, p. 16):
`J(α) := (1/√2) [[1, e^{iα}], [1, -e^{iα}]]`. -/
def jMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
    !![1, Complex.exp ((α : ℂ) * Complex.I); 1, -Complex.exp ((α : ℂ) * Complex.I)]

variable {Q : Type u} [DecidableEq Q]

/-- **The pattern `𝔍(α)`** (DKP07 Eq. (7), p. 13; BK09 Eq. (13), p. 16), on the qubits `i ≠ j`:
`𝔍(α) := X_j^{s_i} M_i^{-α} E_ij` with `V = {i, j}`, `I = {i}`, `O = {j}`, as printed (no
preparation command; `j` is prepared in `|+⟩` at the start, item `PATTERN`'s `implicitPrep`). The
command list is the printed sequence reversed, which is item `PATTERN`'s `ofPrinted` written out
(`Sanity.jPattern_eq_ofPrinted`, by `rfl`), so that the sets `V`, `I`, `O` of the pattern are seen
as `{i, j}`, `{i}`, `{j}` when its registers are compared. -/
abbrev jPattern (i j : Q) (h : i ≠ j) (α : ℝ) : Pattern Q :=
  ⟨{i, j}, {i}, {j},
    [Cmd.X j (Signal.out i), Cmd.M i .XY (-α) Signal.zero Signal.zero, Cmd.E i j h].reverse⟩

/-- **The pattern `𝓗`** (DKP07 §2.2, p. 7), on the qubits `i ≠ j`:
`𝓗 := ({i, j}, {i}, {j}, X_j^{s_i} M_i^0 E_ij N_j)`, with its preparation written; the printed
sequence reversed, as for `jPattern` (`Sanity.hPattern_eq_ofPrinted`). -/
abbrev hPattern (i j : Q) (h : i ≠ j) : Pattern Q :=
  ⟨{i, j}, {i}, {j},
    [Cmd.X j (Signal.out i), Cmd.M i .XY 0 Signal.zero Signal.zero, Cmd.E i j h, Cmd.N j].reverse⟩

/-- **A `2 × 2` matrix between the registers of the single qubits `i` and `j`**: entry `(y, x)` is
`U (y_j) (x_i)`. -/
def liftMat (i j : Q) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (VQubits {a // a ∈ ({j} : Finset Q)}) (VQubits {a // a ∈ ({i} : Finset Q)}) ℂ :=
  Matrix.of fun y x => U (y ⟨j, Finset.mem_singleton_self j⟩) (x ⟨i, Finset.mem_singleton_self i⟩)

end

end QCertBench.JGADGET
