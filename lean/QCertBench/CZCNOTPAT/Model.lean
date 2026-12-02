import QCertBench.JGADGET.Model

/-!
# CZCNOTPAT: standard patterns for `∧Z`, the wire, `P(α)`, the general rotation and CNOT
# (definitions)

Item `CZCNOTPAT` (`items/CZCNOTPAT/ITEM.md`), library block `czcnotpat` (families MCALC and
MBUNIV). This file only defines; `QCertBench.CZCNOTPAT.Statement` states the item's claims. The
patterns are item `PATTERN`'s, their semantics item `PATTERNSEM`'s, `J(α)` and the one-qubit lifts
item `JGADGET`'s. Later items (JUNIV, CIRCTOPATTERN, CLIFFORDROUND) use these definitions, so every
definition below is part of the frozen statement.

## Sources

* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (library
  source `DKP07`): §4, Eq. (8), p. 13; §6, pp. 20–23 (teleportation, the `z`-rotation and `P(α)`,
  the general rotation, CNOT).
* A. Broadbent, E. Kashefi, *Parallelizing quantum circuits*, arXiv:0704.1736v1 (`BK09`): §7,
  Eqs. (14)–(15), pp. 16, 19.

Checked on rendered pages on 2026-11-12 (DKP07 pp. 13, 20–23; BK09 pp. 16, 19).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The patterns as printed.** Qubits are named `1, …, n` as DKP07 prints them (`ℕ`); the command
  list is the printed sequence reversed (item `PATTERN`'s `ofPrinted`, `Sanity` checks it), and the
  non-input qubits have no `N` command, as printed, so they are prepared in `|+⟩` at the start (item
  `PATTERN`'s `implicitPrep`).
* **Commands.** `M_i^α` is `M i .XY α 0 0`, `M^x` is `M^0`; `[M_i^α]^s` (an X-dependent
  measurement) is `M i .XY α s 0`; `X_i^s`, `Z_i^s` with `s` a sum of outcomes (`s_2 + s_4`) are item
  `PATTERN`'s corrections with that signal. DKP07's chain `E_{12345}` is `E_45 E_34 E_23 E_12` in the
  printed order (as `E_123` stands for `E_23 E_12`, p. 21).
* **The unitaries.** `∧Z` (`czMat`) is `diag(1, 1, 1, −1)` on the register of `{1, 2}` (BK09 p. 16);
  the identity and `P(α)` from qubit 1 to qubit 3, and the rotation `R(α, β, γ) = J(0) J(−α) J(−β)
  J(−γ)` (DKP07 p. 22) from qubit 1 to qubit 5, are item `JGADGET`'s `liftMat` of `2 × 2` matrices;
  `∧X` with control 1 and target 2 (`cnotMat`) maps `|a⟩_1 |b⟩_2` to `|a⟩_1 |b ⊕ a⟩_4` (DKP07 p. 23:
  outputs `{1, 4}`).
-/

namespace QCertBench.CZCNOTPAT

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM
  QCertBench.JGADGET
open Cmd Signal

noncomputable section

/-! ## The patterns -/

/-- **`∧𝒵 := E_12`** (DKP07 Eq. (8), p. 13; BK09 Eq. (14), p. 16), with `V = I = O = {1, 2}`. -/
abbrev czPattern : Pattern ℕ :=
  ⟨{1, 2}, {1, 2}, {1, 2}, [E 1 2 (by decide)]⟩

/-- **The wire** `X_3^{s_2} Z_3^{s_1} M_2^0 M_1^0 E_23 E_12` (DKP07 p. 20, teleportation with
`α = β = 0`; BK09 Eq. (15), p. 19), with `V = {1, 2, 3}`, `I = {1}`, `O = {3}`. -/
abbrev wirePattern : Pattern ℕ :=
  ⟨{1, 2, 3}, {1}, {3},
    [X 3 (out 2), Z 3 (out 1), M 2 .XY 0 zero zero, M 1 .XY 0 zero zero,
      E 2 3 (by decide), E 1 2 (by decide)].reverse⟩

/-- **The pattern for `P(α)`** `X_3^{s_2} Z_3^{s_1} M_2^0 M_1^{-α} E_23 E_12` (DKP07 p. 22, the
`z`-rotation pattern, "with the same pattern an implementation of the phase operator"), with
`V = {1, 2, 3}`, `I = {1}`, `O = {3}`. -/
abbrev phasePattern (α : ℝ) : Pattern ℕ :=
  ⟨{1, 2, 3}, {1}, {3},
    [X 3 (out 2), Z 3 (out 1), M 2 .XY 0 zero zero, M 1 .XY (-α) zero zero,
      E 2 3 (by decide), E 1 2 (by decide)].reverse⟩

/-- **The general rotation** `X_5^{s_2 + s_4} Z_5^{s_1 + s_3} M_4^0 [M_3^α]^{s_2} [M_2^β]^{s_1}
M_1^γ E_12345` (DKP07 p. 22), with `V = {1, …, 5}`, `I = {1}`, `O = {5}`; `E_12345` is the chain
`E_45 E_34 E_23 E_12`. -/
abbrev rotationPattern (α β γ : ℝ) : Pattern ℕ :=
  ⟨{1, 2, 3, 4, 5}, {1}, {5},
    [X 5 (out 2 + out 4), Z 5 (out 1 + out 3), M 4 .XY 0 zero zero, M 3 .XY α (out 2) zero,
      M 2 .XY β (out 1) zero, M 1 .XY γ zero zero,
      E 4 5 (by decide), E 3 4 (by decide), E 2 3 (by decide), E 1 2 (by decide)].reverse⟩

/-- **CNOT** `X_4^{s_3} Z_4^{s_2} Z_1^{s_2} M_3^0 M_2^0 E_13 E_23 E_34` (DKP07 p. 23), with
`V = {1, 2, 3, 4}`, `I = {1, 2}`, `O = {1, 4}`. -/
abbrev cnotPattern : Pattern ℕ :=
  ⟨{1, 2, 3, 4}, {1, 2}, {1, 4},
    [X 4 (out 3), Z 4 (out 2), Z 1 (out 2), M 3 .XY 0 zero zero, M 2 .XY 0 zero zero,
      E 1 3 (by decide), E 2 3 (by decide), E 3 4 (by decide)].reverse⟩

/-! ## The unitaries -/

/-- **`∧Z`** on the register of `{1, 2}` (BK09 p. 16: `diag(1, 1, 1, −1)`). -/
def czMat :
    Matrix (VQubits {a // a ∈ ({1, 2} : Finset ℕ)}) (VQubits {a // a ∈ ({1, 2} : Finset ℕ)}) ℂ :=
  Matrix.diagonal fun x => if x ⟨1, by decide⟩ = 1 ∧ x ⟨2, by decide⟩ = 1 then -1 else 1

/-- **`R(α, β, γ) = J(0) J(−α) J(−β) J(−γ)`** (DKP07 p. 22; item `JGADGET`'s `jMat`). -/
def rotMat (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  jMat 0 * jMat (-α) * jMat (-β) * jMat (-γ)

/-- **`∧X` with control 1 and target 2**, the target's output on qubit 4 (DKP07 p. 23): entry
`(y, x)` is `1` if `y_1 = x_1` and `y_4 = x_2 + x_1`, else `0`. -/
def cnotMat :
    Matrix (VQubits {a // a ∈ ({1, 4} : Finset ℕ)}) (VQubits {a // a ∈ ({1, 2} : Finset ℕ)}) ℂ :=
  Matrix.of fun y x =>
    if y ⟨1, by decide⟩ = x ⟨1, by decide⟩ ∧ y ⟨4, by decide⟩ = x ⟨2, by decide⟩ + x ⟨1, by decide⟩
    then 1 else 0

end

end QCertBench.CZCNOTPAT
