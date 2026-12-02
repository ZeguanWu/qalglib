import QCertBench.JGADGET.Model
import QCertBench.EXACTUNIV.Model
import QCertBench.PAULI.Model

/-!
# JUNIV: universality of `{J(α), ∧Z}` (definitions)

Item `JUNIV` (`items/JUNIV/ITEM.md`), library block `juniv` (MCALC's last item). This file only
defines. `QCertBench.JUNIV.Statement` states the item's claims. Later items (block `circtopattern`)
build on these definitions, so they are part of the frozen statement.

## Sources

* V. Danos, E. Kashefi, P. Panangaden, *Robust and parsimonious realisations of unitaries in the
  one-way model*, arXiv:quant-ph/0411071v1 (library source `DKP05`): §2, p. 2 (`X, Z, H, P(α)`);
  §2.1, pp. 2–3 (`J(α)`, its identities, Eq. (1), Lemma 1 with Eqs. (2)–(5)); §2.2, pp. 3–4 (`∧U`,
  `∧Z := diag(1, 1, 1, −1)`, Lemma 2 with its proof, Theorem 1).
* V. Danos, E. Kashefi, P. Panangaden, *The measurement calculus*, arXiv:0704.1263v1 (`DKP07`), §4,
  Proposition 8, p. 13.

Formulas checked against rendered PDF pages on 2026-11-12 (DKP05 pp. 2–4; DKP07 p. 13).

## Model (each point is a reading choice listed in `ITEM.md`)

* **The generators.** `J(α)` is item JGADGET's `jMat α`, `(1/√2) [[1, e^{iα}], [1, −e^{iα}]]`.
  `∧Z` is item CIRCUIT's `controlled` applied to item PAULI's `σ_z` (`pauliZMat`), the matrix
  `diag(1, 1, 1, −1)` that DKP05 prints (`czOp`).
* **Circuits** over `{J(α), ∧Z}` are item CIRCUIT's circuits over the alphabet `JGate`, whose symbols
  are `J(α)` (one qubit) and `∧Z` (two qubits), each meaning its matrix (`jgMat`), as item
  EXACTUNIV's circuits over `{R_φ, R_y, CNOT}`.
* **Two qubits** (Lemma 2). Qubit 1 (the control of `∧U_12`) is wire `0`, qubit 2 is wire `1`;
  `J_i(θ)` is `J(θ)` on qubit `i` and the identity on the other (`J1`, `J2`); `∧U_12` is item
  CIRCUIT's `controlled (op1 U)`, control on wire `0`. Products of operators are read right to left,
  as DKP05 writes them (`AXBXC` applies `C` first).
-/

namespace QCertBench.JUNIV

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.JGADGET

noncomputable section

/-- **`∧Z`** (DKP05 §2.2, p. 3: `∧Z := diag(1, 1, 1, −1)`): item CIRCUIT's controlled `σ_z`, control
on the first wire. -/
abbrev czOp : Op 2 :=
  controlled (op1 pauliZMat)

/-- The gate symbols of DKP05 Theorem 1: `J(α)` on one qubit and `∧Z` on two. -/
inductive JGate : ℕ → Type
  /-- `J(α)`. -/
  | J (α : ℝ) : JGate 1
  /-- `∧Z`. -/
  | CZ : JGate 2

/-- The matrix of a symbol: `J(α) ↦ jMat α`, `∧Z ↦ czOp`. -/
def jgMat : (k : ℕ) → JGate k → Op k
  | _, .J α => op1 (jMat α)
  | _, .CZ => czOp

/-- A one-qubit operator on wire `t` of two wires, the identity on the other. -/
def onWire2 (t : Fin 2) (A : Matrix (Fin 2) (Fin 2) ℂ) : Op 2 :=
  embed ⟨fun _ => t, fun i j _ => Subsingleton.elim i j⟩ (op1 A)

/-- `J_1(θ)`: `J(θ)` on qubit 1 (wire `0`). -/
abbrev J1 (θ : ℝ) : Op 2 :=
  onWire2 0 (jMat θ)

/-- `J_2(θ)`: `J(θ)` on qubit 2 (wire `1`). -/
abbrev J2 (θ : ℝ) : Op 2 :=
  onWire2 1 (jMat θ)

end

end QCertBench.JUNIV
