import QCertBench.LCUEXACT.Model

/-!
# LCU2: adding two unitaries with one ancilla (definitions)

Item `LCU2` (`items/LCU2/ITEM.md`), library block `lcu2`. This file only defines; it states and
proves nothing. `QCertBench.LCU2.Statement` states the item's claims about these definitions.
Item `LCUCW` (the LCU family's target) builds on this file, so every definition below is part of
the frozen statement.

## Source

A. M. Childs, N. Wiebe, *Hamiltonian simulation using linear combinations of unitary operations*,
arXiv:1202.5822v1 (library source `CW12`), **Lemma 2** with its proof, Eqs. (2)–(4) (p. 2), and
Fig. 1 (p. 3). Checked against rendered pages 2 and 3 on 2026-11-10.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Registers** are item `CIRCUIT`'s: the ancilla is wire `0` of a `1 + n`-qubit register and the
  state `|ψ⟩` the last `n` wires (`U_a, U_b ∈ ℂ^{2^n × 2^n}`, CW12 Lemma 2), in item `LCUEXACT`'s
  order (index register first).
* **`V_κ`** is the printed matrix (2), `vK κ`.
* **The protocol** before the measurement is item `LCUEXACT`'s `lcuOp A (select 1 U)` with one index
  qubit, `A = V_κ` and the terms `U_0 = U_a`, `U_1 = U_b` (`pair`): `(V_κ† ⊗ I)` after
  `|0⟩⟨0| ⊗ U_a + |1⟩⟨1| ⊗ U_b` after `(V_κ ⊗ I)`. As gates (Fig. 1) the middle factor is a
  zero-controlled `U_a` (`zeroControlled`, CIRCUIT's `controlled` between two `X` on the ancilla) and
  a controlled `U_b` (CIRCUIT's `controlled`).
* **The measurement** of the ancilla in the computational basis is CIRCUIT's `measProj` on wire `0`;
  outcome `0` is success, outcome `1` failure.
* **The operators** `U_a`, `U_b` are universally quantified unitaries, used once each in controlled
  form, as the proof does; no program and no count (as item LCUEXACT, R7).
-/

namespace QCertBench.LCU2

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT

noncomputable section

/-- **CW12 Eq. (2)**: `V_κ = [[√(κ/(κ+1)), −1/√(κ+1)], [1/√(κ+1), √(κ/(κ+1))]]`. -/
def vK (κ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ), -(((Real.sqrt (κ + 1))⁻¹ : ℝ) : ℂ);
    (((Real.sqrt (κ + 1))⁻¹ : ℝ) : ℂ), ((Real.sqrt (κ / (κ + 1)) : ℝ) : ℂ)]

/-- The weights `(κ, 1)` of `κU_a + U_b`, in item LCUEXACT's form. -/
def weights (κ : ℝ) : Fin 2 → ℝ :=
  ![κ, 1]

/-- The two terms `U_0 = U_a` (zero-controlled) and `U_1 = U_b` (controlled). -/
def pair {n : ℕ} (Ua Ub : Op n) : Fin 2 → Op n :=
  ![Ua, Ub]

/-- A one-qubit operator on the ancilla (wire `0`) of a `1 + n`-qubit register. -/
def onAnc {n : ℕ} (M : Matrix (Fin 2) (Fin 2) ℂ) : Op (1 + n) :=
  embed (Fin.castAddEmb n) (op1 M)

/-- The zero-controlled `U`, `|0⟩⟨0| ⊗ U + |1⟩⟨1| ⊗ I`: CIRCUIT's `controlled U` between two `X` on
the control. -/
def zeroControlled {n : ℕ} (U : Op n) : Op (1 + n) :=
  onAnc pauliXMat * controlled U * onAnc pauliXMat

/-- **CW12 Fig. 1**, before the measurement: `V_κ` on the ancilla, zero-controlled `U_a`, controlled
`U_b`, `V_κ†`; item LCUEXACT's `(A† ⊗ I) V (A ⊗ I)` with `A = V_κ` and `V = select 1 (pair U_a U_b)`. -/
def protocol {n : ℕ} (κ : ℝ) (Ua Ub : Op n) : Op (1 + n) :=
  lcuOp (op1 (vK κ)) (select 1 (pair Ua Ub))

/-- The measurement of the ancilla in the computational basis (CIRCUIT's `measProj` on wire `0`). -/
def ancMeas (n : ℕ) : Qubits 1 → (State (1 + n) →L[ℂ] State (1 + n)) :=
  measProj (Fin.castAddEmb n)

end

end QCertBench.LCU2
