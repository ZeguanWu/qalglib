import QCertBench.LCU2.Defs
import QCertBench.BLOCKENC.Model

/-!
# LCU2: adding two unitaries with one ancilla (statement)

Item `LCU2` (`items/LCU2/ITEM.md`), library block `lcu2`. The definitions are in
`QCertBench.LCU2.Defs`, whose header records the model. Reused, all accepted: CIRCUIT's registers,
`controlled`, `op1`, `ryMat`, `pauliXMat`, `measProj`, `IsProjMeas`, `prob`, `post`; LCUEXACT's
`lcuOp`, `select`, `prepState`; BLOCKENC's `block`. This file states; it proves nothing.
`QCertBench.LCU2.Main` proves `statement : Statement`.

## Target

A. M. Childs, N. Wiebe, arXiv:1202.5822v1 (`CW12`), **Lemma 2** with its proof (Eqs. (2)–(4), p. 2)
and Fig. 1 (p. 3), and the remark after the proof (subtraction). Checked against rendered pages 2
and 3 on 2026-11-10.

* `Gates`: Eq. (2) and Fig. 1: `V_κ` is unitary, is CIRCUIT's `R_y(2 arccos √(κ/(κ+1)))`, prepares
  `(√κ|0⟩ + |1⟩)/√(κ+1)`; the protocol is the gate sequence of Fig. 1.
* `Transform`: Eq. (3), the state before the measurement.
* `Lemma2`: Lemma 2 with Eq. (4): the failure probability `(κ/(κ+1)²)‖(U_b − U_a)ψ‖² ≤
  Δ²κ/(κ+1)² ≤ 4κ/(κ+1)²`, `Δ = ‖U_a − U_b‖ ≤ 2`; on success the state is `|0⟩` and `(κU_a + U_b)ψ`
  normalised.
* `Subtract`: "By substituting `U_b → −U_b`, Lemma 2 also shows that unitary operations can be
  subtracted."
* `SubtractAlt`: "replacing `V_κ†` with `V_κ` in Figure 1 also simulates `U_a − U_b`", read with the
  weights: the success block is `(κU_a − U_b)/(κ + 1)`.

## Not stated

* "Similarly, we could make the weights of each unitary complex by multiplying `U_0` and `U_1` by
  phases" (a remark the authors do not use; it is Lemma 2 applied to `e^{iα}U_a`, `e^{iβ}U_b`).
* Appendix A's optimality of `V_κ` (a different result; LCUCW's business if anyone's).
-/

namespace QCertBench.LCU2

open Matrix QCertBench.CIRCUIT QCertBench.LCUEXACT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **CW12 Eq. (2) and Fig. 1.** For `κ ≥ 0`: `V_κ` is unitary; it is the rotation
`R_y(2 arccos √(κ/(κ+1)))` (CIRCUIT's gate); `V_κ|0⟩ = √(κ/(κ+1))|0⟩ + (1/√(κ+1))|1⟩`, item
LCUEXACT's PREPARE state for the weights `(κ, 1)`; and the protocol is `V_κ† · C(U_b) · C̄(U_a) · V_κ`
with `V_κ` and `V_κ†` on the ancilla, `C̄(U_a)` the zero-controlled `U_a`, `C(U_b)` the controlled
`U_b`. -/
def Gates : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (Ua Ub : Op n), 0 ≤ κ →
    vK κ ∈ unitaryGroup (Fin 2) ℂ ∧
    vK κ = ryMat (2 * Real.arccos (Real.sqrt (κ / (κ + 1)))) ∧
    act (op1 (vK κ)) (ket 0) = prepState 1 (weights κ) ∧
    protocol κ Ua Ub = onAnc (vK κ)ᴴ * controlled Ub * zeroControlled Ua * onAnc (vK κ)

/-- **CW12 Eq. (3).** The protocol maps `|0⟩|ψ⟩` to
`|0⟩(κ/(κ+1) U_a + 1/(κ+1) U_b)|ψ⟩ + |1⟩(√κ/(κ+1))(U_b − U_a)|ψ⟩`. -/
def Transform : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (Ua Ub : Op n) (ψ : State n), 0 ≤ κ →
    Ua ∈ unitaryGroup (Qubits n) ℂ → Ub ∈ unitaryGroup (Qubits n) ℂ →
    act (protocol κ Ua Ub) (tensor (ket 0) ψ) =
      tensor (ket 0) (act (((κ / (κ + 1) : ℝ) : ℂ) • Ua + ((1 / (κ + 1) : ℝ) : ℂ) • Ub) ψ) +
        tensor (ket 1) (act (((Real.sqrt κ / (κ + 1) : ℝ) : ℂ) • (Ub - Ua)) ψ)

/-- **CW12 Lemma 2 with Eq. (4).** For unitaries `U_a, U_b` on `n` qubits, `Δ = ‖U_a − U_b‖` (operator
norm), `κ ≥ 0` and a unit state `ψ`, let `φ` be the protocol's output on `|0⟩|ψ⟩` and measure the
ancilla. Then `φ` is a unit vector and the measurement is projective; the failure outcome `1` has
probability `P₊ = (κ/(κ+1)²)‖(U_b − U_a)ψ‖² ≤ Δ²κ/(κ+1)² ≤ 4κ/(κ+1)²`, with `Δ ≤ 2`; the success
outcome `0` has probability `‖(κU_a + U_b)ψ‖²/(κ+1)²` and leaves `|0⟩` and `(κU_a + U_b)ψ` normalised:
an operator proportional to `κU_a + U_b` has been applied. -/
def Lemma2 : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (Ua Ub : Op n) (ψ : State n), 0 ≤ κ →
    Ua ∈ unitaryGroup (Qubits n) ℂ → Ub ∈ unitaryGroup (Qubits n) ℂ → ‖ψ‖ = 1 →
    IsProjMeas (ancMeas n) ∧
    ‖act (protocol κ Ua Ub) (tensor (ket 0) ψ)‖ = 1 ∧
    prob (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 1 =
      κ / (κ + 1) ^ 2 * ‖act (Ub - Ua) ψ‖ ^ 2 ∧
    prob (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 1 ≤
      ‖Ua - Ub‖ ^ 2 * κ / (κ + 1) ^ 2 ∧
    ‖Ua - Ub‖ ≤ 2 ∧
    ‖Ua - Ub‖ ^ 2 * κ / (κ + 1) ^ 2 ≤ 4 * κ / (κ + 1) ^ 2 ∧
    prob (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 0 =
      ‖act ((κ : ℂ) • Ua + Ub) ψ‖ ^ 2 / (κ + 1) ^ 2 ∧
    (prob (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 0 ≠ 0 →
      post (ancMeas n) (act (protocol κ Ua Ub) (tensor (ket 0) ψ)) 0 =
        tensor (ket 0)
          (((‖act ((κ : ℂ) • Ua + Ub) ψ‖ : ℂ))⁻¹ • act ((κ : ℂ) • Ua + Ub) ψ))

/-- **CW12, after Lemma 2: "By substituting `U_b → −U_b`, Lemma 2 also shows that unitary operations
can be subtracted."** With `−U_b` in place of `U_b`: `−U_b` is unitary; the failure probability is
at most `‖U_a + U_b‖²κ/(κ+1)² ≤ 4κ/(κ+1)²`; success has probability `‖(κU_a − U_b)ψ‖²/(κ+1)²` and
leaves `|0⟩` and `(κU_a − U_b)ψ` normalised. -/
def Subtract : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (Ua Ub : Op n) (ψ : State n), 0 ≤ κ →
    Ua ∈ unitaryGroup (Qubits n) ℂ → Ub ∈ unitaryGroup (Qubits n) ℂ → ‖ψ‖ = 1 →
    -Ub ∈ unitaryGroup (Qubits n) ℂ ∧
    prob (ancMeas n) (act (protocol κ Ua (-Ub)) (tensor (ket 0) ψ)) 1 ≤
      ‖Ua + Ub‖ ^ 2 * κ / (κ + 1) ^ 2 ∧
    prob (ancMeas n) (act (protocol κ Ua (-Ub)) (tensor (ket 0) ψ)) 1 ≤ 4 * κ / (κ + 1) ^ 2 ∧
    prob (ancMeas n) (act (protocol κ Ua (-Ub)) (tensor (ket 0) ψ)) 0 =
      ‖act ((κ : ℂ) • Ua - Ub) ψ‖ ^ 2 / (κ + 1) ^ 2 ∧
    (prob (ancMeas n) (act (protocol κ Ua (-Ub)) (tensor (ket 0) ψ)) 0 ≠ 0 →
      post (ancMeas n) (act (protocol κ Ua (-Ub)) (tensor (ket 0) ψ)) 0 =
        tensor (ket 0)
          (((‖act ((κ : ℂ) • Ua - Ub) ψ‖ : ℂ))⁻¹ • act ((κ : ℂ) • Ua - Ub) ψ))

/-- **CW12, after Lemma 2: "replacing `V_κ†` with `V_κ` in Figure 1 also simulates `U_a − U_b`."**
With `V_κ` in place of `V_κ†`, the block on `|0⟩` of the ancilla is `(κU_a − U_b)/(κ + 1)`. -/
def SubtractAlt : Prop :=
  ∀ (n : ℕ) (κ : ℝ) (Ua Ub : Op n), 0 ≤ κ →
    BLOCKENC.block (onAnc (n := n) (vK κ) * select 1 (pair Ua Ub) * onAnc (vK κ)) =
      ((((κ + 1 : ℝ) : ℂ))⁻¹) • ((κ : ℂ) • Ua - Ub)

/-- The statement of item `LCU2`. -/
def Statement : Prop :=
  Gates ∧ Transform ∧ Lemma2 ∧ Subtract ∧ SubtractAlt

end

end QCertBench.LCU2
