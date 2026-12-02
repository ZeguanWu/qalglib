import QCertBench.EXACTUNIV.Model

/-!
# EXACTUNIV: the Z–Y decomposition and exact universality (statement)

Item `EXACTUNIV` (`items/EXACTUNIV/ITEM.md`), library block `exactuniv`. The definitions are in
`QCertBench.EXACTUNIV.Model` and CIRCUIT's `Model.lean`, whose headers record the model. This file
states; it proves nothing. `QCertBench.EXACTUNIV.Main` proves `statement : Statement`.

## What is stated

The block: "(T) Z–Y decomposition (NC Theorem 4.1) … the Z–X–Z and X–Z–X forms … follow by
conjugating with Clifford gates. Exact universality (NC §4.5.1–4.5.2): for `d ≥ 2`, every unitary on
a `d`-dimensional space is a product of `k ≤ d(d−1)/2` two-level unitaries (the scalar case `d = 1`
is excluded, issue MBU-6), and every `n`-qubit unitary is a finite product of one-qubit gates and
CNOT gates, the two-level unitaries being implemented with Gray codes and controlled one-qubit
gates."

* `ZYDecomposition`: NC Theorem 4.1.
* `OtherAxes`: the Z–X–Z and X–Z–X forms (local derivations from Theorem 4.1 by `R_z(±π/2)` and
  Hadamard conjugation; later MCALC items use them).
* `ABCDecomposition`: NC Corollary 4.2.
* `ControlledGate`: NC §4.3, Figs. 4.5–4.6: every controlled one-qubit unitary is a circuit of
  single qubit and CNOT gates on its two wires.
* `TwoLevelDecomposition`: NC §4.5.1, Eq. (4.51) with `k ≤ d(d−1)/2` for `d ≥ 2`, and its
  corollary for `n` qubits, at most `2^{n−1}(2ⁿ − 1)` two-level unitaries.
* `Universality`: NC §4.5.2, "single qubit and CNOT gates can be used to implement an arbitrary
  unitary operation on `n` qubits", with NC's controlled operations of §4.3 (Fig. 4.10), which use
  work qubits: for `n ≥ 1`, a circuit of single qubit and CNOT gates on `n + (n − 2)` wires (the
  `n` data wires first, then `n − 2` work wires) such that for every data state `ψ`,
  `C(|ψ⟩ ⊗ |0…0⟩) = (U|ψ⟩) ⊗ |0…0⟩`: exactly, with no global phase, and with the work qubits
  returned to `|0…0⟩` jointly with the data.

Not claimed: NC's gate count `O(n² 4ⁿ)` (p. 193; not in the block); universality without work
qubits (only NC Exercises 4.28–4.30); the approximation results of §4.5.3–4.5.5; the exercises on
other rotation axes (4.10–4.11) beyond the two forms above.
-/

namespace QCertBench.EXACTUNIV

open Matrix QCertBench.CIRCUIT

noncomputable section

universe u

/-- **NC Theorem 4.1 (Z–Y decomposition for a single qubit)**, book p. 175: "Suppose `U` is a
unitary operation on a single qubit. Then there exist real numbers `α, β, γ` and `δ` such that
`U = e^{iα} R_z(β) R_y(γ) R_z(δ)`" (Eq. (4.11)). -/
def ZYDecomposition : Prop :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ →
    ∃ α β γ δ : ℝ, U = Complex.exp ((α : ℂ) * Complex.I) • (rzMat β * ryMat γ * rzMat δ)

/-- **The Z–X–Z and X–Z–X forms** (the block: "the Z–X–Z and X–Z–X forms used by DKP05 and RBB03
follow by conjugating with Clifford gates"): every one-qubit unitary is
`e^{iα} R_z(β) R_x(γ) R_z(δ)` and also `e^{iα} R_x(β) R_z(γ) R_x(δ)` for real angles. -/
def OtherAxes : Prop :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ →
    (∃ α β γ δ : ℝ, U = Complex.exp ((α : ℂ) * Complex.I) • (rzMat β * rxMat γ * rzMat δ)) ∧
    ∃ α β γ δ : ℝ, U = Complex.exp ((α : ℂ) * Complex.I) • (rxMat β * rzMat γ * rxMat δ)

/-- **NC Corollary 4.2**, book p. 176: "Suppose `U` is a unitary gate on a single qubit. Then there
exist unitary operators `A, B, C` on a single qubit such that `ABC = I` and `U = e^{iα} AXBXC`,
where `α` is some overall phase factor." -/
def ABCDecomposition : Prop :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ →
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ),
      A ∈ unitaryGroup (Fin 2) ℂ ∧ B ∈ unitaryGroup (Fin 2) ℂ ∧ C ∈ unitaryGroup (Fin 2) ℂ ∧
      A * B * C = 1 ∧
      U = Complex.exp ((α : ℂ) * Complex.I) • (A * pauliXMat * B * pauliXMat * C)

/-- **The controlled-`U` construction** (NC §4.3, Figs. 4.5–4.6, book pp. 180–181: "how to
implement the controlled-`U` operation for arbitrary single qubit `U`, using only single qubit
operations and the CNOT gate"): for every one-qubit unitary `U` there is a circuit of single qubit
and CNOT gates on two wires whose operator is CIRCUIT's `controlled (op1 U)` (control on wire `0`,
target on wire `1`). -/
def ControlledGate : Prop :=
  ∀ U : Matrix (Fin 2) (Fin 2) ℂ, U ∈ unitaryGroup (Fin 2) ℂ →
    ∃ C : Circuit UnivGate 2, Circuit.eval univMat C = controlled (op1 U)

/-- **Two-level unitaries are universal** (NC §4.5.1, book pp. 189–191): "an arbitrary `d × d`
unitary matrix may be written `U = V_1 ⋯ V_k` (4.51), where the matrices `V_i` are two-level
unitary matrices, and `k ≤ (d − 1) + (d − 2) + ⋯ + 1 = d(d − 1)/2`", for `d ≥ 2` on any finite
index set (issue MBU-6 for `d = 1`); and "an arbitrary unitary matrix on an `n` qubit system may be
written as a product of at most `2^{n−1}(2ⁿ − 1)` two-level unitary matrices", for `n ≥ 1`. -/
def TwoLevelDecomposition : Prop :=
  (∀ (ι : Type u) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    ∀ U : Matrix ι ι ℂ, U ∈ unitaryGroup ι ℂ →
      ∃ (k : ℕ) (V : Fin k → Matrix ι ι ℂ),
        k ≤ Fintype.card ι * (Fintype.card ι - 1) / 2 ∧
        (∀ i, V i ∈ unitaryGroup ι ℂ ∧ IsTwoLevel (V i)) ∧ U = (List.ofFn V).prod) ∧
  ∀ n : ℕ, 1 ≤ n → ∀ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ →
    ∃ (k : ℕ) (V : Fin k → Op n), k ≤ 2 ^ (n - 1) * (2 ^ n - 1) ∧
      (∀ i, V i ∈ unitaryGroup (Qubits n) ℂ ∧ IsTwoLevel (V i)) ∧ U = (List.ofFn V).prod

/-- **Single qubit and CNOT gates are universal** (NC §4.5.2, book pp. 191–193): for `n ≥ 1` and
every unitary `U` on `n` qubits there is a circuit `C` of single qubit and CNOT gates (CIRCUIT's
model over `UnivGate`) on `n + (n − 2)` wires, the `n` data wires first and `n − 2` work wires
after them (NC Fig. 4.10's work qubits, which "all start and end in the state `|0⟩`"), such that
for every data state `ψ`, `C (|ψ⟩ ⊗ |0…0⟩) = (U|ψ⟩) ⊗ |0…0⟩`, with CIRCUIT's `tensor`. For
`n ≤ 2` there are no work wires. -/
def Universality : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ U : Op n, U ∈ unitaryGroup (Qubits n) ℂ →
    ∃ C : Circuit UnivGate (n + (n - 2)), ∀ ψ : State n,
      act (Circuit.eval univMat C) (tensor ψ (ket fun _ => 0)) = tensor (act U ψ) (ket fun _ => 0)

/-- The statement of item `EXACTUNIV`. -/
def Statement : Prop :=
  ZYDecomposition ∧ OtherAxes ∧ ABCDecomposition ∧ ControlledGate ∧
    TwoLevelDecomposition.{u} ∧ Universality

end

end QCertBench.EXACTUNIV
