import QCertBench.LCUCW.Defs

/-!
# LCUCW: linear combination of unitaries (statement)

Item `LCUCW` (`items/LCUCW/ITEM.md`), library block `lcucw`, the target of family `LCU`. The
definitions are in `QCertBench.LCUCW.Defs`, whose header records the model. Reused, all accepted:
item LCU2's `protocol` (CW12 Lemma 2's circuit), CIRCUIT's registers, `embed`, `proj`, `act`,
`IsProjMeas`, `prob`, `post`, BLOCKENC's `block`. This file states; it proves nothing.
`QCertBench.LCUCW.Main` proves `statement : Statement`.

## Target

A. M. Childs, N. Wiebe, arXiv:1202.5822v1 (`CW12`), **Theorem 3** with its proof (p. 3). Checked
against the rendered page 3 on 2026-11-10.

* `Sums`: (7)–(8) and "The operators `A` and `B` are implemented by recursively adding terms": the
  chain of additions is unitary, has one ancilla per addition, and its block is the normalized sum.
* `Theorem3`: Theorem 3 when both signs occur: an operator proportional to `V` (block `V/‖C‖₁`),
  `k − 1` additions and one subtraction, failure probability `P₊ + P₋` with `P₊ ≤ kΔ²/4` (5) and
  `P₋ ≤ 4κ/(κ+1)²` (6). `P₊` is the probability that some addition ancilla is nonzero, `P₋` that all
  are zero and the subtraction ancilla is `1`.
* `AllPositive`, `AllNegative`: all `C_q` of one sign, no subtraction (library issue LCU-2): `P₊ ≤
  kΔ²/4` is the whole failure probability.
* `ProofSteps`: two steps of the printed proof are false as printed and are not claimed: (9) read as
  a conditional probability ("given that we successfully implement `A` and `B`"), and the middle of
  (10), `P₊ ≤ (k − 1)Δ²κ/(κ+1)²` with Theorem 3's `κ`. One instance refutes both.

## Not stated

* The proof's remark that "we can take `κ ≥ 1` without loss of generality" (not needed:
  `κ/(κ+1)² ≤ 1/4` for every `κ ≥ 0`).
-/

namespace QCertBench.LCUCW

open Matrix QCertBench.CIRCUIT QCertBench.LCU2
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **(7)–(8): sums by repeated addition.** For a nonempty list of terms `(c_i, U_i)` with `c_i > 0`
and unitary `U_i` on `m` qubits, the chain of additions (`((U₁ + U₂) + U₃) + ⋯`, measurements
deferred) is a unitary on `nAdd L = |L| − 1` ancillas and the system, and its block with every
ancilla in `|0⟩` is `∑_i c_i U_i / ∑_i c_i`. -/
def Sums : Prop :=
  ∀ (m : ℕ) (L : List (ℝ × Op m)), L ≠ [] → (∀ t ∈ L, 0 < t.1) →
    (∀ t ∈ L, t.2 ∈ unitaryGroup (Qubits m) ℂ) →
    chain m L ∈ unitaryGroup (Qubits (layers m (nAdd L))) ℂ ∧
    nAdd L + 1 = L.length ∧
    blockAll m (nAdd L) (chain m L) = ((wsum L : ℝ) : ℂ)⁻¹ • lcomb L

/-- **CW12 Theorem 3**, when both signs occur. Let `V = ∑_{q=1}^{k+1} C_q U_q`, `k ≥ 1`, `C_q ≠ 0`,
`U_q` unitary on `n` qubits, `‖U_q − U_{q'}‖ ≤ Δ` for `q ≠ q'`, and `κ = ∑_{C_q>0} C_q /
∑_{C_q<0} |C_q|`. The algorithm (`k − 1` additions and one subtraction, `k` ancillas) is unitary, the
measurement is projective, the success block is `V/‖C‖₁`; for a unit `ψ`, the failure probability
is `P₊ + P₋ = 1 − ‖Vψ‖²/‖C‖₁²` with `P₊ ≤ kΔ²/4` and `P₋ ≤ 4κ/(κ+1)²`, and success (probability
`‖Vψ‖²/‖C‖₁²`) leaves every ancilla in `|0⟩` and the system in `Vψ` normalised. -/
def Theorem3 : Prop :=
  ∀ (n k : ℕ) (C : Fin (k + 1) → ℝ) (U : Fin (k + 1) → Op n) (Δ : ℝ),
    1 ≤ k → (∀ q, C q ≠ 0) → (∀ q, U q ∈ unitaryGroup (Qubits n) ℂ) →
    (∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ Δ) → (∃ q, 0 < C q) → (∃ q, C q < 0) →
    algo C U ∈ unitaryGroup (Qubits (1 + layers (baseB C U) (bLen C U))) ℂ ∧
    aLen C U + bLen C U + 1 = k ∧
    IsProjMeas (meas3 C U) ∧
    blockFull C U = ((cNorm C : ℝ) : ℂ)⁻¹ • vOp C U ∧
    ∀ ψ : State n, ‖ψ‖ = 1 →
      prob (meas3 C U) (act (algo C U) (input C U ψ)) 2 +
          prob (meas3 C U) (act (algo C U) (input C U ψ)) 1 =
        1 - ‖act (vOp C U) ψ‖ ^ 2 / cNorm C ^ 2 ∧
      prob (meas3 C U) (act (algo C U) (input C U ψ)) 2 ≤ k * Δ ^ 2 / 4 ∧
      prob (meas3 C U) (act (algo C U) (input C U ψ)) 1 ≤ 4 * kappa C / (kappa C + 1) ^ 2 ∧
      prob (meas3 C U) (act (algo C U) (input C U ψ)) 0 = ‖act (vOp C U) ψ‖ ^ 2 / cNorm C ^ 2 ∧
      (prob (meas3 C U) (act (algo C U) (input C U ψ)) 0 ≠ 0 →
        post (meas3 C U) (act (algo C U) (input C U ψ)) 0 =
          input C U ((((‖act (vOp C U) ψ‖ : ℝ) : ℂ))⁻¹ • act (vOp C U) ψ))

/-- **Theorem 3 with all `C_q > 0`** (no subtraction; LCU-2): the chain of the `k + 1` terms has `k`
additions; its block is `V/‖C‖₁`; failing an addition has probability `1 − ‖Vψ‖²/‖C‖₁² ≤ kΔ²/4`;
success leaves the ancillas in `|0⟩` and `Vψ` normalised. -/
def AllPositive : Prop :=
  ∀ (n k : ℕ) (C : Fin (k + 1) → ℝ) (U : Fin (k + 1) → Op n) (Δ : ℝ),
    1 ≤ k → (∀ q, 0 < C q) → (∀ q, U q ∈ unitaryGroup (Qubits n) ℂ) →
    (∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ Δ) →
    chainAbs C U ∈ unitaryGroup (Qubits (layers n (nAdd (absTerms C U).reverse))) ℂ ∧
    nAdd (absTerms C U).reverse = k ∧
    IsProjMeas (meas2 C U) ∧
    blockAll n _ (chainAbs C U) = ((cNorm C : ℝ) : ℂ)⁻¹ • vOp C U ∧
    ∀ ψ : State n, ‖ψ‖ = 1 →
      prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 1 =
        1 - ‖act (vOp C U) ψ‖ ^ 2 / cNorm C ^ 2 ∧
      prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 1 ≤ k * Δ ^ 2 / 4 ∧
      (prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 0 ≠ 0 →
        post (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 0 =
          zeros n _ ((((‖act (vOp C U) ψ‖ : ℝ) : ℂ))⁻¹ • act (vOp C U) ψ))

/-- **Theorem 3 with all `C_q < 0`** (no subtraction): the chain of the terms `(|C_q|, U_q)` has
block `−V/‖C‖₁`, proportional to `V`; failing an addition has probability `≤ kΔ²/4`. -/
def AllNegative : Prop :=
  ∀ (n k : ℕ) (C : Fin (k + 1) → ℝ) (U : Fin (k + 1) → Op n) (Δ : ℝ),
    1 ≤ k → (∀ q, C q < 0) → (∀ q, U q ∈ unitaryGroup (Qubits n) ℂ) →
    (∀ q q', q ≠ q' → ‖U q - U q'‖ ≤ Δ) →
    blockAll n _ (chainAbs C U) = -(((cNorm C : ℝ) : ℂ)⁻¹ • vOp C U) ∧
    ∀ ψ : State n, ‖ψ‖ = 1 →
      prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 1 =
        1 - ‖act (vOp C U) ψ‖ ^ 2 / cNorm C ^ 2 ∧
      prob (meas2 C U) (act (chainAbs C U) (zeros n _ ψ)) 1 ≤ k * Δ ^ 2 / 4

/-! ## The printed proof steps (9) and (10) -/

/-- The instance: `n = 0`, `k = 2`, `C = (50, 50, −1)`, `U = (1, i, 1)`. -/
def cEx : Fin 3 → ℝ :=
  ![50, 50, -1]

/-- `U = (1, i, 1)` on no qubits. -/
def uEx : Fin 3 → Op 0 :=
  ![1, Complex.I • 1, 1]

/-- **(9) and (10) are false as printed.** On the instance above (which meets Theorem 3's hypotheses
with `Δ = √2`, `κ = 100`): the probability of failing the subtraction *given* that the additions
succeeded exceeds `4κ/(κ+1)²`, so (9) read conditionally fails; and `P₊` exceeds the middle of (10),
`(k − 1)Δ²κ/(κ+1)²`. Theorem 3's (5)–(6), with `P₋` the joint probability, hold (`Theorem3`). -/
def ProofSteps : Prop :=
  (∀ q, cEx q ≠ 0) ∧ (∀ q, uEx q ∈ unitaryGroup (Qubits 0) ℂ) ∧
  (∀ q q', q ≠ q' → ‖uEx q - uEx q'‖ ≤ Real.sqrt 2) ∧ kappa cEx = 100 ∧
  prob (meas3 cEx uEx) (act (algo cEx uEx) (input cEx uEx (ket 0))) 1 /
      (prob (meas3 cEx uEx) (act (algo cEx uEx) (input cEx uEx (ket 0))) 0 +
        prob (meas3 cEx uEx) (act (algo cEx uEx) (input cEx uEx (ket 0))) 1) >
    4 * kappa cEx / (kappa cEx + 1) ^ 2 ∧
  prob (meas3 cEx uEx) (act (algo cEx uEx) (input cEx uEx (ket 0))) 2 >
    (2 - 1) * Real.sqrt 2 ^ 2 * kappa cEx / (kappa cEx + 1) ^ 2

/-- The statement of item `LCUCW`. -/
def Statement : Prop :=
  Sums ∧ Theorem3 ∧ AllPositive ∧ AllNegative ∧ ProofSteps

end

end QCertBench.LCUCW
