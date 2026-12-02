import QCertBench.CASQLSP.Model

/-!
# CASQLSP: the QLSP with `O(κ log(1/ε))` queries (Costa et al. Theorem 19) (statement)

Item `CASQLSP` (`items/CASQLSP/ITEM.md`), library block `casqlsp`, the target of the AQLSA family, which
uses `discadiab`, `eigfilter`, `qubitization` and `qlsp`. This file states; it proves nothing.
`QCertBench.CASQLSP.Main` proves `statement : Statement`.

## Source

**CAS22**, arXiv:2111.08152v1, p. 27 (rendered page checked), with the definitions of
`QCertBench.CASQLSP.Model`:
* **Theorem 19** (QLSP with linear dependence on `κ`): "Let `Ax = b` be a system of linear
  equations, where `A` is an `N`-by-`N` matrix with `‖A‖ = 1` and `‖A⁻¹‖ = κ`. Given an oracle block
  encoding the operator `A` and an oracle preparing `|b⟩`, there exists a quantum algorithm which
  produces the normalized state `|A⁻¹b⟩` to within error `ε` using a number `𝒪(κ log(1/ε))` (162)
  of oracle calls."
* The proof: "access to the oracles includes forward, reverse, and controlled uses"; one round is
  the adiabatic step and the filtering; "In the case of success, one has produced the state
  `|A⁻¹b⟩` to within norm-distance `ε`. In the case of failure of the filtering, repeat the
  procedure. Since the probability of success may be made at least `1/2` by suitably choosing the
  fixed precision for the adiabatic procedure, the adiabatic and filtering steps need only be
  applied 2 times on average before success. This gives a factor of 2 to the total complexity".

## What is stated (each point is a reading choice in `ITEM.md`)

* **Big-O** is a constant `C`, chosen before everything else; then the public data: the number `n`
  of system qubits (`N = 2ⁿ`), the number `s` of ancillas of `U_A`, `κ ≥ 1` and `ε ∈ (0, 1/2]`
  (the regime of `log(1/ε)`); then one round of the algorithm, a program `P` on `n + m` qubits
  with flag wires `w` and success outcome `a`; then the matrix, the vector and the oracles.
* **One round** (`SolvesGen`): for every invertible `A` with `‖A‖ ≤ 1`, `‖A⁻¹‖ ≤ κ`, every unit `b`,
  every `U_b` preparing `|b⟩` and every exact `(1, s, 0)`-block-encoding `U_A` of `A`, the flag
  reads `a` with probability at least `1/2`, and then the register holds `|A⁻¹b⟩/‖A⁻¹b‖` on its
  first `n` wires within norm-distance `ε`, jointly with some unit state of the other wires.
* **Its cost**: `P` makes at most `C κ log(1/ε)` oracle calls (all calls of `U_b`, `U_A` and their
  inverses and controlled versions, counted by item `AA`'s `Program.queries`).
* **Repeating until success** (`RepeatCost`): for independent rounds whose success events have the
  round's success probability, the expected number of rounds (item `CIRCUIT`'s `runsUntil`) is at
  most `2`, and the expected number of oracle calls, counting every round run, is at most
  `2 C κ log(1/ε)`.
* **The Hermitian case in item `QLSP`'s form**: the same program satisfies `QLSP.Solves` with
  success probability `1/2` (the constant CAS22 prove, not `QLSP.constSuccess`).
-/

namespace QCertBench.CASQLSP

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.Query
  QCertBench.StatePrep QCertBench.QLSP QCertBench.BLOCKENC
open scoped Matrix.Norms.L2Operator ENNReal

noncomputable section

/-- **Repeating one round until success** (CAS22 p. 27: "In the case of failure of the filtering,
repeat the procedure … need only be applied 2 times on average before success. This gives a factor
of 2 to the total complexity"). For every instance of `SolvesGen` with the block-encoding access, and
every probability space carrying independent events `S i` ("round `i` succeeds"), each with the
round's success probability, the expected number of rounds up to and including the first success is
at most `2`, and the expected number of oracle calls of all rounds run is at most `budget`. -/
def RepeatCost {n s m k : ℕ} (κ : ℝ) (P : Program ABox (boxSizes n s) boxAccess (n + m))
    (w : Fin k ↪ Fin (n + m)) (a : Qubits k) (budget : ℝ) : Prop :=
  ∀ (A : Op n) (b : State n) (B : Op (n + 0)) (UA : ∀ _ : Unit, Op (s + n)),
    IsCondMatrix κ A → ‖b‖ = 1 → IsStatePrep b B → HasBlockEnc s A UA →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℕ → Set Ω),
      (∀ i, MeasurableSet (S i)) → iIndepSet S μ →
      (∀ i, μ (S i) =
        ENNReal.ofReal (prob (measProj w) (P.run (QLSP.boxes B UA) (ket 0)) a)) →
      ∫⁻ ω, (runsUntil S ω : ℝ≥0∞) ∂μ ≤ 2 ∧
        ∫⁻ ω, (P.queries : ℝ≥0∞) * (runsUntil S ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal budget

/-- **CAS22 Theorem 19** (QLSP with linear dependence on `κ`), for `ε ∈ (0, 1/2]`. There is a
constant `C` such that for all `n`, `s`, `κ ≥ 1` and `ε ∈ (0, 1/2]` there is a round `P` with flag
wires `w` and success outcome `a` making at most `C κ log(1/ε)` oracle calls, which solves the QLSP
for every invertible `A` with `‖A‖ ≤ 1` and `‖A⁻¹‖ ≤ κ`, given an exact `(1, s, 0)`-block-encoding of
`A` and a preparation of `|b⟩`, with success probability at least `1/2` and error `ε`; repeated until
success, it takes at most `2` rounds and `2 C κ log(1/ε)` oracle calls in expectation; and it solves
item `QLSP`'s Hermitian problem with success probability at least `1/2`. -/
def Theorem19 : Prop :=
  ∃ C : ℝ, ∀ (n s : ℕ) (κ ε : ℝ), 1 ≤ κ → 0 < ε → ε ≤ 1 / 2 →
    ∃ (m k : ℕ) (P : Program ABox (boxSizes n s) boxAccess (n + m)) (w : Fin k ↪ Fin (n + m))
      (a : Qubits k),
      (P.queries : ℝ) ≤ C * κ * Real.log (1 / ε) ∧
      SolvesGen (sizeA := fun _ : Unit => s + n) (HasBlockEnc s) κ ε (1 / 2) P w a ∧
      RepeatCost κ P w a (2 * C * κ * Real.log (1 / ε)) ∧
      QLSP.Solves (sizeA := fun _ : Unit => s + n) (HasBlockEnc s) κ ε (1 / 2) P w a

/-- The statement of item `CASQLSP`. -/
def Statement : Prop :=
  Theorem19

end

end QCertBench.CASQLSP
