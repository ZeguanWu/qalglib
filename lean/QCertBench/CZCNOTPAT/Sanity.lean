import QCertBench.CZCNOTPAT.Statement
import QCertBench.JGADGET.Identities

/-!
# CZCNOTPAT: sanity checks (not part of the proof)

* The patterns are DKP07's printed sequences (item `PATTERN`'s `ofPrinted`), and their non-input
  qubits are prepared at the start.
* The five patterns are valid (checked by `decide`; also part of the claims).
* The `P(α)` pattern at `α = 0` is the wire.
* The reading of `∧X` (DKP07 p. 23: `∧X = (I ⊗ H) ∧Z (I ⊗ H)`), entry by entry.
* `∧Z` is self-inverse, `R(α, β, γ)` is unitary and `R(0, 0, 0) = I`.
-/

namespace QCertBench.CZCNOTPAT.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM
  QCertBench.JGADGET QCertBench.CZCNOTPAT
open Cmd Signal

noncomputable section

/-- The patterns are DKP07's printed sequences. -/
theorem eq_ofPrinted (α β γ : ℝ) :
    czPattern = Pattern.ofPrinted {1, 2} {1, 2} {1, 2} [E 1 2 (by decide)] ∧
    wirePattern = Pattern.ofPrinted {1, 2, 3} {1} {3}
      [X 3 (out 2), Z 3 (out 1), M 2 .XY 0 zero zero, M 1 .XY 0 zero zero,
        E 2 3 (by decide), E 1 2 (by decide)] ∧
    phasePattern α = Pattern.ofPrinted {1, 2, 3} {1} {3}
      [X 3 (out 2), Z 3 (out 1), M 2 .XY 0 zero zero, M 1 .XY (-α) zero zero,
        E 2 3 (by decide), E 1 2 (by decide)] ∧
    rotationPattern α β γ = Pattern.ofPrinted {1, 2, 3, 4, 5} {1} {5}
      [X 5 (out 2 + out 4), Z 5 (out 1 + out 3), M 4 .XY 0 zero zero, M 3 .XY α (out 2) zero,
        M 2 .XY β (out 1) zero, M 1 .XY γ zero zero,
        E 4 5 (by decide), E 3 4 (by decide), E 2 3 (by decide), E 1 2 (by decide)] ∧
    cnotPattern = Pattern.ofPrinted {1, 2, 3, 4} {1, 2} {1, 4}
      [X 4 (out 3), Z 4 (out 2), Z 1 (out 2), M 3 .XY 0 zero zero, M 2 .XY 0 zero zero,
        E 1 3 (by decide), E 2 3 (by decide), E 3 4 (by decide)] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **The patterns are valid**, and their non-input qubits are prepared at the start. -/
theorem valid (α β γ : ℝ) :
    czPattern.Valid ∧ wirePattern.Valid ∧ (phasePattern α).Valid ∧
      (rotationPattern α β γ).Valid ∧ cnotPattern.Valid ∧
      wirePattern.implicitPrep = {2, 3} ∧ (phasePattern α).implicitPrep = {2, 3} ∧
      (rotationPattern α β γ).implicitPrep = {2, 3, 4, 5} ∧ cnotPattern.implicitPrep = {3, 4} :=
  of_decide_eq_true (by rfl)

/-- The `P(α)` pattern at `α = 0` is the wire (`P(0) = I`). -/
theorem phasePattern_zero : phasePattern 0 = wirePattern := by
  simp [neg_zero]

/-- **The reading of `∧X`** (DKP07 p. 23: "`∧X = (I ⊗ H) ∧Z (I ⊗ H)`"): `cnotMat`'s entry for
inputs `a, b` and outputs `c, d` is `δ_{c a} Σ_k H_{d k} (∧Z)_{a k} H_{k b}`. -/
theorem cnot_eq_hzh (a b c d : Fin 2) :
    (if c = a ∧ d = b + a then (1 : ℂ) else 0) =
      (if c = a then 1 else 0) *
        ∑ k : Fin 2, hadamardMat d k * (if a = 1 ∧ k = 1 then -1 else 1) * hadamardMat k b := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_two, hadamardMat] <;> ring_nf <;> simp [h2]

/-- `∧Z` is self-inverse. -/
theorem czMat_mul_self : czMat * czMat = 1 := by
  rw [czMat, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  split_ifs <;> norm_num

/-- `R(α, β, γ)` is unitary, and `R(0, 0, 0) = J(0)⁴ = H⁴ = I`. -/
theorem rotMat_facts (α β γ : ℝ) :
    rotMat α β γ ∈ unitaryGroup (Fin 2) ℂ ∧ rotMat 0 0 0 = 1 := by
  refine ⟨?_, ?_⟩
  · unfold rotMat
    exact mul_mem (mul_mem (mul_mem (jMat_mem_unitaryGroup 0) (jMat_mem_unitaryGroup _))
      (jMat_mem_unitaryGroup _)) (jMat_mem_unitaryGroup _)
  · simp only [rotMat, neg_zero, ← hadamardMat_eq_jMat_zero]
    rw [CIRCUIT.hadamardMat_mul_self, Matrix.one_mul, CIRCUIT.hadamardMat_mul_self]

end

end QCertBench.CZCNOTPAT.Sanity
