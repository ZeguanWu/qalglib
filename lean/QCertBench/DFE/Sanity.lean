import QCertBench.DFE.Statement
import QCertBench.PAULI.Strings
import QCertBench.DENSITY.Basic

/-!
# DFE: sanity checks for the statement

Everything here is proved; nothing here is part of the statement, and the proof does not use it.

1. **The Pauli measurement is the Born rule for `W_k`** (`pauliProj_*`): `(I ± W_k)/2` are orthogonal
   projections (Hermitian, idempotent), they sum to `I`, and `W_k (I ± W_k)/2 = ±(I ± W_k)/2`, so they
   are the projections onto the `±1` eigenspaces of `W_k`; the outcome `±1` has probability
   `(1 ± tr(σW_k))/2` for a state `σ` (`pauliMeas_prob`).
2. **`σ = ρ`**: `X = 1` wherever `Pr(k) > 0` (`estX_self`), `tr(ρρ) = 1` (`trace_self`), and
   `E X = 1` (`integral_estX_self`).
3. **A one-qubit stabilizer state** `|0⟩`: `tr(ρW_k) = 1` for `W_k ∈ {I, Z}` and `0` for
   `W_k ∈ {X, Y}` (`trace_ket0_pauli`), so `Pr` is uniform on `{I, Z}` (`samplingProb_ket0`) and `ρ`
   is well-conditioned with `α = 1` (`wellConditioned_ket0`).
4. **All hypotheses together** (`hypotheses_hold`), and the number of settings for
   `ε = δ = 1/10` is `1000` (`numSettings_tenth`).
-/

namespace QCertBench.DFE.Sanity

open Matrix MeasureTheory QCertBench.CIRCUIT QCertBench.PAULI QCertBench.DENSITY QCertBench.DFE

noncomputable section

variable {n : ℕ}

/-! ## 1. The Pauli measurement -/

theorem outVal_sq (b : Bool) : (outVal b : ℂ) * (outVal b : ℂ) = 1 := by
  cases b <;> simp [outVal]

theorem pauliProj_isHermitian (k : PauliIndex n) (b : Bool) : (pauliProj k b).IsHermitian := by
  rw [IsHermitian, pauliProj, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, pauliString_conjTranspose]
  cases b <;> simp [outVal]

theorem pauliProj_mul_self (k : PauliIndex n) (b : Bool) :
    pauliProj k b * pauliProj k b = pauliProj k b := by
  have hW := pauliString_mul_self k
  have hs := outVal_sq b
  have hsW : ((outVal b : ℂ) • pauliString k) * ((outVal b : ℂ) • pauliString k) = 1 := by
    rw [smul_mul_smul_comm, hW, hs, one_smul]
  set a := (outVal b : ℂ) • pauliString k
  simp only [pauliProj]
  calc ((1 / 2 : ℂ) • ((1 : Op n) + a)) * ((1 / 2 : ℂ) • (1 + a))
      = (1 / 4 : ℂ) • ((1 + a) * (1 + a)) := by rw [smul_mul_smul_comm]; norm_num
    _ = (1 / 4 : ℂ) • ((1 + a) + (1 + a)) := by
        rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hsW]; abel_nf
    _ = (1 / 2 : ℂ) • (1 + a) := by rw [← two_smul ℂ, smul_smul]; norm_num

theorem pauliProj_add (k : PauliIndex n) : pauliProj k true + pauliProj k false = 1 := by
  simp only [pauliProj, outVal]
  rw [← smul_add]
  simp only [if_true, if_false, Bool.false_eq_true]
  push_cast
  rw [show (1 : Op n) + (1 : ℂ) • pauliString k + (1 + (-1 : ℂ) • pauliString k) = (2 : ℂ) • 1 by
    rw [one_smul, neg_smul, one_smul, two_smul]; abel]
  rw [smul_smul]; norm_num

theorem pauliString_mul_pauliProj (k : PauliIndex n) (b : Bool) :
    pauliString k * pauliProj k b = (outVal b : ℂ) • pauliProj k b := by
  have hW := pauliString_mul_self k
  have hs := outVal_sq b
  simp only [pauliProj, mul_smul_comm, mul_add, mul_one, smul_smul, hW]
  rw [smul_add, smul_add, smul_smul, smul_smul,
    show (outVal b : ℂ) * (1 / 2) * (outVal b : ℂ) = 1 / 2 by linear_combination (1 / 2 : ℂ) * hs,
    mul_comm (1 / 2 : ℂ), add_comm]

theorem pauliMeas_prob {σ : Op n} (hσ : IsDensity σ) (k : PauliIndex n) (b : Bool) :
    (σ * pauliProj k b).trace.re = (1 + outVal b * (σ * pauliString k).trace.re) / 2 := by
  simp only [pauliProj, mul_smul_comm, mul_add, mul_one, trace_smul, trace_add, hσ.2,
    smul_eq_mul]
  cases b <;> simp [outVal] <;> ring

/-! ## 2. `σ = ρ` -/

theorem estX_self (ρ : Op n) (k : PauliIndex n) (h : chiR ρ k ≠ 0) : estX ρ ρ k = 1 :=
  div_self h

theorem trace_self {ψ : State n} (hψ : ‖ψ‖ = 1) : (ketbra ψ * ketbra ψ).trace.re = 1 := by
  rw [ketbra_mul_self hψ, ketbra_trace hψ, Complex.one_re]

theorem integral_kLaw (ρ : Op n) (f : PauliIndex n → ℝ) :
    ∫ k, f k ∂(kLaw ρ) = ∑ k, samplingProb ρ k * f k := by
  rw [kLaw, integral_finset_sum_measure]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (by unfold samplingProb; positivity), smul_eq_mul]
  · intro k _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem integral_estX_self {ψ : State n} (hψ : ‖ψ‖ = 1) :
    ∫ k, estX (ketbra ψ) (ketbra ψ) k ∂(kLaw (ketbra ψ)) = 1 := by
  rw [integral_kLaw, ← sum_chi_sq hψ]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : chiR (ketbra ψ) k = 0
  · simp [samplingProb, h, chiR] at *
    simp [h]
  · rw [estX_self _ _ h, mul_one]; rfl

/-! ## 3. The one-qubit stabilizer state `|0⟩` -/

/-- `|0⟩` on one qubit. -/
def ket0 : State 1 := ket ![0]

theorem norm_ket0 : ‖ket0‖ = 1 := by
  exact norm_ket _

theorem trace_ketbra_mul {m : ℕ} (x : Qubits m) (A : Op m) :
    (ketbra (ket x) * A).trace = A x x := by
  simp [ketbra, ket_apply, Matrix.trace, mul_apply, Finset.sum_ite_eq']

theorem trace_ket0_pauli (k : PauliIndex 1) :
    (ketbra ket0 * pauliString k).trace = if k 0 = 0 ∨ k 0 = 3 then 1 else 0 := by
  rw [ket0, trace_ketbra_mul]
  simp only [pauliString, of_apply, Fin.prod_univ_one]
  have : ∀ p : Fin 4, pauliMat p 0 0 = if p = 0 ∨ p = 3 then 1 else 0 := by
    intro p; fin_cases p <;> simp [pauliMat, pauliXMat, pauliYMat, pauliZMat]
  simpa using this (k 0)

theorem samplingProb_ket0 (k : PauliIndex 1) :
    samplingProb (ketbra ket0) k = if k 0 = 0 ∨ k 0 = 3 then 1 / 2 else 0 := by
  simp only [samplingProb, chiR, chi, trace_ket0_pauli]
  split_ifs
  · simp only [pow_one]
    rw [Complex.div_re]; simp
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · simp

theorem wellConditioned_ket0 : IsWellConditioned (ketbra ket0) 1 := by
  intro k
  rw [trace_ket0_pauli]
  split_ifs
  · right; simp
  · left; rfl

/-! ## 4. All hypotheses together, and a size -/

theorem hypotheses_hold :
    ‖ket0‖ = 1 ∧ IsDensity (ketbra ket0) ∧ (0 : ℝ) < 1 / 10 ∧ (0 : ℝ) < 1 / 10 ∧
      (1 / 10 : ℝ) < 1 ∧ 0 < numSettings (1 / 10) (1 / 10) ∧ (0 : ℝ) < 1 ∧
      IsWellConditioned (ketbra ket0) 1 :=
  ⟨norm_ket0, isDensity_ketbra norm_ket0, by norm_num, by norm_num, by norm_num,
    by unfold numSettings; norm_num, by norm_num, wellConditioned_ket0⟩

theorem numSettings_tenth : numSettings (1 / 10) (1 / 10) = 1000 := by
  unfold numSettings; norm_num

end

end QCertBench.DFE.Sanity
