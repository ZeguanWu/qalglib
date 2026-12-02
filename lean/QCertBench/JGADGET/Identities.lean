import QCertBench.JGADGET.Statement
import QCertBench.PATTERNSEM.Steps

/-!
# JGADGET: `J(α)`, `H` and `P(α)` as matrices

Proof module.

* `jMat_eq_hadamard_mul_phase`: `J(α) = H P(α)` (DKP07 footnote 4), and `jMat_mem_unitaryGroup`:
  `J(α)` is unitary (`H` and `P(α)` are).
* `star_ketPM_neg`: `⟨b_{-α}|c⟩ = ⟨b_0|c⟩ P(α)_{cc}`, the measurement `M^{-α} = M^0 P(α)` of
  footnote 4.
* **Helper lemmas for item JUNIV** (issue JGADGET-1; *not* part of item JGADGET's target, rule 5):
  DKP05 §2.1's identities, which DKP05 asserts without proof and its Lemma 1's proof uses:
  `hadamardMat_eq_jMat_zero` (`H = J(0)`), `phaseMat_eq_jMat_zero_mul` (`P(α) = J(0)J(α)`),
  `pauliXMat_eq_jMat_pi_mul` (`X = J(π)J(0)`), `pauliZMat_eq_jMat_zero_mul` (`Z = J(0)J(π)`),
  `jMat_mul_jMat_zero_mul` (`J(α)J(0)J(β) = J(α + β)`). Each is a product of `2 × 2` matrices
  through `J(α) = HP(α)`, `H² = I`, `HZH = X`, `P(α)P(β) = P(α + β)`, `P(0) = I`, `P(π) = Z`.
-/

namespace QCertBench.JGADGET

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.PATTERN QCertBench.OPENGRAPH
  QCertBench.PATTERNSEM

noncomputable section

/-! ## `H`, `P(α)`, `X`, `Z` -/

lemma star_sqrt_two_inv : starRingEnd ℂ (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [map_inv₀, Complex.conj_ofReal]

lemma exp_mul_conj (α : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((α : ℂ) * Complex.I)) = 1 := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- `H² = I`. -/
lemma hadamardMat_mul_self : hadamardMat * hadamardMat = 1 := by
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := sqrt_two_inv_mul_self
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hadamardMat, Matrix.mul_apply, Fin.sum_univ_two, hr2] <;> norm_num

/-- `P(α) P(β) = P(α + β)`. -/
lemma phaseMat_mul (α β : ℝ) : phaseMat α * phaseMat β = phaseMat (α + β) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [phaseMat, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add, add_mul]

/-- `P(0) = I`. -/
lemma phaseMat_zero : phaseMat 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [phaseMat]

/-- `P(π) = Z`. -/
lemma phaseMat_pi : phaseMat Real.pi = pauliZMat := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [phaseMat, pauliZMat, Complex.exp_pi_mul_I]

/-- `H Z H = X`. -/
lemma hadamard_pauliZ_hadamard : hadamardMat * pauliZMat * hadamardMat = pauliXMat := by
  have hr2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := sqrt_two_inv_mul_self
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hadamardMat, pauliZMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two, hr2] <;> norm_num

/-! ## `J(α)` -/

/-- **`J(α) = H P(α)`** (DKP07 footnote 4, p. 13). -/
theorem jMat_eq_hadamard_mul_phase (α : ℝ) : jMat α = hadamardMat * phaseMat α := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [jMat, hadamardMat, phaseMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma hadamardMat_mem_unitaryGroup : hadamardMat ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs : star hadamardMat = hadamardMat := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [hadamardMat, Matrix.star_apply]
  rw [hs, hadamardMat_mul_self]

lemma phaseMat_mem_unitaryGroup (α : ℝ) : phaseMat α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [phaseMat, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, exp_mul_conj]

/-- **`J(α)` is unitary.** -/
theorem jMat_mem_unitaryGroup (α : ℝ) : jMat α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [jMat_eq_hadamard_mul_phase]
  exact Submonoid.mul_mem _ hadamardMat_mem_unitaryGroup (phaseMat_mem_unitaryGroup α)

/-- **`M^{-α} = M^0 P(α)`** (DKP07 footnote 4): `⟨b_{-α}|c⟩ = ⟨b_0|c⟩ P(α)_{cc}`. -/
theorem star_ketPM_neg (α : ℝ) (b c : Fin 2) :
    starRingEnd ℂ (ketPM (-α) b ![c]) = starRingEnd ℂ (ketPM 0 b ![c]) * phaseMat α c c := by
  rw [← ketPlane_XY, ← ketPlane_XY, star_ketPlane_XY, star_ketPlane_XY]
  fin_cases b <;> fin_cases c <;> simp [phaseMat]

/-! ## DKP05 §2.1's identities (helper lemmas for item JUNIV; issue JGADGET-1, not claimed here) -/

/-- DKP05 §2.1: `H = J(0)` (asserted without proof there; JGADGET-1). -/
theorem hadamardMat_eq_jMat_zero : hadamardMat = jMat 0 := by
  rw [jMat_eq_hadamard_mul_phase, phaseMat_zero, Matrix.mul_one]

/-- DKP05 §2.1: `P(α) = J(0) J(α)` (asserted without proof there; JGADGET-1). -/
theorem phaseMat_eq_jMat_zero_mul (α : ℝ) : phaseMat α = jMat 0 * jMat α := by
  rw [← hadamardMat_eq_jMat_zero, jMat_eq_hadamard_mul_phase, ← Matrix.mul_assoc,
    hadamardMat_mul_self, Matrix.one_mul]

/-- DKP05 §2.1: `X = J(π) J(0)` (asserted without proof there; JGADGET-1). -/
theorem pauliXMat_eq_jMat_pi_mul : pauliXMat = jMat Real.pi * jMat 0 := by
  rw [← hadamardMat_eq_jMat_zero, jMat_eq_hadamard_mul_phase, phaseMat_pi,
    hadamard_pauliZ_hadamard]

/-- DKP05 §2.1: `Z = J(0) J(π)` (asserted without proof there; JGADGET-1). -/
theorem pauliZMat_eq_jMat_zero_mul : pauliZMat = jMat 0 * jMat Real.pi := by
  rw [← phaseMat_pi, phaseMat_eq_jMat_zero_mul]

/-- DKP05 §2.1: `J(α) J(0) J(β) = J(α + β)` (asserted without proof there; JGADGET-1). -/
theorem jMat_mul_jMat_zero_mul (α β : ℝ) : jMat α * jMat 0 * jMat β = jMat (α + β) := by
  rw [← hadamardMat_eq_jMat_zero, jMat_eq_hadamard_mul_phase α, jMat_eq_hadamard_mul_phase β,
    jMat_eq_hadamard_mul_phase (α + β), ← phaseMat_mul]
  calc hadamardMat * phaseMat α * hadamardMat * (hadamardMat * phaseMat β)
      = hadamardMat * phaseMat α * (hadamardMat * hadamardMat) * phaseMat β := by
        simp only [Matrix.mul_assoc]
    _ = hadamardMat * (phaseMat α * phaseMat β) := by
        rw [hadamardMat_mul_self, Matrix.mul_one, Matrix.mul_assoc]

end

end QCertBench.JGADGET
