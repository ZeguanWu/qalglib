import QCertBench.QLSP.Statement
import QCertBench.CIRCUIT.Main

/-!
# QLSP: proofs of the claims

The five conjuncts of `QCertBench.QLSP.Statement`: invertibility under the QLSP promise, the
target is a unit vector, the sources' targets agree, the spectrum condition in operator norms,
and HHL's error convention. Each is a short derivation from the definitions; the operator-norm
equivalence uses Mathlib's spectral radius of a self-adjoint element of a C⋆-algebra (matrices
with the L2 operator norm).
-/

namespace QCertBench.QLSP

open QCertBench.CIRCUIT Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal ENNReal

noncomputable section

variable {n : ℕ}

/-! ## The inverse acting on states -/

lemma act_inv_act {A : Op n} (hA : IsUnit A) (x : State n) : act A⁻¹ (act A x) = x := by
  have h : A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).1 hA)
  have := congrArg (fun M => act M x) h
  simpa [act_mul, act_one] using this

lemma act_act_inv {A : Op n} (hA : IsUnit A) (x : State n) : act A (act A⁻¹ x) = x := by
  have h : A * A⁻¹ = 1 := mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA)
  have := congrArg (fun M => act M x) h
  simpa [act_mul, act_one] using this

lemma act_inv_ne_zero {A : Op n} (hA : IsUnit A) {b : State n} (hb : b ≠ 0) :
    act A⁻¹ b ≠ 0 := fun h => hb (by rw [← act_act_inv hA b, h, map_zero])

/-! ## The QLSP interval -/

/-- For `k > 0`, membership in `[−1, −k] ∪ [k, 1]` is `k ≤ |r| ≤ 1`. -/
lemma mem_qlspSet_iff {k r : ℝ} (hk : 0 < k) :
    r ∈ Set.Icc (-1) (-k) ∪ Set.Icc k 1 ↔ k ≤ |r| ∧ |r| ≤ 1 := by
  simp only [Set.mem_union, Set.mem_Icc, le_abs, abs_le]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
    · exact ⟨Or.inl h1, by linarith, h2⟩
  · rintro ⟨h | h, h1, h2⟩
    · exact Or.inr ⟨h, h2⟩
    · exact Or.inl ⟨h1, by linarith⟩

/-! ## Claim 1: invertibility -/

/-- **de Wolf §10.1 and footnote 1**: the QLSP promise makes `A` invertible. -/
theorem invertible : Invertible := by
  intro n κ A ⟨hκ, _, hs⟩
  have hk : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  refine (spectrum.zero_notMem_iff ℝ).1 fun h0 => ?_
  have := ((mem_qlspSet_iff hk).1 (hs h0)).1
  rw [abs_zero] at this
  linarith

/-! ## Claims 2 and 3: the target state -/

/-- **The target is a state**: `‖A⁻¹|b⟩/‖A⁻¹|b⟩‖‖ = 1`. -/
theorem targetUnit : TargetUnit := by
  intro n A b hA hb
  have hx := act_inv_ne_zero hA hb
  unfold solState
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- **The sources' targets agree**: with `Ax = b`, `A⁻¹(b/‖b‖)/‖A⁻¹(b/‖b‖)‖ = x/‖x‖`. -/
theorem targetsAgree : TargetsAgree := by
  intro n A b x hA hb hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hb (by rw [← hx, map_zero])
  have hAb : act A⁻¹ b = x := by rw [← hx, act_inv_act hA]
  have hbn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  unfold solState
  rw [map_smul, hAb, norm_smul, smul_smul, norm_inv, Complex.norm_real, norm_norm]
  congr 1
  have hb' : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hbn
  have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hxn
  push_cast
  field_simp

/-! ## Claim 4: the spectrum condition in operator norms -/

/-- A real point of the spectrum is bounded by the operator norm. -/
lemma abs_le_norm_of_mem {A : Op n} {r : ℝ} (hr : r ∈ spectrum ℝ A) : |r| ≤ ‖A‖ := by
  have hc : algebraMap ℝ ℂ r ∈ spectrum ℂ A := (spectrum.algebraMap_mem_iff ℂ).2 hr
  have := spectrum.norm_le_norm_of_mem hc
  rwa [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs] at this

/-- The real spectrum of the inverse is the inverse of the real spectrum. -/
lemma mem_spectrum_inv {A : Op n} (hA : IsUnit A) {r : ℝ} :
    r ∈ spectrum ℝ A⁻¹ ↔ r⁻¹ ∈ spectrum ℝ A := by
  obtain ⟨u, rfl⟩ := hA
  rw [← Matrix.coe_units_inv, ← spectrum.map_inv (𝕜 := ℝ) u, Set.mem_inv]

/-- For a Hermitian `A`, a bound on the real spectrum bounds the operator norm. -/
lemma norm_le_of_spectrum {A : Op n} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ r ∈ spectrum ℝ A, |r| ≤ c) : ‖A‖ ≤ c := by
  have hsr : spectralRadius ℂ A = ‖A‖₊ := hA.isSelfAdjoint.spectralRadius_eq_nnnorm
  let C : ℝ≥0 := ⟨c, hc⟩
  have key : spectralRadius ℂ A ≤ (C : ℝ≥0∞) := by
    refine iSup₂_le fun k hk0 => ?_
    rw [quasispectrum_eq_spectrum_union_zero, Set.mem_union, Set.mem_singleton_iff] at hk0
    rcases hk0 with hk | rfl
    swap
    · simp
    have hre : k = (k.re : ℂ) := hA.isSelfAdjoint.mem_spectrum_eq_re hk
    have hk' : algebraMap ℝ ℂ k.re ∈ spectrum ℂ A := by
      rw [Complex.coe_algebraMap, ← hre]
      exact hk
    have hr := h _ ((spectrum.algebraMap_mem_iff ℂ).1 hk')
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, hre, Complex.norm_real,
      Real.norm_eq_abs]
    exact hr
  rw [hsr, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm] at key
  exact key

/-- **The spectrum condition in operator norms** (de Wolf §10.1; HHL App. A; CKS p. 3). -/
theorem conditionNorm : ConditionNorm := by
  intro n κ A hκ hA
  have hk : 0 < κ⁻¹ := inv_pos.2 (by linarith)
  constructor
  · intro hQ
    have hU : IsUnit A := invertible n κ A hQ
    obtain ⟨-, -, hs⟩ := hQ
    refine ⟨hU, norm_le_of_spectrum hA zero_le_one fun r hr =>
      ((mem_qlspSet_iff hk).1 (hs hr)).2, ?_⟩
    refine norm_le_of_spectrum hA.inv (by linarith) fun r hr => ?_
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (spectrum.zero_notMem_iff ℝ).2 (isUnit_nonsing_inv_iff.2 hU) hr
    have h1 := ((mem_qlspSet_iff hk).1 (hs ((mem_spectrum_inv hU).1 hr))).1
    rw [abs_inv] at h1
    have hra : 0 < |r| := abs_pos.2 hr0
    have hκ0 : 0 < κ := by linarith
    calc |r| = (|r|⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (κ⁻¹)⁻¹ := inv_anti₀ hk h1
      _ = κ := inv_inv κ
  · rintro ⟨hU, h1, hκA⟩
    refine ⟨hκ, hA, fun r hr => (mem_qlspSet_iff hk).2 ⟨?_, (abs_le_norm_of_mem hr).trans h1⟩⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (spectrum.zero_notMem_iff ℝ).2 hU hr
    have hinv : r⁻¹ ∈ spectrum ℝ A⁻¹ := (mem_spectrum_inv hU).2 (by rwa [inv_inv])
    have h2 := (abs_le_norm_of_mem hinv).trans hκA
    rw [abs_inv] at h2
    have hra : 0 < |r| := abs_pos.2 hr0
    calc κ⁻¹ ≤ (|r|⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hra) h2
      _ = |r| := inv_inv _

/-! ## Claim 5: HHL's error convention -/

/-- **HHL App. A**: for states, `‖α − β‖ = √(2(1 − Re⟨α|β⟩))`. -/
theorem errorConvention : ErrorConvention := by
  intro N α β hα hβ
  rw [← Real.sqrt_sq (norm_nonneg (α - β)), norm_sub_sq (𝕜 := ℂ), hα, hβ, RCLike.re_to_complex]
  congr 1
  ring

end

end QCertBench.QLSP
