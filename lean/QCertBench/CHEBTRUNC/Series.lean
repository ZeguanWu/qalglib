import QCertBench.CHEBTRUNC.Thm81

/-!
# CHEBTRUNC — convergence of the Chebyshev series (analytic case)

ATAP Theorem 3.1 gives `f = Σ a_k T_k` for Lipschitz `f` through a cited standard result
(p. 14, [Markushevich 1985]). The route here (`ITEM.md`, R8): when the coefficients are absolutely
summable, as Theorem 8.1 makes them for analytic `f`, the Fourier coefficients of `θ ↦ f(cos θ)` on
`ℝ/2πℤ`, which are `a_0` and `a_{|k|}/2`, are summable, and Mathlib's
`has_pointwise_sum_fourier_series_of_summable` gives `f(cos θ) = Σ a_k cos kθ`.
-/

namespace QCertBench.CHEBTRUNC

open Complex MeasureTheory Filter Topology

local notation "π" => Real.pi

local instance factTwoPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

lemma fourier_coe_two_pi (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle (2 * π)) = exp (((n * x : ℝ) : ℂ) * I) := by
  rw [fourier_coe_apply]
  congr 1
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

lemma re_fourier_one (x : ℝ) : (fourier 1 (x : AddCircle (2 * π))).re = Real.cos x := by
  rw [fourier_coe_two_pi]; simp [exp_ofReal_mul_I_re]

/-- `t ↦ f(cos t)` as a continuous function on `ℝ/2πℤ`. -/
noncomputable def cosLift {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1)) :
    C(AddCircle (2 * π), ℂ) :=
  ⟨fun t => φ (fourier 1 t).re, hφ.comp_continuous (continuous_re.comp (fourier 1).continuous)
    fun t => by
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
      have h := re_fourier_one θ
      exact ⟨h ▸ Real.neg_one_le_cos θ, h ▸ Real.cos_le_one θ⟩⟩

lemma cosLift_coe {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1)) (θ : ℝ) :
    cosLift hφ (θ : AddCircle (2 * π)) = φ (Real.cos θ) := by
  simp only [cosLift, ContinuousMap.coe_mk, re_fourier_one]

lemma cos_natAbs_mul (k : ℤ) (θ : ℝ) : Real.cos ((k.natAbs : ℝ) * θ) = Real.cos (k * θ) := by
  rcases le_or_gt 0 k with hk | hk
  · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hk : (0 : ℝ) ≤ k)]
  · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hk : (k : ℝ) < 0), neg_mul, Real.cos_neg]

/-- The Fourier coefficients of `θ ↦ f(cos θ)`: `a_0` at `0`, and `a_{|k|}/2` otherwise. -/
lemma fourierCoeff_cosLift {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1)) (k : ℤ) :
    fourierCoeff (cosLift hφ) k = (if k = 0 then 1 else 1 / 2) * chebCoeff φ k.natAbs := by
  have hπ := Real.pi_pos
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add]
  have e : ∀ x : ℝ, fourier (-k) (x : AddCircle (2 * π)) • cosLift hφ (x : AddCircle (2 * π))
      = exp (-((k * x : ℝ) : ℂ) * I) * φ (Real.cos x) := by
    intro x
    rw [fourier_coe_two_pi, cosLift_coe, smul_eq_mul]
    congr 2; push_cast; ring
  simp_rw [e]
  rw [integral_full_period hφ k, chebCoeff_eq_cos hφ]
  simp_rw [cos_natAbs_mul]
  rw [Complex.real_smul]
  by_cases hk : k = 0
  · simp only [hk, Int.natAbs_zero, ↓reduceIte]
    push_cast; field_simp
  · have hk' : k.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hk
    simp only [hk, hk', ↓reduceIte]
    push_cast; field_simp

/-- **The Chebyshev series converges** (analytic case of ATAP Theorem 3.1, by the route of R8):
if `f` is continuous on `[-1, 1]` and its coefficients are absolutely summable, then
`f(x) = Σ_k a_k T_k(x)` on `[-1, 1]`. -/
theorem hasSum_chebSeries {φ : ℝ → ℂ} (hφ : ContinuousOn φ (Set.Icc (-1) 1))
    (hs : Summable fun n => ‖chebCoeff φ n‖) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n => chebCoeff φ n * chebT n x) (φ x) := by
  set g := cosLift hφ
  have hb : ∀ k : ℤ, ‖fourierCoeff g k‖ ≤ ‖chebCoeff φ k.natAbs‖ := by
    intro k
    rw [fourierCoeff_cosLift, norm_mul]
    have : ‖((if k = 0 then 1 else 1 / 2 : ℂ))‖ ≤ 1 := by split_ifs <;> norm_num
    calc _ ≤ 1 * ‖chebCoeff φ k.natAbs‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := one_mul _
  have hsum : Summable (fourierCoeff g) := by
    refine Summable.of_nat_of_neg ?_ ?_
    · exact Summable.of_norm_bounded hs fun n => by simpa using hb n
    · exact Summable.of_norm_bounded hs fun n => by simpa using hb (-n)
  -- the angle with `cos θ = x`
  set θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have h1 := has_pointwise_sum_fourier_series_of_summable hsum (θ : AddCircle (2 * π))
  have h2 := h1.nat_add_neg
  have hterm : ∀ n : ℕ, fourierCoeff g n • fourier n (θ : AddCircle (2 * π))
      + fourierCoeff g (-n) • fourier (-n) (θ : AddCircle (2 * π))
      = chebCoeff φ n * chebT n x + if n = 0 then chebCoeff φ 0 else 0 := by
    intro n
    rw [fourierCoeff_cosLift, fourierCoeff_cosLift, fourier_coe_two_pi, fourier_coe_two_pi,
      ← hcos, chebT_cos, smul_eq_mul, smul_eq_mul]
    have hcn : ((Real.cos (n * θ) : ℝ) : ℂ)
        = (exp (((n * θ : ℝ) : ℂ) * I) + exp (-(((n * θ : ℝ) : ℂ)) * I)) / 2 := by
      rw [ofReal_cos, ← two_cos]; ring
    rw [hcn]
    have hneg : (((-(n : ℤ) : ℤ) : ℝ) * θ : ℝ) = -((n : ℝ) * θ) := by push_cast; ring
    rw [hneg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      have hn1 : n ≠ 0 := hn.ne'
      simp only [hn0, neg_eq_zero, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, hn1,
        Int.cast_natCast, ofReal_neg, neg_mul, add_zero]
      ring
  simp_rw [hterm] at h2
  have h0 : fourierCoeff g 0 • fourier 0 (θ : AddCircle (2 * π)) = chebCoeff φ 0 := by
    rw [fourierCoeff_cosLift]; simp
  rw [h0, cosLift_coe, hcos] at h2
  have h3 := h2.sub (hasSum_ite_eq 0 (chebCoeff φ 0))
  simp only [add_sub_cancel_right] at h3
  exact h3

end QCertBench.CHEBTRUNC
