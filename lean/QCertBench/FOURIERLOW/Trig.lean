import QCertBench.FOURIERLOW.Statement

/-!
# FOURIERLOW: the sine bound

`AGGW17` p. 49 uses, without proof, "for all `δ ∈ [0, 1]`: `sin((1 − δ)π/2) ≤ 1 − δ²`". It is proved here
(hard rule 4): near `δ = 1` from `sin u ≤ u`, and for the rest from `cos t ≤ 1 − t²/2 + 5t⁴/96`, `|t| ≤ 1`.
-/

namespace QCertBench.FOURIERLOW

open Real

/-- `cos(πδ/2) = sin((1 − δ)π/2) ≤ 1 − δ²` on `[0, 1]`. -/
theorem cos_pi_mul_half_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : cos (π * δ / 2) ≤ 1 - δ ^ 2 := by
  have hpi3 : 3 < π := Real.pi_gt_three
  have hpi4 : π < 3.15 := Real.pi_lt_d2
  by_cases hδ : 3 / 5 ≤ δ
  · have e : cos (π * δ / 2) = sin (π * (1 - δ) / 2) := by
      rw [← Real.cos_pi_div_two_sub]
      congr 1
      ring
    have hu : 0 ≤ π * (1 - δ) / 2 := by
      have : 0 ≤ 1 - δ := by linarith
      positivity
    have hs : sin (π * (1 - δ) / 2) ≤ π * (1 - δ) / 2 := Real.sin_le hu
    have hm : (1 - δ) * (π / 2) ≤ (1 - δ) * (1 + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [e]
    nlinarith
  · have hδ' : δ < 3 / 5 := not_le.mp hδ
    have ht0 : 0 ≤ π * δ / 2 := by positivity
    have ht1 : π * δ / 2 ≤ 1 := by nlinarith
    have hb := Real.cos_bound (x := π * δ / 2) (by rw [abs_of_nonneg ht0]; exact ht1)
    have hup := (abs_le.mp hb).2
    rw [abs_of_nonneg ht0] at hup
    set t := π * δ / 2 with ht
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
    have hsq : 9 / 4 * δ ^ 2 ≤ t ^ 2 := by
      have : (3 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hpi3.le 2
      have e : t ^ 2 = π ^ 2 * δ ^ 2 / 4 := by
        rw [ht]
        ring
      rw [e]
      nlinarith [sq_nonneg δ]
    nlinarith [sq_nonneg δ]

/-- On `[−1 + δ, 1 − δ]`, `|sin(πx/2)| ≤ 1 − δ²`. -/
theorem abs_sin_le {δ x : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hx : x ∈ Set.Icc (-1 + δ) (1 - δ)) :
    |sin (π * x / 2)| ≤ 1 - δ ^ 2 := by
  have hpi : 0 < π := Real.pi_pos
  obtain ⟨hx1, hx2⟩ := hx
  have e : cos (π * δ / 2) = sin (π * (1 - δ) / 2) := by
    rw [← Real.cos_pi_div_two_sub]
    congr 1
    ring
  have htop : π * (1 - δ) / 2 ≤ π / 2 := by nlinarith
  have key : ∀ u : ℝ, u ∈ Set.Icc (-1 + δ) (1 - δ) → sin (π * u / 2) ≤ 1 - δ ^ 2 := by
    intro u hu
    refine le_trans ?_ (cos_pi_mul_half_le h0 h1)
    rw [e]
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ htop ?_
    · nlinarith [hu.1]
    · nlinarith [hu.2]
  rw [abs_le]
  constructor
  · have := key (-x) ⟨by linarith, by linarith⟩
    have e2 : sin (π * -x / 2) = - sin (π * x / 2) := by
      rw [← Real.sin_neg]
      congr 1
      ring
    rw [e2] at this
    linarith
  · exact key x ⟨hx1, hx2⟩

end QCertBench.FOURIERLOW
