import Mathlib

/-!
# BHMTPHASE: the two nearest outcomes carry at least `8/π²`

BHMT (arXiv:quant-ph/0005055v1) prove `Prob(d(X/M, ω) ≤ 1/M) ≥ 8/π²` (Theorem 11, `M > 2`) from
"the fact that for `M > 2`, the given expression attains its minimum at `Δ = 1/(2M)` in the range
`0 ≤ Δ ≤ 1/M`", which they do not prove (issue BHMTPHASE-1 in `items/BHMTPHASE/ITEM.md`). This
item uses another local derivation instead. With `f = Mω - ⌊Mω⌋ ∈ (0, 1)`, the two nearest
outcomes have `Δ = f/M` and `Δ = (1 - f)/M`; bounding `sin(Δπ) ≤ Δπ` in each denominator leaves
`sin²(πf)/(πf)² + sin²(πf)/(π(1 - f))²`, and this file proves that it is at least `8/π²`
(equality at `f = 1/2`), from

  `8 (f(1 - f))² ≤ sin²(πf) (f² + (1 - f)²)` for `0 ≤ f ≤ 1`.

* For `f ≤ 1/4` (and by the symmetry `f ↦ 1 - f`, for `f ≥ 3/4`): the chord of the concave sine
  on `[0, π/4]` gives `sin(πf) ≥ 2√2 f`, so `sin²(πf) ≥ 8f²`.
* For `1/4 ≤ f ≤ 3/4`: `sin(πf) = cos(πt)` with `t = f - 1/2`, `cos x ≥ 1 - x²/2`, and a
  polynomial identity in `t` and `π` with `π < 3.15`.
-/

namespace QCertBench.BHMTPHASE

open Real

/-- The chord of the concave sine on `[0, π/4]`: `sin(πf) ≥ 2√2 f` for `0 ≤ f ≤ 1/4`. -/
lemma two_sqrt_two_mul_le_sin {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1 / 4) :
    2 * √2 * f ≤ sin (π * f) := by
  have hπ := Real.pi_pos
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show π / 4 ∈ Set.Icc 0 π from ⟨by positivity, by linarith⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_refl 0, hπ.le⟩)
    (show (0 : ℝ) ≤ 4 * f by linarith) (show (0 : ℝ) ≤ 1 - 4 * f by linarith)
    (show 4 * f + (1 - 4 * f) = 1 by ring)
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, add_zero, sin_pi_div_four] at h
  rw [show 4 * f * (π / 4) = π * f by ring] at h
  have e : 4 * f * (√2 / 2) = 2 * √2 * f := by ring
  linarith

/-- `8f² ≤ sin²(πf)` for `0 ≤ f ≤ 1/4`. -/
lemma eight_sq_le_sin_sq {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1 / 4) :
    8 * f ^ 2 ≤ sin (π * f) ^ 2 := by
  have hs := two_sqrt_two_mul_le_sin h0 h1
  have hs0 : 0 ≤ 2 * √2 * f := by positivity
  have h := pow_le_pow_left₀ hs0 hs 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith

/-- The inequality near the edges, `0 ≤ f ≤ 1/4`. -/
lemma key_edge {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1 / 4) :
    8 * (f * (1 - f)) ^ 2 ≤ sin (π * f) ^ 2 * (f ^ 2 + (1 - f) ^ 2) := by
  have hsq := eight_sq_le_sin_sq h0 h1
  have hA : 0 ≤ f ^ 2 + (1 - f) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_right hsq hA
  have e : 8 * f ^ 2 * (f ^ 2 + (1 - f) ^ 2) = 8 * (f * (1 - f)) ^ 2 + 8 * f ^ 4 := by ring
  have hf4 : 0 ≤ 8 * f ^ 4 := by positivity
  linarith

/-- The inequality in the middle, `1/4 ≤ f ≤ 3/4`. -/
lemma key_middle {f : ℝ} (h0 : 1 / 4 ≤ f) (h1 : f ≤ 3 / 4) :
    8 * (f * (1 - f)) ^ 2 ≤ sin (π * f) ^ 2 * (f ^ 2 + (1 - f) ^ 2) := by
  have hπ := Real.pi_pos
  have hπ2 : π ^ 2 < 9.93 := by nlinarith [Real.pi_lt_d2]
  set t := f - 1 / 2 with ht
  have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
  have hcos : sin (π * f) = cos (π * t) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg]
    congr 1
    rw [ht]
    ring
  set L := 1 - (π * t) ^ 2 / 2 with hL
  have hLc : L ≤ cos (π * t) := Real.one_sub_sq_div_two_le_cos
  have hpt : π ^ 2 * t ^ 2 ≤ 9.93 * (1 / 16) :=
    mul_le_mul hπ2.le ht2 (sq_nonneg t) (by norm_num)
  have hL0 : 0 ≤ L := by
    rw [hL, mul_pow]
    linarith
  have hsq : L ^ 2 ≤ cos (π * t) ^ 2 := pow_le_pow_left₀ hL0 hLc 2
  have hE : L ^ 2 * (f ^ 2 + (1 - f) ^ 2) - 8 * (f * (1 - f)) ^ 2 =
      2 * t ^ 2 * ((3 - π ^ 2 / 4 - 8 * t ^ 2) + 4 * t ^ 2 * (π ^ 2 / 8 - 1) ^ 2 +
        (π ^ 2 / 8) ^ 2 * 16 * t ^ 4) := by
    rw [hL, ht]
    ring
  have hB : 0 ≤ 3 - π ^ 2 / 4 - 8 * t ^ 2 := by linarith
  have hE0 : 0 ≤ 2 * t ^ 2 * ((3 - π ^ 2 / 4 - 8 * t ^ 2) + 4 * t ^ 2 * (π ^ 2 / 8 - 1) ^ 2 +
      (π ^ 2 / 8) ^ 2 * 16 * t ^ 4) := by
    have h1 : 0 ≤ 4 * t ^ 2 * (π ^ 2 / 8 - 1) ^ 2 := by positivity
    have h2 : 0 ≤ (π ^ 2 / 8) ^ 2 * 16 * t ^ 4 := by positivity
    have h3 : 0 ≤ 2 * t ^ 2 := by positivity
    exact mul_nonneg h3 (by linarith)
  have hA : 0 ≤ f ^ 2 + (1 - f) ^ 2 := by positivity
  have h := mul_le_mul_of_nonneg_right hsq hA
  rw [hcos]
  linarith

/-- `8 (f(1 - f))² ≤ sin²(πf) (f² + (1 - f)²)` for `0 ≤ f ≤ 1`. -/
lemma key_poly {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) :
    8 * (f * (1 - f)) ^ 2 ≤ sin (π * f) ^ 2 * (f ^ 2 + (1 - f) ^ 2) := by
  rcases le_or_gt f (1 / 4) with hf | hf
  · exact key_edge h0 hf
  rcases le_or_gt f (3 / 4) with hf' | hf'
  · exact key_middle hf.le hf'
  · have h := key_edge (f := 1 - f) (by linarith) (by linarith)
    rw [show π * (1 - f) = π - π * f by ring, Real.sin_pi_sub] at h
    calc 8 * (f * (1 - f)) ^ 2 = 8 * ((1 - f) * (1 - (1 - f))) ^ 2 := by ring
      _ ≤ sin (π * f) ^ 2 * ((1 - f) ^ 2 + (1 - (1 - f)) ^ 2) := h
      _ = sin (π * f) ^ 2 * (f ^ 2 + (1 - f) ^ 2) := by ring

/-- The two nearest outcomes: `sin²(πf)/(πf)² + sin²(πf)/(π(1 - f))² ≥ 8/π²` for `0 < f < 1`. -/
lemma two_nearest_bound {f : ℝ} (h0 : 0 < f) (h1 : f < 1) :
    8 / π ^ 2 ≤ sin (π * f) ^ 2 / (π * f) ^ 2 + sin (π * f) ^ 2 / (π * (1 - f)) ^ 2 := by
  have hk := key_poly h0.le h1.le
  have hπ := Real.pi_pos
  have hf' : 0 < 1 - f := by linarith
  have h4 := mul_le_mul_of_nonneg_left hk (pow_nonneg hπ.le 4)
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : 8 * ((π * f) ^ 2 * (π * (1 - f)) ^ 2) = π ^ 4 * (8 * (f * (1 - f)) ^ 2) := by ring
  have e2 : (sin (π * f) ^ 2 * (π * (1 - f)) ^ 2 + (π * f) ^ 2 * sin (π * f) ^ 2) * π ^ 2 =
      π ^ 4 * (sin (π * f) ^ 2 * (f ^ 2 + (1 - f) ^ 2)) := by ring
  rw [e1, e2]
  exact h4

end QCertBench.BHMTPHASE
