import QCertBench.DISCADIAB.Statement

/-!
# DISCADIAB: the scalar estimates of CAS22 §III.F and App. D3

For `0 ≤ z ≤ 1/2` (CAS22 (102)): `𝒟₁(z) ≤ ξ₁ = 2/√3`, `𝒟₂(z) ≤ ξ₂z` with `ξ₂ = 2√3 − 2`,
`𝒟₃(z) ≤ ξ₃z` with `ξ₃ = 8/(3√3)`; and `1 − cos(θ/2) ≥ θ²/π²` for `0 ≤ θ ≤ π`. The numeric
constants of (108): `48ξ₂² + 6πξ₃ + (8π + 32)ξ₁ + 8πξ₂ + 3πξ₂ξ₃ + (4π + 16)ξ₁ξ₂ ≤ 305`,
`6ξ₃ + 8ξ₁ + 3ξ₂ξ₃ + 4ξ₁ξ₂ = 32`, `32 + 8ξ₂ ≤ 44`, `8ξ₂ ≤ 12`, `4ξ₂ ≤ 6`.
-/

namespace QCertBench.DISCADIAB

open Real

/-- `ξ₁ = 2/√3`. -/
noncomputable def ξ₁ : ℝ := 2 / √3
/-- `ξ₂ = 2√3 − 2`. -/
noncomputable def ξ₂ : ℝ := 2 * √3 - 2
/-- `ξ₃ = 8/(3√3)`. -/
noncomputable def ξ₃ : ℝ := 8 / (3 * √3)

theorem sqrt3_sq : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
theorem sqrt3_pos : 0 < √3 := sqrt_pos.mpr (by norm_num)
theorem sqrt3_gt : (1.7320 : ℝ) < √3 := by
  rw [lt_sqrt (by norm_num)]; norm_num
theorem sqrt3_lt : √3 < (1.7321 : ℝ) := by
  rw [sqrt_lt' (by norm_num)]; norm_num

theorem ξ₁_eq : ξ₁ = 2 * √3 / 3 := by
  unfold ξ₁; have := sqrt3_pos; field_simp; nlinarith [sqrt3_sq]
theorem ξ₃_eq : ξ₃ = 8 * √3 / 9 := by
  unfold ξ₃; have := sqrt3_pos; field_simp; nlinarith [sqrt3_sq]

theorem ξ₁_pos : 0 < ξ₁ := by rw [ξ₁_eq]; have := sqrt3_pos; positivity
theorem ξ₂_pos : 0 < ξ₂ := by unfold ξ₂; linarith [sqrt3_gt]
theorem ξ₃_pos : 0 < ξ₃ := by rw [ξ₃_eq]; have := sqrt3_pos; positivity

/-- CAS22 (102): `𝒟₁(z) ≤ ξ₁` for `0 ≤ z ≤ 1/2`. -/
theorem D₁_le_ξ₁ {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : D₁ z ≤ ξ₁ := by
  unfold D₁ ξ₁
  have : √3 / 2 ≤ √(1 - z ^ 2) := by
    rw [show √3 / 2 = √(3 / 4) by
      rw [sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by nlinarith)
  have hs := sqrt3_pos
  rw [div_le_div_iff₀ (by linarith) hs]
  linarith

/-- CAS22 (102): `𝒟₂(z) ≤ ξ₂ z` for `0 ≤ z ≤ 1/2`. -/
theorem D₂_le_ξ₂ {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : D₂ z ≤ ξ₂ * z := by
  unfold D₂ ξ₂
  set a := 2 * √3 - 2
  have ha : a ^ 2 + 4 * a - 8 = 0 := by simp only [a]; nlinarith [sqrt3_sq]
  have ha0 : 1 < a := by simp only [a]; linarith [sqrt3_gt]
  have ha4 : a < 4 := by simp only [a]; linarith [sqrt3_lt]
  have hz1 : 0 < 1 - z := by linarith
  rw [sub_le_iff_le_add, add_comm, sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hz1]
  -- `(1 − z)(1 + az)² − (1 + z) = z(1/2 − z)(a²z + a(2 − a/2))`
  have key : (1 + a * z) ^ 2 * (1 - z) - (1 + z) =
      z * ((1 / 2 - z) * (a ^ 2 * z + a * (2 - a / 2))) := by
    linear_combination (z / 4) * ha
  have : 0 ≤ z * ((1 / 2 - z) * (a ^ 2 * z + a * (2 - a / 2))) := by
    have : 0 ≤ a * (2 - a / 2) := by nlinarith
    have : 0 ≤ 1 / 2 - z := by linarith
    positivity
  nlinarith [key]

/-- `(1 − z²)^{3/2} ≥ 3√3/8` for `0 ≤ z ≤ 1/2`. -/
theorem rpow_three_halves_ge {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    3 * √3 / 8 ≤ (1 - z ^ 2) ^ ((3 : ℝ) / 2) := by
  have hb : (3 / 4 : ℝ) ≤ 1 - z ^ 2 := by nlinarith
  have e : ((3 : ℝ) / 4) ^ ((3 : ℝ) / 2) = 3 * √3 / 8 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one,
      ← sqrt_eq_rpow, sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
    ring
  rw [← e]
  exact rpow_le_rpow (by norm_num) hb (by norm_num)

/-- CAS22 (102): `𝒟₃(z) ≤ ξ₃ z` for `0 ≤ z ≤ 1/2`. -/
theorem D₃_le_ξ₃ {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : D₃ z ≤ ξ₃ * z := by
  unfold D₃ ξ₃
  have hb := rpow_three_halves_ge h0 h1
  have hs := sqrt3_pos
  have hp : 0 < (1 - z ^ 2) ^ ((3 : ℝ) / 2) := by linarith [show 0 < 3 * √3 / 8 by positivity]
  rw [div_le_iff₀ hp]
  calc z = 8 / (3 * √3) * z * (3 * √3 / 8) := by field_simp
    _ ≤ 8 / (3 * √3) * z * (1 - z ^ 2) ^ ((3 : ℝ) / 2) := by gcongr

/-- `sin x ≥ (2√2/π) x` on `[0, π/4]`, by concavity of `sin` on `[0, π]`. -/
theorem sin_ge_quarter {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 4) :
    2 * √2 / π * x ≤ sin x := by
  have hπ := pi_pos
  set t := x / (π / 4)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  have hc := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, hπ.le⟩)
    (show π / 4 ∈ Set.Icc 0 π from ⟨by positivity, by linarith⟩) (show 0 ≤ 1 - t by linarith) ht0
    (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, sin_zero, sin_pi_div_four] at hc
  have hx : t * (π / 4) = x := by simp only [t]; field_simp
  rw [hx] at hc
  calc 2 * √2 / π * x = t * (√2 / 2) := by simp only [t]; field_simp; ring
    _ ≤ sin x := hc

/-- CAS22 §III.F: `1 − cos(θ/2) ≥ θ²/π²` for `0 ≤ θ ≤ π`. -/
theorem one_sub_cos_ge {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) : θ ^ 2 / π ^ 2 ≤ 1 - cos (θ / 2) := by
  have hπ := pi_pos
  have e : 1 - cos (θ / 2) = 2 * sin (θ / 4) ^ 2 := by
    rw [show θ / 2 = 2 * (θ / 4) by ring, cos_two_mul, sin_sq]; ring
  rw [e]
  have hs := sin_ge_quarter (x := θ / 4) (by positivity) (by linarith)
  have h2 : (2 : ℝ) = √2 * √2 := (mul_self_sqrt (by norm_num)).symm
  have : 0 ≤ 2 * √2 / π * (θ / 4) := by positivity
  calc θ ^ 2 / π ^ 2 = 2 * (2 * √2 / π * (θ / 4)) ^ 2 := by
        field_simp; rw [show (√2) ^ 2 = 2 by rw [sq_sqrt (by norm_num)]]; ring
    _ ≤ 2 * sin (θ / 4) ^ 2 := by gcongr

/-! ### The constants of (108) -/

theorem const_305 :
    48 * ξ₂ ^ 2 + 6 * π * ξ₃ + (8 * π + 32) * ξ₁ + 8 * π * ξ₂ + 3 * π * ξ₂ * ξ₃ +
      (4 * π + 16) * ξ₁ * ξ₂ ≤ 305 := by
  rw [ξ₁_eq, ξ₃_eq]
  unfold ξ₂
  have hs := sqrt3_sq
  have e : 48 * (2 * √3 - 2) ^ 2 + 6 * π * (8 * √3 / 9) + (8 * π + 32) * (2 * √3 / 3) +
      8 * π * (2 * √3 - 2) + 3 * π * (2 * √3 - 2) * (8 * √3 / 9) +
      (4 * π + 16) * (2 * √3 / 3) * (2 * √3 - 2) = 832 - 384 * √3 + 16 * π * (√3 + 1) := by
    ring_nf; rw [show √3 ^ 2 = 3 by rw [sq_sqrt (by norm_num)]]; ring
  rw [e]
  have := pi_lt_d4
  have := sqrt3_gt
  have := sqrt3_lt
  nlinarith

theorem const_32 : 6 * ξ₃ + 8 * ξ₁ + 3 * ξ₂ * ξ₃ + 4 * ξ₁ * ξ₂ = 32 := by
  rw [ξ₁_eq, ξ₃_eq]
  unfold ξ₂
  ring_nf
  rw [show √3 ^ 2 = 3 by rw [sq_sqrt (by norm_num)]]
  ring

theorem const_44 : 32 + 8 * ξ₂ ≤ 44 := by unfold ξ₂; linarith [sqrt3_lt]
theorem const_12 : 8 * ξ₂ ≤ 12 := by unfold ξ₂; linarith [sqrt3_lt]
theorem const_6 : 4 * ξ₂ ≤ 6 := by unfold ξ₂; linarith [sqrt3_lt]

end QCertBench.DISCADIAB
