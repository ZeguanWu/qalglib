import QCertBench.FPAA.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# FPAA: Chebyshev polynomials, `T_{1/L}`, `γ` and the width

Real-variable facts for item `FPAA`: `T_n` on `cos` and `cosh`, the inverse `T_{1/L}` on
`[1, ∞)` (claim `Gamma`), the bounds `|T_L| ≤ 1` on `[−1, 1]` and `T_L > 1` on `(1, ∞)`, the width
`w = tanh²(arcosh(1/δ)/L)` and its bound `w ≤ (log(2/δ)/L)²` (claim `WidthBound`), and the Lucas
sequence `V_n(x, γ²/4) = 2(γ/2)^n T_n(x/γ)`.
-/

namespace QCertBench.FPAA

open Real

noncomputable section

/-! ## `T_n` -/

lemma chebT_zero (y : ℝ) : chebT 0 y = 1 := by
  simp [chebT]

lemma chebT_one (y : ℝ) : chebT 1 y = y := by
  simp [chebT]

lemma chebT_add_two (n : ℕ) (y : ℝ) :
    chebT (n + 2) y = 2 * y * chebT (n + 1) y - chebT n y := by
  simp only [chebT]
  have h2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [h2, h1, Polynomial.Chebyshev.T_add_two]
  simp [Polynomial.eval_sub, Polynomial.eval_mul]

lemma chebT_cos (n : ℕ) (a : ℝ) : chebT n (cos a) = cos (n * a) := by
  rw [chebT, Polynomial.Chebyshev.T_real_cos]
  norm_cast

lemma chebT_cosh (n : ℕ) (a : ℝ) : chebT n (cosh a) = cosh (n * a) := by
  rw [chebT, Polynomial.Chebyshev.T_real_cosh]
  norm_cast

/-- `|T_n(y)| ≤ 1` for `|y| ≤ 1`. -/
lemma abs_chebT_le_one (n : ℕ) {y : ℝ} (h1 : -1 ≤ y) (h2 : y ≤ 1) : |chebT n y| ≤ 1 := by
  rw [← cos_arccos h1 h2, chebT_cos]
  exact abs_cos_le_one _

/-- `T_L(y) > 1` for `y > 1` and `L ≥ 1`. -/
lemma one_lt_chebT {L : ℕ} (hL : 1 ≤ L) {y : ℝ} (hy : 1 < y) : 1 < chebT L y := by
  rw [← cosh_arcosh hy.le, chebT_cosh, one_lt_cosh]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  exact mul_ne_zero hL'.ne' (arcosh_pos hy).ne'

/-- `T_L(0) = 0` for odd `L`. -/
lemma chebT_odd_zero (l : ℕ) : chebT (2 * l + 1) 0 = 0 := by
  have h' : ((2 * l + 1 : ℕ) : ℝ) * (π / 2) = (l : ℝ) * π + π / 2 := by push_cast; ring
  have h := chebT_cos (2 * l + 1) (π / 2)
  rw [cos_pi_div_two, h', cos_add_pi_div_two, sin_nat_mul_pi, neg_zero] at h
  exact h

/-! ## `T_{1/L}` and `γ` -/

lemma one_le_chebTInv (L : ℕ) (y : ℝ) : 1 ≤ chebTInv L y :=
  one_le_cosh _

lemma chebTInv_pos (L : ℕ) (y : ℝ) : 0 < chebTInv L y :=
  cosh_pos _

lemma chebT_chebTInv {L : ℕ} (hL : 1 ≤ L) {y : ℝ} (hy : 1 ≤ y) :
    chebT L (chebTInv L y) = y := by
  have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hL)
  rw [chebTInv, chebT_cosh, mul_div_cancel₀ _ hL', cosh_arcosh hy]

lemma eq_chebTInv {L : ℕ} (hL : 1 ≤ L) {y y' : ℝ} (hy' : 1 ≤ y') (h : chebT L y' = y) :
    y' = chebTInv L y := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hb := arcosh_nonneg hy'
  rw [← cosh_arcosh hy', chebT_cosh] at h
  have hc : arcosh y = L * arcosh y' := by
    rw [← h, arcosh_cosh (mul_nonneg hL'.le hb)]
  rw [chebTInv, hc, mul_div_cancel_left₀ _ hL'.ne', cosh_arcosh hy']

lemma gam_pos (L : ℕ) (δ : ℝ) : 0 < gam L δ :=
  inv_pos.2 (chebTInv_pos L _)

lemma gam_le_one (L : ℕ) (δ : ℝ) : gam L δ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_chebTInv L _)

lemma one_le_inv_of_le_one {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : 1 ≤ δ⁻¹ :=
  one_le_inv₀ h0 |>.2 h1

/-- **Claim `Gamma`.** -/
theorem gamma_proof : Gamma := by
  intro L hL δ h0 h1
  have hy := one_le_inv_of_le_one h0 h1
  exact ⟨one_le_chebTInv L _, chebT_chebTInv hL hy, fun y' hy' h => eq_chebTInv hL hy' h,
    gam_pos L δ, gam_le_one L δ⟩

/-- `T_L(1/γ) = 1/δ`. -/
lemma chebT_inv_gam {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    chebT L (gam L δ)⁻¹ = δ⁻¹ := by
  rw [gam, inv_inv, chebT_chebTInv hL (one_le_inv_of_le_one h0 h1)]

/-! ## The width -/

/-- `tanh a ≤ a` for `a ≥ 0`, as `sinh a ≤ a cosh a`. -/
lemma sinh_le_mul_cosh {a : ℝ} (ha : 0 ≤ a) : sinh a ≤ a * cosh a := by
  let f : ℝ → ℝ := fun t => t * cosh t - sinh t
  have hd : ∀ t, HasDerivAt f (t * sinh t) t := by
    intro t
    have h := ((hasDerivAt_id t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)
    have he : (1 : ℝ) * cosh t + id t * sinh t - cosh t = t * sinh t := by
      simp only [id, one_mul]; ring
    rw [he] at h
    exact h
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_nonneg (le_of_lt ht) (sinh_nonneg_iff.2 (le_of_lt ht))
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ha) ha
  simp only [f, zero_mul, sinh_zero, sub_zero] at this
  linarith

lemma arcosh_le_log_two_mul {y : ℝ} (hy : 1 ≤ y) : arcosh y ≤ log (2 * y) := by
  rw [arcosh]
  have hy0 : 0 < y := by linarith
  have hs : √(y ^ 2 - 1) ≤ y := (sqrt_le_left hy0.le).2 (by linarith)
  exact log_le_log (by positivity) (by linarith)

/-- The width as `1 − 1/cosh²(arcosh(1/δ)/L)`. -/
lemma width_eq (L : ℕ) (δ : ℝ) :
    width L δ = 1 - (cosh (arcosh δ⁻¹ / L) ^ 2)⁻¹ := rfl

lemma width_lt_one (L : ℕ) (δ : ℝ) : width L δ < 1 := by
  rw [width]
  have := chebTInv_pos L δ⁻¹
  have : 0 < (chebTInv L δ⁻¹ ^ 2)⁻¹ := by positivity
  linarith

/-- **Claim `WidthBound`**: `w ≤ (log(2/δ)/L)²`. -/
theorem widthBound_proof : WidthBound := by
  intro L hL δ h0 h1
  have hy := one_le_inv_of_le_one h0 h1
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  set a := arcosh δ⁻¹ / L with ha
  have ha0 : 0 ≤ a := div_nonneg (arcosh_nonneg hy) hL'.le
  have hab : a ≤ log (2 / δ) / L := by
    rw [ha]
    refine div_le_div_of_nonneg_right ?_ hL'.le
    have := arcosh_le_log_two_mul hy
    rwa [← div_eq_mul_inv] at this
  have hc := cosh_pos a
  have hw : width L δ = sinh a ^ 2 / cosh a ^ 2 := by
    rw [width_eq, ← ha]
    field_simp
    rw [cosh_sq]
    ring
  rw [hw, div_le_iff₀ (by positivity)]
  have h1' := sinh_le_mul_cosh ha0
  have h2' : 0 ≤ sinh a := sinh_nonneg_iff.2 ha0
  calc sinh a ^ 2 ≤ (a * cosh a) ^ 2 := pow_le_pow_left₀ h2' h1' 2
    _ = a ^ 2 * cosh a ^ 2 := by ring
    _ ≤ (log (2 / δ) / L) ^ 2 * cosh a ^ 2 := by gcongr

/-- The width decreases with `L`. -/
lemma width_anti {L L' : ℕ} (hL : 1 ≤ L) (hLL : L ≤ L') {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    width L' δ ≤ width L δ := by
  have hy := one_le_inv_of_le_one h0 h1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hLL' : (L : ℝ) ≤ L' := by exact_mod_cast hLL
  have hb := arcosh_nonneg hy
  have hc : chebTInv L' δ⁻¹ ≤ chebTInv L δ⁻¹ := by
    rw [chebTInv, chebTInv, cosh_le_cosh, abs_of_nonneg (div_nonneg hb (hL0.trans_le hLL').le),
      abs_of_nonneg (div_nonneg hb hL0.le)]
    exact div_le_div_of_nonneg_left hb hL0 hLL'
  have hc0 := chebTInv_pos L' δ⁻¹
  rw [width, width]
  have : (chebTInv L δ⁻¹ ^ 2)⁻¹ ≤ (chebTInv L' δ⁻¹ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hc0.le hc 2)
  linarith

/-! ## Eq. (1)'s right side -/

/-- `λ ≥ w` gives `P_L ≥ 1 − δ²` in the closed form. -/
lemma succFormula_ge {L : ℕ} {δ lam : ℝ} (hlam1 : lam ≤ 1) (hw : width L δ ≤ lam) :
    1 - δ ^ 2 ≤ succFormula L δ lam := by
  set c := chebTInv L δ⁻¹
  have hc := chebTInv_pos L δ⁻¹
  have hx0 : 0 ≤ √(1 - lam) := sqrt_nonneg _
  have hcx : c * √(1 - lam) ≤ 1 := by
    have hsq : √(1 - lam) ^ 2 ≤ (c⁻¹) ^ 2 := by
      rw [sq_sqrt (by linarith), inv_pow]
      rw [width] at hw
      linarith
    have := (pow_le_pow_iff_left₀ hx0 (inv_pos.2 hc).le two_ne_zero).1 hsq
    calc c * √(1 - lam) ≤ c * c⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hc.ne'
  have hT := abs_chebT_le_one L (by nlinarith [mul_nonneg hc.le hx0]) hcx
  have hT2 : chebT L (c * √(1 - lam)) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (chebT L (c * √(1 - lam)))]
  rw [succFormula]
  nlinarith [sq_nonneg δ]

/-- `λ < w` gives `P_L < 1 − δ²` in the closed form. -/
lemma succFormula_lt {L : ℕ} (hL : 1 ≤ L) {δ lam : ℝ} (h0 : 0 < δ) (hw : lam < width L δ) :
    succFormula L δ lam < 1 - δ ^ 2 := by
  set c := chebTInv L δ⁻¹
  have hc := chebTInv_pos L δ⁻¹
  have hlt : 1 < c * √(1 - lam) := by
    rw [width] at hw
    have h1 : (c ^ 2)⁻¹ < 1 - lam := by linarith
    have h2 : 0 < 1 - lam := lt_of_le_of_lt (by positivity) h1
    have h3 : c⁻¹ < √(1 - lam) := by
      rw [← sqrt_sq (inv_pos.2 hc).le, inv_pow]
      exact sqrt_lt_sqrt (by positivity) h1
    calc 1 = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ < c * √(1 - lam) := by gcongr
  have hT := one_lt_chebT hL hlt
  rw [succFormula]
  have : 1 < chebT L (c * √(1 - lam)) ^ 2 := by nlinarith
  nlinarith [sq_pos_of_pos h0]

/-! ## The Lucas sequence -/

/-- The Lucas sequence `V₀ = 2`, `V₁ = t`, `V_{n+2} = t V_{n+1} − q V_n`: the trace of `M^n` for a
`2 × 2` matrix with trace `t` and determinant `q`. -/
def lucasV (t q : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => t
  | n + 2 => t * lucasV t q (n + 1) - q * lucasV t q n

/-- `V_n(x, γ²/4) = 2 (γ/2)^n T_n(x/γ)`. -/
lemma lucasV_cheb {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) (n : ℕ) :
    lucasV x ((γ : ℂ) ^ 2 / 4) n = 2 * ((γ : ℂ) / 2) ^ n * (chebT n (x / γ) : ℂ) := by
  have hγ' : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  have key : ∀ n, lucasV x ((γ : ℂ) ^ 2 / 4) n = 2 * ((γ : ℂ) / 2) ^ n * (chebT n (x / γ) : ℂ) ∧
      lucasV x ((γ : ℂ) ^ 2 / 4) (n + 1) =
        2 * ((γ : ℂ) / 2) ^ (n + 1) * (chebT (n + 1) (x / γ) : ℂ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [lucasV, chebT_zero], ?_⟩
      simp only [lucasV, zero_add, chebT_one, pow_one]
      push_cast
      field_simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [show n + 1 + 1 = n + 2 from rfl, lucasV, ih.1, ih.2, chebT_add_two]
      push_cast
      field_simp
      ring
  exact (key n).1

end

end QCertBench.FPAA
