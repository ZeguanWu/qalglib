import QAlgLib.JACOBIANGER.Main
import QAlgLib.QSPREAL.Sanity

/-!
# LIUQSVTSIM: the polynomials and the number of steps (GSLW Lemmas 57 and 59)

GSLW (arXiv:1806.01838v1), proof of Theorem 58: the truncated Jacobi–Anger polynomials of Lemma 57
(item `JACOBIANGER`) approximate `cos(τx)` and `sin(τx)` on `[−1, 1]`.
* Corollary 18 needs polynomials bounded by `1`, which the print does not check. The truncations can
  exceed `1` by at most their error `ε`, so both are divided by `1 + ε` ("a tiny rescaling", GSLW
  p. 55); the error is then at most `2ε` (`exists_polys`).
* The number of steps is `N = 2 max(R, 1) + 1` with the truncation index `R ≤ r(θ, ·)/2`. At `R = 0` the
  cosine polynomial is constant, and Corollary 18 fails for degree `0` (issue QSVT-4).
* Lemma 59 with `q = 1` and with `q = log(1/θ)` (Liu et al., arXiv:2610.18589v1, p. 4) gives the two
  query bounds of Lemma 3 (`queries_le`).
-/

namespace QAlgLib.LIUQSVTSIM

open Polynomial Real
open QAlgLib.QSPCHAR (HasParity IsEvenPoly IsOddPoly)
open QAlgLib.JACOBIANGER (cosPoly sinPoly R57 r)

noncomputable section

/-! ### The polynomials -/

theorem isEvenPoly_T (k : ℕ) : IsEvenPoly (Chebyshev.T ℝ ((2 * k : ℕ) : ℤ)) := by
  rcases (QSPREAL.cor10_hyps_cheb (2 * k)).2.1 with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd (by exact_mod_cast h) (Nat.not_odd_iff_even.mpr (even_two_mul k))

theorem isOddPoly_T (k : ℕ) : IsOddPoly (Chebyshev.T ℝ ((2 * k + 1 : ℕ) : ℤ)) := by
  rcases (QSPREAL.cor10_hyps_cheb (2 * k + 1)).2.1 with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd (by exact_mod_cast h) (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k))
  · exact h

theorem isEvenPoly_cosPoly (τ : ℝ) (R : ℕ) : IsEvenPoly (cosPoly τ R) := by
  intro m hm
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  rw [cosPoly, coeff_add, coeff_C_of_ne_zero hm0, zero_add, coeff_ofNat_mul, finsetSum_coeff,
    Finset.sum_eq_zero, mul_zero]
  intro k _
  rw [coeff_C_mul, isEvenPoly_T k m hm, mul_zero]

theorem isOddPoly_sinPoly (τ : ℝ) (R : ℕ) : IsOddPoly (sinPoly τ R) := by
  intro m hm
  rw [sinPoly, coeff_ofNat_mul, finsetSum_coeff, Finset.sum_eq_zero, mul_zero]
  intro k _
  rw [coeff_C_mul, isOddPoly_T k m hm, mul_zero]

/-- Division by `1 + ε`. -/
theorem rescale {u p ε : ℝ} (hu : |u| ≤ 1) (hε : 0 < ε) (h : |u - p| ≤ ε) :
    |(1 + ε)⁻¹ * p| ≤ 1 ∧ |u - (1 + ε)⁻¹ * p| ≤ 2 * ε := by
  have h1 : 0 < 1 + ε := by linarith
  have hc0 : 0 < (1 + ε)⁻¹ := inv_pos.mpr h1
  have hc1 : (1 + ε)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hc : (1 + ε)⁻¹ * (1 + ε) = 1 := inv_mul_cancel₀ h1.ne'
  rw [abs_le] at hu h
  constructor
  · rw [abs_mul, abs_of_pos hc0]
    have hp : |p| ≤ 1 + ε := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
    calc (1 + ε)⁻¹ * |p| ≤ (1 + ε)⁻¹ * (1 + ε) := mul_le_mul_of_nonneg_left hp hc0.le
      _ = 1 := hc
  · have e : u - (1 + ε)⁻¹ * p = (1 + ε)⁻¹ * ((u - p) + ε * u) := by
      linear_combination (-u) * hc
    have h2 : |(u - p) + ε * u| ≤ 2 * ε :=
      abs_le.mpr ⟨by nlinarith [h.1, hu.1], by nlinarith [h.2, hu.2]⟩
    rw [e, abs_mul, abs_of_pos hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans h2

/-- **The polynomials of Theorem 58**: the truncations of Lemma 57 divided by `1 + ε`. -/
theorem exists_polys {τ : ℝ} (hτ : τ ≠ 0) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / exp 1) :
    ∃ Pc Ps : ℝ[X], Pc.natDegree ≤ 2 * R57 τ ε ∧ Ps.natDegree ≤ 2 * R57 τ ε + 1 ∧
      IsEvenPoly Pc ∧ IsOddPoly Ps ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Pc.eval x| ≤ 1 ∧ |Ps.eval x| ≤ 1 ∧
        |cos (τ * x) - Pc.eval x| ≤ 2 * ε ∧ |sin (τ * x) - Ps.eval x| ≤ 2 * ε := by
  obtain ⟨-, -, -, -, -, -, -, h57, -, -⟩ := JACOBIANGER.statement
  obtain ⟨d1, d2, hb⟩ := h57 τ hτ ε h0 h1
  refine ⟨C (1 + ε)⁻¹ * cosPoly τ (R57 τ ε), C (1 + ε)⁻¹ * sinPoly τ (R57 τ ε),
    (natDegree_C_mul_le _ _).trans d1, (natDegree_C_mul_le _ _).trans d2, fun m hm => ?_,
    fun m hm => ?_, fun x hx => ?_⟩
  · rw [coeff_C_mul, isEvenPoly_cosPoly _ _ m hm, mul_zero]
  · rw [coeff_C_mul, isOddPoly_sinPoly _ _ m hm, mul_zero]
  · obtain ⟨b1, b2⟩ := hb x hx
    obtain ⟨c1, c2⟩ := rescale (abs_cos_le_one _) h0 b1
    obtain ⟨s1, s2⟩ := rescale (abs_sin_le_one _) h0 b2
    rw [eval_C_mul, eval_C_mul]
    exact ⟨c1, s1, c2, s2⟩

/-! ### The number of steps -/

/-- With `δ < 1/2`, `log(1/ε') ≤ 7 log(1/δ)` for `ε' = (5/4)(δ²/24)`. -/
theorem log_inv_le {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    log (1 / (5 / 4 * (δ ^ 2 / 24))) ≤ 7 * log (1 / δ) := by
  have hD : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ h0]
    linarith
  have h2 : (32 : ℝ) ≤ (1 / δ) ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ (1 / δ) ^ 5 := pow_le_pow_left₀ (by norm_num) hD 5
  have h3 : 1 / (5 / 4 * (δ ^ 2 / 24)) = 96 / 5 * (1 / δ) ^ 2 := by
    field_simp
    norm_num
  have h4 : 0 < (1 / δ) ^ 2 := by positivity
  rw [show (7 : ℝ) * log (1 / δ) = log ((1 / δ) ^ 7) by rw [log_pow]; norm_num]
  refine log_le_log (by positivity) ?_
  rw [h3, show (1 / δ) ^ 7 = (1 / δ) ^ 5 * (1 / δ) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (by linarith) h4.le

/-- **The two query bounds of Lemma 3** for `Q = 3N`, `N = 2 max(R, 1) + 1`, where `R` is the truncation
index of Lemma 57 for the time `τ` and the error `δ²/24`. -/
theorem queries_le {τ δ : ℝ} (hτ : τ ≠ 0) (h0 : 0 < δ) (h1 : δ < 1 / 2) :
    ((3 * (2 * max (R57 τ (δ ^ 2 / 24)) 1 + 1) : ℕ) : ℝ) ≤ 40 * (|τ| + log (1 / δ)) ∧
      (exp 1 * |τ| / 2 < 1 → ((3 * (2 * max (R57 τ (δ ^ 2 / 24)) 1 + 1) : ℕ) : ℝ) ≤
        40 * (1 + log (1 / δ) / log (1 / (exp 1 * |τ| / 2)))) := by
  obtain ⟨-, -, -, -, -, -, h52, -, h59, -⟩ := JACOBIANGER.statement
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = exp 1 * |τ| / 2 := ⟨_, rfl⟩
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = 5 / 4 * (δ ^ 2 / 24) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = log (1 / δ) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = R57 τ (δ ^ 2 / 24) := ⟨_, rfl⟩
  have hlog := log_inv_le h0 h1
  rw [← hε', ← hL] at hlog
  rw [← hθ, ← hL, ← hR]
  have hτ' : 0 < |τ| := abs_pos.mpr hτ
  have hθ0 : 0 < θ := by
    rw [hθ]
    positivity
  have hε0 : 0 < ε' := by
    rw [hε']
    positivity
  have hε1 : ε' < 1 := by
    rw [hε']
    nlinarith
  have hL2 : 3 / 5 ≤ L := by
    have h2 : log 2 ≤ L := by
      rw [hL]
      refine log_le_log (by norm_num) ?_
      rw [le_div_iff₀ h0]
      linarith
    linarith [log_two_gt_d9]
  -- `N ≤ r + 3`
  have hr0 : θ < r θ ε' := (h52 _ _ hθ0 hε0 hε1).2.1.1
  have hRr : (R : ℝ) ≤ r θ ε' / 2 := by
    rw [hR, R57, hθ, hε']
    rw [hθ, hε'] at hr0
    exact Nat.floor_le (by rw [hθ] at hθ0; linarith)
  have hmax : ((max R 1 : ℕ) : ℝ) ≤ R + 1 := by exact_mod_cast max_le (by omega) (by omega)
  have hQ : ((3 * (2 * max R 1 + 1) : ℕ) : ℝ) ≤ 3 * r θ ε' + 9 := by
    push_cast at hmax ⊢
    linarith
  constructor
  · have h2 := h59.2.2.2 θ ε' 1 hθ0 hε0 hε1 one_pos
    rw [div_one] at h2
    have h3 : exp 1 * θ ≤ 4 * |τ| := by
      have he := exp_one_lt_d9
      have he0 := exp_pos 1
      have he2 : exp 1 * exp 1 ≤ 8 := by nlinarith
      rw [hθ, show exp 1 * (exp 1 * |τ| / 2) = exp 1 * exp 1 * (|τ| / 2) by ring]
      nlinarith
    linarith
  · intro hθ1
    have hq : 0 < log (1 / θ) := log_pos ((one_lt_div hθ0).mpr hθ1)
    have h2 := h59.2.2.2 θ ε' (log (1 / θ)) hθ0 hε0 hε1 hq
    rw [exp_log (by positivity), one_div_mul_cancel hθ0.ne'] at h2
    have h3 : log (1 / ε') / log (1 / θ) ≤ 7 * (L / log (1 / θ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog hq.le
    have h4 : 0 ≤ L / log (1 / θ) := div_nonneg (by linarith) hq.le
    linarith

end

end QAlgLib.LIUQSVTSIM
