import QCertBench.APPROXTAYLOR.Series
import QCertBench.JACOBIANGER.Main

/-!
# APPROXTAYLOR: bounded polynomials for `e^{itx}`

The step of Corollary 66's proof that replaces each Fourier term `e^{itx}` by a polynomial from `GSLW`
Lemma 57 (`JACOBIANGER.Lemma57`): `cos(tx) ≈ C(x)`, `sin(tx) ≈ S(x)` within `ε₂` on `[−1, 1]`, so
`C + iS` is within `2ε₂` of `e^{itx}` and bounded by `1 + 2ε₂`; "using a tiny rescaling", `(C + iS)/(1 + 2ε₂)`
is bounded by `1` and within `4ε₂`. Its degree is at most `2R + 1 ≤ r(e|t|/2, 5ε₂/4) + 1`, and Lemma 59
(`r(t, ε) < e t + ln(1/ε)` at `q = 1`) bounds it, as the proof says. At `t = 0` the polynomial is `1`.
-/

namespace QCertBench.APPROXTAYLOR

open Polynomial QCertBench.JACOBIANGER

noncomputable section

theorem eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map Complex.ofRealHom).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply _ _

/-- A polynomial bounded by `1` on `[−1, 1]` and within `4ε₂` of `e^{itx}` there, of degree at most
`e (e|t|/2) + ln(1/(5ε₂/4)) + 1`. -/
theorem exists_expPoly (t ε₂ : ℝ) (hε₀ : 0 < ε₂) (hε₁ : ε₂ < 1 / Real.exp 1) :
    ∃ E : ℂ[X],
      (E.natDegree : ℝ) ≤ Real.exp 1 * (Real.exp 1 * |t| / 2) + Real.log (1 / (5 / 4 * ε₂)) + 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖E.eval (x : ℂ)‖ ≤ 1 ∧
        ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - E.eval (x : ℂ)‖ ≤ 4 * ε₂ := by
  have he : 2 < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hε54 : 5 / 4 * ε₂ < 1 := by
    have : ε₂ < 1 / 2 := hε₁.trans (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith)
    linarith
  have hlog : 0 < Real.log (1 / (5 / 4 * ε₂)) :=
    Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  by_cases ht : t = 0
  · refine ⟨1, ?_, fun x _ => ?_⟩
    · rw [natDegree_one, Nat.cast_zero]
      have : 0 ≤ Real.exp 1 * (Real.exp 1 * |t| / 2) := by positivity
      linarith
    · subst ht
      simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, eval_one, norm_one, sub_self,
        norm_zero, le_refl, true_and]
      positivity
  obtain ⟨-, -, -, -, -, -, h52, h57, h59, -⟩ := JACOBIANGER.statement
  set R := R57 t ε₂ with hR
  obtain ⟨hdc, hds, happ⟩ := h57 t ht ε₂ hε₀ hε₁
  set Cp := cosPoly t R
  set Sp := sinPoly t R
  set k : ℝ := 1 + 2 * ε₂ with hk
  have hk0 : 0 < k := by positivity
  refine ⟨C ((k : ℂ)⁻¹) * (Cp.map Complex.ofRealHom + C Complex.I * Sp.map Complex.ofRealHom), ?_,
    fun x hx => ?_⟩
  · -- the degree
    have hdeg : (C ((k : ℂ)⁻¹) * (Cp.map Complex.ofRealHom + C Complex.I * Sp.map Complex.ofRealHom)).natDegree
        ≤ 2 * R + 1 := by
      refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ ?_))
      · exact natDegree_map_le.trans (hdc.trans (Nat.le_succ _))
      · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hds)
    have ht' : 0 < Real.exp 1 * |t| / 2 := by positivity
    have hε' : 0 < 5 / 4 * ε₂ := by positivity
    have hr := (h52 _ _ ht' hε' hε54).2.1.1
    have hrb := h59.2.2.2 _ _ 1 ht' hε' hε54 one_pos
    rw [div_one] at hrb
    have hR2 : (2 * R : ℝ) ≤ r (Real.exp 1 * |t| / 2) (5 / 4 * ε₂) := by
      have := Nat.floor_le (a := r (Real.exp 1 * |t| / 2) (5 / 4 * ε₂) / 2) (by linarith)
      rw [hR, R57]
      linarith
    calc ((C ((k : ℂ)⁻¹) * (Cp.map Complex.ofRealHom + C Complex.I * Sp.map Complex.ofRealHom)).natDegree : ℝ)
        ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast hdeg
      _ = 2 * R + 1 := by push_cast; ring
      _ ≤ Real.exp 1 * (Real.exp 1 * |t| / 2) + Real.log (1 / (5 / 4 * ε₂)) + 1 := by linarith
  · -- the bounds at `x`
    obtain ⟨hc, hs⟩ := happ x hx
    set c := Cp.eval x
    set s := Sp.eval x
    have hval : (C ((k : ℂ)⁻¹) * (Cp.map Complex.ofRealHom + C Complex.I * Sp.map Complex.ofRealHom)).eval (x : ℂ)
        = (k : ℂ)⁻¹ * ((c : ℂ) + Complex.I * (s : ℂ)) := by
      rw [eval_mul, eval_C, eval_add, eval_mul, eval_C, eval_map_ofReal, eval_map_ofReal]
    rw [hval]
    set v : ℂ := (c : ℂ) + Complex.I * (s : ℂ)
    have hexp : Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)
        = ((Real.cos (t * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * x) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      ring
    have hev : ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - v‖ ≤ 2 * ε₂ := by
      rw [hexp]
      have : ((Real.cos (t * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * x) : ℝ) : ℂ) - v
          = ((Real.cos (t * x) - c : ℝ) : ℂ) + Complex.I * ((Real.sin (t * x) - s : ℝ) : ℂ) := by
        simp only [v]
        push_cast
        ring
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      linarith
    have hn1 : ‖Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hv : ‖v‖ ≤ k := by
      have := norm_sub_le_norm_sub_add_norm_sub v (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I)) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at this
      rw [hk]
      linarith
    have hkn : ‖(k : ℂ)⁻¹‖ = k⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hk0.le]
    constructor
    · rw [norm_mul, hkn]
      calc k⁻¹ * ‖v‖ ≤ k⁻¹ * k := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hk0.le)
        _ = 1 := inv_mul_cancel₀ hk0.ne'
    · have hsplit : Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - (k : ℂ)⁻¹ * v
          = (Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) - v) + ((2 * ε₂ / k : ℝ) : ℂ) * v := by
        have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
        have hkne : k ≠ 0 := hk0.ne'
        have hr : 2 * ε₂ / k = 1 - k⁻¹ := by
          rw [div_eq_iff hkne, sub_mul, inv_mul_cancel₀ hkne, hk]
          ring
        have : ((2 * ε₂ / k : ℝ) : ℂ) = 1 - (k : ℂ)⁻¹ := by
          rw [hr]
          push_cast
          ring
        rw [this]
        ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have : 2 * ε₂ / k * ‖v‖ ≤ 2 * ε₂ := by
        calc 2 * ε₂ / k * ‖v‖ ≤ 2 * ε₂ / k * k := mul_le_mul_of_nonneg_left hv (by positivity)
          _ = 2 * ε₂ := div_mul_cancel₀ _ hk0.ne'
      linarith

end

end QCertBench.APPROXTAYLOR
