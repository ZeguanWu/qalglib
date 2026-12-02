import QCertBench.CHEBTRUNC.Interp

/-!
# CHEBTRUNC — sanity checks (not part of the proof)

* `chebCoeff_chebT`: the coefficient formula gives `a_k(T_m) = δ_{km}`, so `chebCoeff` is normalized
  as the source's Chebyshev coefficients (Mathlib's orthogonality of `T_k` for `measureT`).
* `nonvacuous_id`: for every `ρ > 1` the hypotheses of Theorems 8.1–8.2 hold together, for
  `f(z) = z` and `M = (ρ + ρ⁻¹)/2`.
* `exists_chebInterp`: for every `n` (Theorem 8.2 uses `n ≥ 1`) and every `f`, a Chebyshev
  interpolant of degree at most `n` exists (Lagrange), so the interpolant clause of Theorem 8.2 is not vacuous.
* `chebCoeff_one_id`: for `f(z) = z`, `a_1 = 1`; Theorem 8.1 then reads `1 ≤ 1 + ρ⁻²`.
-/

namespace QCertBench.CHEBTRUNC

open Complex Polynomial Polynomial.Chebyshev Finset MeasureTheory

local notation "π" => Real.pi

/-- The Chebyshev coefficients of `T_m` are `δ_{km}`. -/
theorem chebCoeff_chebT (m k : ℕ) : chebCoeff (chebT m) k = if k = m then 1 else 0 := by
  have hπ := Real.pi_pos
  have e : ∀ x : ℝ, chebT m x * chebT k x / ((√(1 - x ^ 2) : ℝ) : ℂ)
      = (((T ℝ m).eval x * (T ℝ k).eval x * √(1 - x ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro x; simp [chebT, Real.sqrt_inv, div_eq_mul_inv]
  rw [chebCoeff]
  simp_rw [e]
  rw [intervalIntegral.integral_ofReal, ← integral_measureT]
  by_cases hkm : k = m
  · subst hkm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [↓reduceIte, Nat.cast_zero, integral_eval_T_real_mul_self_measureT_zero]
      push_cast; field_simp
    · simp only [hk.ne', ↓reduceIte, integral_T_real_mul_self_measureT_of_ne_zero hk.ne']
      push_cast; field_simp
  · simp only [hkm, ↓reduceIte, integral_eval_T_real_mul_eval_T_real_measureT_of_ne (Ne.symm hkm)]
    simp

/-- For every `ρ > 1`, `f(z) = z` and `M = (ρ + ρ⁻¹)/2` satisfy the hypotheses. -/
theorem nonvacuous_id {ρ : ℝ} (hρ : 1 < ρ) :
    DifferentiableOn ℂ (fun z : ℂ => z) (bernsteinEllipse ρ) ∧
      ∀ z ∈ bernsteinEllipse ρ, ‖z‖ ≤ (ρ + ρ⁻¹) / 2 := by
  refine ⟨differentiableOn_id, fun z hz => ?_⟩
  have ha : 0 < (ρ + ρ⁻¹) / 2 := by linarith [one_lt_semimajor hρ]
  have hb : 0 < (ρ - ρ⁻¹) / 2 := semiminor_pos hρ
  have hba : (ρ - ρ⁻¹) / 2 ≤ (ρ + ρ⁻¹) / 2 := by
    have : 0 < ρ⁻¹ := inv_pos.2 (by linarith); linarith
  set a := (ρ + ρ⁻¹) / 2
  set b := (ρ - ρ⁻¹) / 2
  have hz' : (z.re / a) ^ 2 + (z.im / b) ^ 2 < 1 := hz
  have hre : z.re = a * (z.re / a) := by field_simp
  have him : z.im = b * (z.im / b) := by field_simp
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hb2 : b ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hb.le hba 2
  have h2 : ‖z‖ ^ 2 < a ^ 2 := by
    rw [hn, hre, him, mul_pow, mul_pow]
    have h3 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg (z.im / b))
    have h4 := mul_lt_mul_of_pos_left hz' (pow_pos ha 2)
    nlinarith [h3, h4]
  nlinarith [norm_nonneg z]

/-- For every `n` and every `f`, a polynomial of degree at most `n` matching `f` at the `n + 1` grid
points exists (Theorem 8.2 uses it for `n ≥ 1`). -/
theorem exists_chebInterp (φ : ℝ → ℂ) (n : ℕ) : ∃ p : ℂ[X], IsChebInterp φ n p := by
  set p := Lagrange.interpolate (range (n + 1)) (fun j => (chebPt n j : ℂ)) (fun j => φ (chebPt n j))
  refine ⟨p, ?_, fun j hj => ?_⟩
  · have h := Lagrange.degree_interpolate_lt (fun j => φ (chebPt n j)) (chebPt_injOn n)
    rw [card_range] at h
    by_cases hp0 : p = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    · have := (natDegree_lt_iff_degree_lt hp0).2 (by exact_mod_cast h)
      omega
  · exact Lagrange.eval_interpolate_at_node _ (chebPt_injOn n)
      (mem_range.2 (Nat.lt_succ_of_le hj))

/-- For `f(z) = z`, `a_1 = 1`. -/
theorem chebCoeff_one_id : chebCoeff (fun x : ℝ => ((x : ℝ) : ℂ)) 1 = 1 := by
  have h : (fun x : ℝ => ((x : ℝ) : ℂ)) = chebT 1 := by
    funext x; simp [chebT]
  rw [h, chebCoeff_chebT]; simp

end QCertBench.CHEBTRUNC
