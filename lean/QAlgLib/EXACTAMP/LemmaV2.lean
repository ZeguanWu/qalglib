import QAlgLib.EXACTAMP.Response
import QAlgLib.EXACTAMP.Amplify
import QAlgLib.EXACTAMP.Markov

/-!
# EXACTAMP: the bound (87) and Lemma V.2

YZZ26 p. 7. The real Markov inequality (`Markov.lean`) bounds the derivative of the complex response
polynomial by `Q²` on `[−1, 1]` (`norm_derivative_le`), and (87) follows (`norm_eval_sub_le`).
Lemma V.2 then takes `Q` and `P` from Lemma V.1, the angles `Φ` from GSLW Corollary 8 (item
`QSPREAL`), and the estimates of `Amplify.lean`.
-/

namespace QAlgLib.EXACTAMP

open Polynomial
open QAlgLib.QSPCHAR (IsRePart isRePart_eval)
open ContinuousLinearMap (adjoint)

noncomputable section

universe u

/-! ### The bound (87) -/

/-- Every complex polynomial has a real part `ℜ[P]`, of at most the same degree. -/
theorem exists_isRePart (P : ℂ[X]) : ∃ q : ℝ[X], IsRePart q P ∧ q.natDegree ≤ P.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff i).re * X ^ i, fun n => ?_, ?_⟩
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using h), Complex.zero_re]
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem isRePart_derivative {q : ℝ[X]} {P : ℂ[X]} (h : IsRePart q P) :
    IsRePart (derivative q) (derivative P) := fun n => by
  have h1 : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [coeff_derivative, coeff_derivative, h (n + 1), h1, Complex.re_mul_ofReal]

/-- **The bound `|P'(x)| ≤ Q²` on `[−1, 1]`**, YZZ26 p. 7: the real Markov inequality for
`q_x(t) = Re(e^{−iθ_x}P(t))` with `θ_x = arg P'(x)`. -/
theorem norm_derivative_le {Q : ℕ} {P : ℂ[X]} (hdeg : P.natDegree ≤ Q)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖(derivative P).eval (x : ℂ)‖ ≤ (Q : ℝ) ^ 2 := by
  obtain ⟨z, hz, hzx⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧
      z * (derivative P).eval (x : ℂ) = (‖(derivative P).eval (x : ℂ)‖ : ℂ) := by
    generalize (derivative P).eval (x : ℂ) = w
    refine ⟨Complex.exp (((-Complex.arg w : ℝ) : ℂ) * Complex.I),
      Complex.norm_exp_ofReal_mul_I _, ?_⟩
    nth_rw 2 [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel,
      Complex.exp_zero, mul_one]
  obtain ⟨q, hq, hqdeg⟩ := exists_isRePart (C z * P)
  have h1 := markov Q q (hqdeg.trans ((natDegree_C_mul_le z P).trans hdeg)) (fun t ht => by
    rw [isRePart_eval hq, eval_mul, eval_C]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hz, one_mul]
    exact hb t ht) x hx
  rwa [isRePart_eval (isRePart_derivative hq), derivative_C_mul, eval_mul, eval_C, hzx,
    Complex.ofReal_re, abs_norm] at h1

/-- **YZZ26 (87)**, with the mean value inequality for the integral. -/
theorem norm_eval_sub_le {Q : ℕ} {P : ℂ[X]} (hdeg : P.natDegree ≤ Q)
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1) {s c : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hc : c ∈ Set.Icc (-1 : ℝ) 1) :
    ‖P.eval (s : ℂ) - P.eval (c : ℂ)‖ ≤ (Q : ℝ) ^ 2 * |s - c| := by
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => P.eval (t : ℂ)) (f' := fun t : ℝ => (derivative P).eval (t : ℂ))
    (C := (Q : ℝ) ^ 2) (fun t _ => (P.hasDerivAt (t : ℂ)).comp_ofReal.hasDerivWithinAt)
    (fun t ht => norm_derivative_le hdeg hb ht) hc hs
  rwa [Real.norm_eq_abs] at h

/-! ### Lemma V.2 -/

/-- **YZZ26 Lemma V.2.** -/
theorem lemmaV2 : LemmaV2.{u} := by
  intro c h0 h1
  obtain ⟨Q, P, hR⟩ := lemmaV1 c h0 h1
  have hodd := hR.1
  have hReq := hR.2.2.2.1
  obtain ⟨Φ, hA⟩ := QSPREAL.corollary8 Q hodd.pos P hReq
  refine ⟨Q, P, Φ, hR, hA, isAlternating_ampWord Φ, length_calls_ampWord Φ hodd,
    length_angles_ampWord Φ hodd, ?_⟩
  intro H K _ _ _ _ _ _ W J V δ hW hJ hV hδ _
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have h87 : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖P.eval (s : ℂ) - 1‖ ≤ (Q : ℝ) ^ 2 * |s - c| :=
    fun s hs => by
      rw [← hR.2.2.2.2]
      exact norm_eval_sub_le hReq.1.le hReq.2.2.1 ⟨by linarith [hs.1], hs.2⟩ ⟨by linarith, h1⟩
  have hU := ampOp_mem_unitary Φ hW hJ
  have h78 := norm_amp_sub_le hW hJ hV hodd hA h0 hR.2.1 h87 hδ
  have h94 := norm_comp_sub_le hU hJ hV
  refine ⟨hU, h78, h94, fun κ hκ => h94.trans ?_, fun h => ?_⟩
  · -- `e ≤ 3s²` and `s ≤ √κ` for `s = Q√δ`
    generalize ‖adjoint J ∘L ampOp W J Φ ∘L J - V‖ = e at h78
    have hs : ((Q : ℝ) * √δ) ^ 2 = (Q : ℝ) ^ 2 * δ := by rw [mul_pow, Real.sq_sqrt hδ0]
    have hs0 : 0 ≤ (Q : ℝ) * √δ := by positivity
    rw [← hs] at hκ
    have h78' : e ≤ 3 * ((Q : ℝ) * √δ) ^ 2 := by rw [hs]; linarith
    generalize (Q : ℝ) * √δ = s at hκ h78' hs0
    have h2 : √(2 * e) ≤ √6 * s := by
      calc √(2 * e) ≤ √(6 * s ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = √6 * s := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hs0]
    have h3 := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le hκ) hs0
    rw [add_mul]
    refine add_le_add ?_ h2
    rw [mul_assoc]
    exact h78'.trans (by rw [sq]; linarith)
  · have he : ‖adjoint J ∘L ampOp W J Φ ∘L J - V‖ = 0 :=
      le_antisymm (by rw [h, mul_zero] at h78; exact h78) (norm_nonneg _)
    rw [he, mul_zero, Real.sqrt_zero, add_zero] at h94
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h94)

end

end QAlgLib.EXACTAMP
