import QCertBench.MPFSIM.Statement

/-!
# MPFSIM: Taylor's theorem with the remainder constant `1/(N+1)!`

For a smooth `f : ℝ → E` and `‖f^{(N+1)}(y)‖ ≤ M` for `|y| ≤ |x|`:
`‖f(x) − ∑_{n ≤ N} f^{(n)}(0)xⁿ/n!‖ ≤ M|x|^{N+1}/(N+1)!` (`norm_taylorRem_le`). The proof moves the
center: `y ↦ T_N f(y)(x)` has derivative `((x − y)^N/N!) f^{(N+1)}(y)` (Mathlib's
`hasDerivWithinAt_taylorWithinEval`), and the boundary form of the mean value theorem against
`B(y) = M(x^{N+1} − (x − y)^{N+1})/(N+1)!` gives the bound for `x ≥ 0`; `f(−·)` gives `x ≤ 0`.
(Mathlib's `taylor_mean_remainder_bound` has `N!` instead of `(N+1)!`.)
-/

namespace QCertBench.MPFSIM

open Set
open scoped Nat ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the Taylor polynomial in its center. -/
lemma hasDerivAt_taylorCenter {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => taylorWithinEval f n univ t x)
      (((n ! : ℝ)⁻¹ * (x - y) ^ n) • iteratedDeriv (n + 1) f y) y := by
  have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin n f univ) univ y := by
    rw [iteratedDerivWithin_univ]
    exact ((contDiff_infty.1 hf (n + 1)).differentiable_iteratedDeriv n
      (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt.differentiableWithinAt
  have h := hasDerivWithinAt_taylorWithinEval (f := f) (x := x) (y := y) (n := n) (s := univ)
    (s' := univ) uniqueDiffOn_univ Filter.univ_mem (mem_univ y) subset_rfl
    (contDiff_infty.1 hf n).contDiffOn hd
  rw [iteratedDerivWithin_univ] at h
  exact hasDerivWithinAt_univ.1 h

/-- Taylor's theorem with the constant `1/(N+1)!`, for `x ≥ 0`. -/
lemma norm_taylorRem_le_of_nonneg {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) {x M : ℝ}
    (hx : 0 ≤ x) (hM : ∀ y ∈ Icc 0 x, ‖iteratedDeriv (n + 1) f y‖ ≤ M) :
    ‖f x - taylorWithinEval f n univ 0 x‖ ≤ M * x ^ (n + 1) / (n + 1)! := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hx⟩)
  set ψ : ℝ → E := fun t => taylorWithinEval f n univ t x - taylorWithinEval f n univ 0 x
  set ψ' : ℝ → E := fun y => ((n ! : ℝ)⁻¹ * (x - y) ^ n) • iteratedDeriv (n + 1) f y
  have hψ : ∀ y, HasDerivAt ψ (ψ' y) y := fun y =>
    (hasDerivAt_taylorCenter hf n x y).sub_const _
  set B : ℝ → ℝ := fun y => M * (x ^ (n + 1) - (x - y) ^ (n + 1)) / (n + 1)!
  set B' : ℝ → ℝ := fun y => M * (x - y) ^ n / (n ! : ℝ)
  have hB : ∀ y, HasDerivAt B (B' y) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (x - y) ^ (n + 1))
        ((n + 1 : ℕ) * (x - y) ^ n * (-1)) y := by
      have hc : HasDerivAt (fun y : ℝ => x - y) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub x
      have := (hasDerivAt_pow (n + 1) (x - y)).comp y hc
      simpa [Function.comp_def] using this
    have h2 := ((h1.const_sub (x ^ (n + 1))).const_mul M).div_const ((n + 1)! : ℝ)
    convert h2 using 1
    simp only [B']
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := ψ) (f' := ψ') (a := 0)
    (b := x) (fun y _ => (hψ y).continuousAt.continuousWithinAt)
    (fun y _ => (hψ y).hasDerivWithinAt) (B := B) (B' := B') (by simp [ψ, B]) hB
    (fun y hy => by
      simp only [ψ', B', norm_smul, norm_mul, norm_inv, norm_pow, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 hy.2.le), Nat.abs_cast]
      rw [div_eq_mul_inv, mul_comm M]
      have := hM y ⟨hy.1, hy.2.le⟩
      have h0 : 0 ≤ (n ! : ℝ)⁻¹ * (x - y) ^ n := by
        have : 0 ≤ x - y := sub_nonneg.2 hy.2.le
        positivity
      calc (n ! : ℝ)⁻¹ * (x - y) ^ n * ‖iteratedDeriv (n + 1) f y‖
          ≤ (n ! : ℝ)⁻¹ * (x - y) ^ n * M := mul_le_mul_of_nonneg_left this h0
        _ = (x - y) ^ n * M * (n ! : ℝ)⁻¹ := by ring)
    (right_mem_Icc.2 hx)
  simp only [ψ, B, taylorWithinEval_self, sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero]
    at key
  exact key

/-- **Taylor's theorem with the constant `1/(N+1)!`**, on both sides of `0`. -/
lemma norm_taylorRem_le {f : ℝ → E} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x M : ℝ)
    (hM : ∀ y, |y| ≤ |x| → ‖iteratedDeriv (n + 1) f y‖ ≤ M) :
    ‖f x - taylorWithinEval f n univ 0 x‖ ≤ M * |x| ^ (n + 1) / (n + 1)! := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact norm_taylorRem_le_of_nonneg hf n hx fun y hy =>
      hM y (by rw [abs_of_nonneg hy.1, abs_of_nonneg hx]; exact hy.2)
  · set g : ℝ → E := fun s => f (-s) with hgdef
    have hg : ContDiff ℝ ∞ g := hf.comp contDiff_neg
    have hT : taylorWithinEval g n univ 0 (-x) = taylorWithinEval f n univ 0 x := by
      simp only [taylor_within_apply, iteratedDerivWithin_univ, sub_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgdef, iteratedDeriv_comp_neg, neg_zero, smul_smul]
      congr 1
      rw [mul_assoc, ← mul_pow, neg_mul_neg, mul_one]
    have h := norm_taylorRem_le_of_nonneg hg n (neg_nonneg.2 hx) (M := M) fun y hy => by
      rw [hgdef, iteratedDeriv_comp_neg, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul]
      exact hM (-y) (by rw [abs_neg, abs_of_nonneg hy.1, abs_of_nonpos hx]; exact hy.2)
    rw [hT] at h
    simp only [hgdef, neg_neg] at h
    rwa [abs_of_nonpos hx]

/-- The Taylor polynomial of a function whose derivatives of orders `≤ N` vanish at `0` is `0`. -/
lemma taylorWithinEval_eq_zero {f : ℝ → E} {N : ℕ}
    (h0 : ∀ n ≤ N, iteratedDeriv n f 0 = 0) (x : ℝ) : taylorWithinEval f N univ 0 x = 0 := by
  simp only [taylor_within_apply, iteratedDerivWithin_univ]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [h0 k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), smul_zero]

end QCertBench.MPFSIM
