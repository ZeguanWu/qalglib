import QCertBench.CTDTWALK.Spectral

/-!
# CTDTWALK: Childs's isometry and the lazy walk (Chi10 (4)–(6), (24)–(25))

* `T†T = 1` ("these states are orthonormal"): `⟨ψ_j|ψ_j⟩ = ∑_k |H_{jk}| d_k/(‖abs(H)‖ d_j) = 1` by
  `abs(H)|d⟩ = ‖abs(H)‖|d⟩`.
* (5): `⟨ψ_j|S|ψ_k⟩ = r*_{jk} r_{kj} √(d_k/d_j) √(d_j/d_k)/‖abs(H)‖ = H_{jk}/‖abs(H)‖` for a consistent
  choice of roots.
* `‖H‖ ≤ ‖abs(H)‖`: `|(H x)_j| ≤ (abs(H)|x|)_j` entrywise.
* The lazy walk: `T_ε†T_ε = ε T†T + (1 − ε) 1 = 1` and `T_ε†ST_ε = ε T†ST` (the states `|j, N + 1⟩`
  are swapped to `|N + 1, j⟩`, outside the range of `T_ε`).
-/

namespace QCertBench.CTDTWALK

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {d : ι → ℝ} {r : ι → ι → ℂ}

/-! ## Entries -/

lemma row_eq (h : IsInput H d r) (j : ι) : ∑ k, ‖H j k‖ * d k = ‖absMat H‖ * d j := by
  have := congrFun h.2.2.2.1 j
  simp only [mulVec, dotProduct, absMat, of_apply, Pi.smul_apply, smul_eq_mul] at this
  exact_mod_cast this

lemma norm_root_sq (h : IsInput H d r) (j k : ι) : ‖r j k‖ ^ 2 = ‖H j k‖ := by
  rw [← norm_pow, (h.2.2.2.2 j k).1, Complex.norm_conj]

lemma conj_root_mul (h : IsInput H d r) (j k : ι) : conj (r j k) * r k j = H j k := by
  have := congrArg (starRingEnd ℂ) (h.2.2.2.2 j k).2
  simpa [mul_comm] using this

lemma star_real_mul_self (c : ℝ) (z : ℂ) :
    star ((c : ℂ) * z) * ((c : ℂ) * z) = ((c ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  have h := Complex.conj_mul' z
  push_cast
  linear_combination (c : ℂ) ^ 2 * h

lemma star_real_mul (s : ℝ) (z w : ℂ) :
    star ((s : ℂ) * z) * ((s : ℂ) * w) = ((s * s : ℝ) : ℂ) * (star z * w) := by
  rw [star_mul', show star (s : ℂ) = (s : ℂ) from Complex.conj_ofReal s]
  push_cast; ring

omit [Fintype ι] [DecidableEq ι] in
lemma swap_mul_apply {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix (κ × κ) ι ℂ)
    (x : κ × κ) (k : ι) : (swapOp κ * M) x k = M x.swap k := by
  rw [mul_apply, Finset.sum_eq_single x.swap]
  · simp [swapOp]
  · intro y _ hy
    have : x ≠ y.swap := fun h => hy (by rw [h, Prod.swap_swap])
    simp [swapOp, this]
  · simp

lemma isoT_conj_mul_apply (j j' : ι) :
    ((isoT H d r)ᴴ * isoT H d r) j j' =
      ∑ a, ∑ b, star (isoT H d r (a, b) j) * isoT H d r (a, b) j' := by
  rw [mul_apply, Fintype.sum_prod_type]
  rfl

lemma isoT_swap_apply (j k : ι) :
    ((isoT H d r)ᴴ * swapOp ι * isoT H d r) j k =
      ∑ a, ∑ b, star (isoT H d r (a, b) j) * isoT H d r (b, a) k := by
  rw [Matrix.mul_assoc, mul_apply, Fintype.sum_prod_type]
  simp only [swap_mul_apply, conjTranspose_apply, Prod.swap_prod_mk]

/-! ## `T†T = 1` and (5) -/

/-- **"It is straightforward to check that these states are orthonormal"**: `T†T = 1`. -/
theorem isoT_isometry (h : IsInput H d r) : (isoT H d r)ᴴ * isoT H d r = 1 := by
  have hA := h.2.1
  have hd := h.2.2.1
  ext j j'
  rw [isoT_conj_mul_apply, Finset.sum_eq_single j]
  · by_cases hjj : j = j'
    · subst hjj
      rw [one_apply_eq]
      have hterm : ∀ b, star (isoT H d r (j, b) j) * isoT H d r (j, b) j =
          (((‖absMat H‖ * d j)⁻¹ * (‖H j b‖ * d b) : ℝ) : ℂ) := by
        intro b
        have hc : ((Real.sqrt ‖absMat H‖)⁻¹ * Real.sqrt (d b / d j)) ^ 2 =
            (‖absMat H‖ * d j)⁻¹ * d b := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hA.le,
            Real.sq_sqrt (div_nonneg (hd b).le (hd j).le)]
          have := (hd j).ne'
          field_simp
        simp only [isoT, of_apply, ite_true]
        rw [star_real_mul_self, hc, norm_root_sq h]
        congr 1
        ring
      rw [Finset.sum_congr rfl fun b _ => hterm b, ← Complex.ofReal_sum, ← Finset.mul_sum,
        row_eq h j, inv_mul_cancel₀ (mul_pos hA (hd j)).ne', Complex.ofReal_one]
    · rw [one_apply_ne hjj]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [isoT, hjj]
  · intro a _ ha
    simp [isoT, ha]
  · simp

/-- **Chi10 (5)**: `T†ST = H/‖abs(H)‖`. -/
theorem isoT_swap (h : IsInput H d r) : (isoT H d r)ᴴ * swapOp ι * isoT H d r = hNorm H := by
  have hA := h.2.1
  have hd := h.2.2.1
  ext j k
  rw [isoT_swap_apply, Finset.sum_eq_single j, Finset.sum_eq_single k]
  · simp only [isoT, of_apply, ite_true, hNorm, Matrix.smul_apply, smul_eq_mul]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hc : ((Real.sqrt ‖absMat H‖)⁻¹ * Real.sqrt (d k / d j)) *
        ((Real.sqrt ‖absMat H‖)⁻¹ * Real.sqrt (d j / d k)) = (‖absMat H‖)⁻¹ := by
      rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt hA.le,
        ← Real.sqrt_mul (div_nonneg (hd k).le (hd j).le)]
      rw [show d k / d j * (d j / d k) = 1 by
        have := (hd j).ne'; have := (hd k).ne'; field_simp, Real.sqrt_one, mul_one]
    rw [show ∀ (a b : ℝ) (z w : ℂ), (a : ℂ) * z * ((b : ℂ) * w) = ((a * b : ℝ) : ℂ) * (z * w) by
      intro a b z w; push_cast; ring, hc, conj_root_mul h]
    push_cast; ring
  · intro b _ hb
    simp [isoT, hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [isoT, ha]
  · simp

/-! ## `‖H‖ ≤ ‖abs(H)‖` -/

lemma toEuclideanCLM_apply' (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) (j : ι) :
    (toEuclideanCLM (𝕜 := ℂ) A v) j = ∑ k, A j k * v k := by
  rw [show v = WithLp.toLp 2 (WithLp.ofLp v) from rfl, Matrix.toEuclideanCLM_toLp]
  rfl

/-- **"`‖abs(H)‖ ≥ ‖H‖`, as can easily be proved using the triangle inequality"**. -/
theorem norm_le_absMat (H : Matrix ι ι ℂ) : ‖H‖ ≤ ‖absMat H‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM H]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  set y : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun k => ((‖x k‖ : ℝ) : ℂ)) with hy_def
  have hy : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [hy_def]
  have h1 : ‖toEuclideanCLM (𝕜 := ℂ) H x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (absMat H) y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [toEuclideanCLM_apply', toEuclideanCLM_apply']
    have hsum : ∑ k, absMat H j k * y k = ((∑ k, ‖H j k‖ * ‖x k‖ : ℝ) : ℂ) := by
      simp [absMat, hy_def]
    rw [hsum, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => by positivity)]
    calc ‖∑ k, H j k * x k‖ ≤ ∑ k, ‖H j k * x k‖ := norm_sum_le _ _
      _ = ∑ k, ‖H j k‖ * ‖x k‖ := by simp
  calc ‖toEuclideanCLM (𝕜 := ℂ) H x‖ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (absMat H) y‖ := h1
    _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) (absMat H)‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖absMat H‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, hy]

lemma hNorm_isHermitian (h : IsInput H d r) : (hNorm H).IsHermitian := by
  show (hNorm H)ᴴ = hNorm H
  rw [hNorm, conjTranspose_smul, h.1.eq, star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma norm_hNorm (h : IsInput H d r) : ‖hNorm H‖ = hRatio H := by
  rw [hNorm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.2.1, hRatio]
  ring

lemma hRatio_le_one (h : IsInput H d r) : hRatio H ≤ 1 := by
  rw [hRatio, div_le_one h.2.1]
  exact norm_le_absMat H

lemma hRatio_nonneg (H : Matrix ι ι ℂ) : 0 ≤ hRatio H :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-! ## The lazy walk -/

lemma lazyT_some_some (ε : ℝ) (a b j : ι) :
    lazyT H d r ε (some a, some b) j = ((Real.sqrt ε : ℝ) : ℂ) * isoT H d r (a, b) j := rfl

lemma lazyT_some_none (ε : ℝ) (a j : ι) :
    lazyT H d r ε (some a, none) j = if a = j then ((Real.sqrt (1 - ε) : ℝ) : ℂ) else 0 := rfl

lemma lazyT_none (ε : ℝ) (o : Option ι) (j : ι) : lazyT H d r ε (none, o) j = 0 := by
  cases o <;> rfl

/-- **Chi10 (24)–(25)**: `T_ε` is an isometry. -/
theorem lazyT_isometry (h : IsInput H d r) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (lazyT H d r ε)ᴴ * lazyT H d r ε = 1 := by
  have hT := isoT_isometry h
  ext j j'
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [conjTranspose_apply, lazyT_none, star_zero, zero_mul, Finset.sum_const_zero,
    zero_add, Fintype.sum_option, lazyT_some_none, lazyT_some_some, Finset.sum_add_distrib]
  have h2 : ∑ a, ∑ b, star (((Real.sqrt ε : ℝ) : ℂ) * isoT H d r (a, b) j) *
      (((Real.sqrt ε : ℝ) : ℂ) * isoT H d r (a, b) j') =
      (ε : ℂ) * ((isoT H d r)ᴴ * isoT H d r) j j' := by
    rw [isoT_conj_mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_real_mul, Real.mul_self_sqrt hε0]
  rw [h2, hT]
  by_cases hjj : j = j'
  · subst hjj
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, one_apply_eq, mul_one]
      rw [show star ((Real.sqrt (1 - ε) : ℝ) : ℂ) = ((Real.sqrt (1 - ε) : ℝ) : ℂ) from
        Complex.conj_ofReal _, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      push_cast; ring
    · intro a _ ha
      simp [ha]
    · simp
  · rw [one_apply_ne hjj, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : a = j
    · subst ha; simp [hjj]
    · simp [ha]

/-- **Chi10 (25)**: `T_ε†ST_ε = εH/‖abs(H)‖`. -/
theorem lazyT_swap (h : IsInput H d r) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (lazyT H d r ε)ᴴ * swapOp (Option ι) * lazyT H d r ε = (ε : ℂ) • hNorm H := by
  have hS := isoT_swap h
  ext j k
  rw [Matrix.mul_assoc, mul_apply, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [swap_mul_apply, conjTranspose_apply, Prod.swap_prod_mk, lazyT_none, star_zero,
    zero_mul, Finset.sum_const_zero, zero_add, Fintype.sum_option, lazyT_some_none,
    lazyT_some_some, mul_zero]
  rw [Matrix.smul_apply, ← hS, isoT_swap_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_real_mul, Real.mul_self_sqrt hε0]

end

end QCertBench.CTDTWALK
