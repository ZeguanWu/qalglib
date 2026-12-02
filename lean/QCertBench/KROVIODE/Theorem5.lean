import QCertBench.KROVIODE.System

/-!
# KROVIODE: Kro22 Theorem 5 in the form its proof supports

With `L⁻¹|ψ_in⟩ = solState` (`linearSystem`), the norm is `Σ_{i<m+p} ‖y_{min(i,m)}‖² + mh²‖b‖²` (reading (f); the
source's (5.81) omits `mh²‖b‖²`), and the outcomes `{m, …, m+p−1}` carry `p‖y_m‖²`. The proof's estimates:
`‖y_i‖ ≤ (1 + δ) max_t ‖x(t)‖` for `i ≤ m` ((5.82)–(5.86), from `error_le` at `i` steps) and
`‖y_m‖ ≥ (1 − δ)‖x_T‖` (Theorem 3). For `m = p` and `δ ≤ 1/2` they give `P ≥ 1/(18g² + 4h²‖b‖²/‖x_T‖²)`.
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

local notation "toE" => toEuclideanCLM (𝕜 := ℂ)

/-! ## The state and its norms -/

lemma lInv_psiIn (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m p k : ℕ) (x0 b : EuclideanSpace ℂ (Fin N))
    (hk : 1 ≤ k) (hp : 1 ≤ p) :
    (lMat m p k ((h : ℂ) • A))⁻¹ *ᵥ psiIn m p k h x0 b = solState A h m p k x0 b := by
  obtain ⟨hU, hL⟩ := linearSystem N A h m p k x0 b hk hp
  rw [← hL, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hU),
    Matrix.one_mulVec]

/-- One time slot of the state: `‖y_{min(i,m)}‖² + [i < m] h²‖b‖²`. -/
lemma sum_slot (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m p k : ℕ) (hk : 1 ≤ k)
    (x0 b : EuclideanSpace ℂ (Fin N)) (i : Fin (m + p)) :
    ∑ w : Fin (k + 1) × Fin N, ‖solState A h m p k x0 b (i, w)‖ ^ 2 =
      ‖ySeq A h k x0 b (min (i : ℕ) m)‖ ^ 2 + (if (i : ℕ) < m then h ^ 2 * ‖b‖ ^ 2 else 0) := by
  rw [Fintype.sum_prod_type]
  have e : ∀ j : Fin (k + 1), ∑ a : Fin N, ‖solState A h m p k x0 b (i, (j, a))‖ ^ 2 =
      (if (j : ℕ) = 0 then ‖ySeq A h k x0 b (min (i : ℕ) m)‖ ^ 2 else 0) +
        (if (j : ℕ) = 1 then (if (i : ℕ) < m then h ^ 2 * ‖b‖ ^ 2 else 0) else 0) := by
    intro j
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [solState]
    by_cases hj0 : (j : ℕ) = 0
    · simp [hj0]
    · by_cases hj1 : (j : ℕ) = 1
      · by_cases him : (i : ℕ) < m
        · simp only [hj1, him, true_and, ↓reduceIte, zero_add, one_ne_zero]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · simp [hj0, him]
      · simp [hj0, hj1]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨1, by omega⟩]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ 1 := fun h => hj (Fin.ext h)
    simp [this]
  · simp
  · intro j _ hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    simp [this]
  · simp

lemma sum_ite_lt (n m : ℕ) (hmn : m ≤ n) (c : ℝ) :
    ∑ i : Fin n, (if (i : ℕ) < m then c else 0) = m * c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then c else 0) n,
    show n = m + (n - m) by omega, Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun i hi => ite_pos' (Finset.mem_range.1 hi) c 0),
    Finset.sum_congr rfl (fun i _ => ite_neg' (show ¬ (m + i < m) by omega) c 0)]
  simp

/-! ## The solution `x(t)` is bounded on `[0, T]` -/

lemma norm_phiInt_le (A : Matrix (Fin N) (Fin N) ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖phiInt A t‖ ≤ t * Real.exp (t * ‖A‖) := by
  rw [phiInt]
  have hs : Summable (fun n : ℕ => |t| * ((|t| * ‖A‖) ^ n / n !)) :=
    (Real.summable_pow_div_factorial _).mul_left _
  calc _ ≤ ∑' n : ℕ, ‖((t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ)) • A ^ n‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_phiTerm_le A t) hs)
    _ ≤ ∑' n : ℕ, |t| * ((|t| * ‖A‖) ^ n / n !) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_phiTerm_le A t) hs).tsum_le_tsum
          (norm_phiTerm_le A t) hs
    _ = t * Real.exp (t * ‖A‖) := by
        rw [tsum_mul_left, abs_of_nonneg ht, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma norm_odeSol_le (A : Matrix (Fin N) (Fin N) ℂ) (x0 b : EuclideanSpace ℂ (Fin N)) {t : ℝ} (ht : 0 ≤ t) :
    ‖odeSol A x0 b t‖ ≤ Real.exp (t * ‖A‖) * ‖x0‖ + t * Real.exp (t * ‖A‖) * ‖b‖ := by
  rw [odeSol]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_toE_apply_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (norm_exp_le _).trans (Real.exp_le_exp.2 (le_of_eq ?_))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  · exact (norm_toE_apply_le _ _).trans (mul_le_mul_of_nonneg_right (norm_phiInt_le A ht) (norm_nonneg _))

/-- `‖x(t)‖ ≤ g ‖x_T‖` for `t ∈ [0, T]`. -/
lemma le_gRatio (A : Matrix (Fin N) (Fin N) ℂ) (x0 b : EuclideanSpace ℂ (Fin N)) {T t : ℝ}
    (hX : 0 < ‖odeSol A x0 b T‖) (ht : t ∈ Set.Icc 0 T) :
    ‖odeSol A x0 b t‖ ≤ gRatio A x0 b T * ‖odeSol A x0 b T‖ := by
  have hbdd : BddAbove ((fun s => ‖odeSol A x0 b s‖ / ‖odeSol A x0 b T‖) '' Set.Icc 0 T) := by
    refine ⟨(Real.exp (T * ‖A‖) * ‖x0‖ + T * Real.exp (T * ‖A‖) * ‖b‖) / ‖odeSol A x0 b T‖, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    refine div_le_div_of_nonneg_right ((norm_odeSol_le A x0 b hs.1).trans ?_) hX.le
    have h1 : Real.exp (s * ‖A‖) ≤ Real.exp (T * ‖A‖) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _))
    gcongr <;> linarith [hs.1, hs.2]
  have h := le_csSup hbdd ⟨t, ht, rfl⟩
  rw [gRatio]
  rwa [div_le_iff₀ hX] at h

/-! ## The arithmetic of Theorem 5 -/

/-- `(5.45)` multiplied out: `me³(X + mhe²B) ≤ δFX`, with `e = exp 1` and `F = (k+1)!`. -/
lemma cond545_mul {m : ℕ} {h δ B X F : ℝ} (hδ0 : 0 < δ) (hX : 0 < X)
    (hk : m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * B / X) ≤ F) :
    (m : ℝ) * (Real.exp 1 * Real.exp 1 * Real.exp 1) * (X + m * h * (Real.exp 1 * Real.exp 1) * B) ≤
      δ * F * X := by
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := exp_two_eq
  have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
  rw [he3, he2] at hk
  have e1 : (m : ℝ) * (Real.exp 1 * Real.exp 1 * Real.exp 1) / δ *
      (1 + m * h * (Real.exp 1 * Real.exp 1) * B / X) =
      (m * (Real.exp 1 * Real.exp 1 * Real.exp 1) * (X + m * h * (Real.exp 1 * Real.exp 1) * B)) / (δ * X) := by
    field_simp
  rw [e1, div_le_iff₀ (by positivity)] at hk
  linarith

/-- The estimate (5.82)–(5.86) in plain numbers: if `‖x_i‖ ≤ gX`, `X ≤ gX` and
`y ≤ ‖x_i‖ + (e−1)ie²/F ‖x_i‖ + hie³/F B` with `i ≤ m`, then `y ≤ (1 + δ)gX`. -/
lemma y_arith {e F X g B h δ xi y : ℝ} {i m : ℕ} (he1 : 1 ≤ e) (hF : 0 < F) (hg1 : 1 ≤ g)
    (hB : 0 ≤ B) (hh : 0 ≤ h) (him : i ≤ m) (hm : 1 ≤ m) (hxi0 : 0 ≤ xi) (hxi : xi ≤ g * X)
    (hk : (m : ℝ) * (e * e * e) * (X + m * h * (e * e) * B) ≤ δ * F * X)
    (hy : y ≤ xi + ((e - 1) * i * (e * e) / F * xi + h * i * (e * e * e) / F * B)) :
    y ≤ (1 + δ) * (g * X) := by
  have hi : (i : ℝ) ≤ m := by exact_mod_cast him
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hee : 1 ≤ e * e := one_le_mul_of_one_le_of_one_le he1 he1
  have he0 : 0 ≤ e - 1 := by linarith
  -- numerators: `(e−1)ie²·xi ≤ me³·gX` and `hie³B ≤ (me³)(mhe²B)·g`
  have n1 : (e - 1) * i * (e * e) * xi ≤ m * (e * e * e) * (g * X) := by
    have a1 : (e - 1) * i * (e * e) ≤ m * (e * e * e) := by
      have : (e - 1) * (e * e) ≤ e * e * e := by nlinarith
      calc (e - 1) * i * (e * e) = (e - 1) * (e * e) * i := by ring
        _ ≤ e * e * e * m := mul_le_mul this hi hi0 (by positivity)
        _ = m * (e * e * e) := by ring
    exact mul_le_mul a1 hxi hxi0 (by positivity)
  have n2 : h * i * (e * e * e) * B ≤ g * (m * (e * e * e) * (m * h * (e * e) * B)) := by
    calc h * i * (e * e * e) * B ≤ h * m * (e * e * e) * B := by gcongr
      _ ≤ h * m * (e * e * e) * B * (m * (e * e)) :=
          le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hm1 hee)
      _ = m * (e * e * e) * (m * h * (e * e) * B) := by ring
      _ ≤ g * (m * (e * e * e) * (m * h * (e * e) * B)) := le_mul_of_one_le_left (by positivity) hg1
  have hsum : (e - 1) * i * (e * e) * xi + h * i * (e * e * e) * B ≤ δ * F * (g * X) := by
    have := mul_le_mul_of_nonneg_left hk (by linarith : (0 : ℝ) ≤ g)
    nlinarith
  have hfrac : (e - 1) * i * (e * e) / F * xi + h * i * (e * e * e) / F * B ≤ δ * (g * X) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hF]
    linarith
  linarith

/-- The last step of Theorem 5's proof, in plain numbers: with `num = mY²`, `den ≤ 2m((1+δ)gX)² + mh²B²`,
`Y ≥ (1−δ)X` and `δ ≤ 1/2`, `num/den ≥ 1/(18g² + 4h²B²/X²)`. -/
lemma prob_arith {m X Y g h B δ num den : ℝ} (hm : 0 < m) (hX : 0 < X) (hg : 0 < g) (hδ0 : 0 < δ)
    (hδ : δ ≤ 1 / 2) (hY : (1 - δ) * X ≤ Y) (hnum : num = m * Y ^ 2)
    (hden : den ≤ 2 * m * ((1 + δ) * (g * X)) ^ 2 + m * (h ^ 2 * B ^ 2)) (hden0 : 0 < den) :
    1 / (18 * g ^ 2 + 4 * h ^ 2 * B ^ 2 / X ^ 2) ≤ num / den := by
  have hX2 : 0 < X ^ 2 := by positivity
  have hD : 0 < 18 * g ^ 2 + 4 * h ^ 2 * B ^ 2 / X ^ 2 := by positivity
  have hY2 : (1 - δ) ^ 2 * X ^ 2 ≤ Y ^ 2 := by
    have : 0 ≤ (1 - δ) * X := by
      have : 0 ≤ 1 - δ := by linarith
      positivity
    nlinarith
  rw [div_le_div_iff₀ hD hden0, one_mul, hnum]
  have hq : (1 : ℝ) / 4 ≤ (1 - δ) ^ 2 := by nlinarith
  have hp : (1 + δ) ^ 2 ≤ 9 / 4 := by nlinarith
  have e1 : m * ((1 / 4) * X ^ 2) * (18 * g ^ 2 + 4 * h ^ 2 * B ^ 2 / X ^ 2) =
      m * (9 / 2) * (g ^ 2 * X ^ 2) + m * (h ^ 2 * B ^ 2) := by
    field_simp
    ring
  have h1 : den ≤ m * ((1 / 4) * X ^ 2) * (18 * g ^ 2 + 4 * h ^ 2 * B ^ 2 / X ^ 2) := by
    rw [e1]
    have : (1 + δ) ^ 2 * (g ^ 2 * X ^ 2) ≤ 9 / 4 * (g ^ 2 * X ^ 2) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    have e2 : 2 * m * ((1 + δ) * (g * X)) ^ 2 = 2 * m * ((1 + δ) ^ 2 * (g ^ 2 * X ^ 2)) := by ring
    nlinarith
  have h2 : m * ((1 / 4) * X ^ 2) ≤ m * Y ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ hm.le
    nlinarith
  calc den ≤ m * ((1 / 4) * X ^ 2) * (18 * g ^ 2 + 4 * h ^ 2 * B ^ 2 / X ^ 2) := h1
    _ ≤ m * Y ^ 2 * (18 * g ^ 2 + 4 * h ^ 2 * B ^ 2 / X ^ 2) := mul_le_mul_of_nonneg_right h2 hD.le

/-! ## The pieces of Theorem 5 -/

/-- **`‖y_i‖ ≤ (1 + δ) max_t ‖x(t)‖`** for `i ≤ m` (Eqs. (5.82)–(5.86)). -/
lemma ySeq_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} {h : ℝ} {m k : ℕ} {δ : ℝ}
    {x0 b : EuclideanSpace ℂ (Fin N)} (hh : 0 ≤ h) (hA : ‖(h : ℂ) • A‖ ≤ 1) (hδ0 : 0 < δ)
    (hδe : δ ≤ Real.exp 1) (hm : 1 ≤ m) (hxT : odeSol A x0 b (m * h) ≠ 0)
    (hkf : m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * ‖b‖ / ‖odeSol A x0 b (m * h)‖) ≤ (k + 1)!)
    (i : ℕ) (hi : i ≤ m) :
    ‖ySeq A h k x0 b i‖ ≤ (1 + δ) * (gRatio A x0 b (m * h) * ‖odeSol A x0 b (m * h)‖) := by
  have hX : 0 < ‖odeSol A x0 b (m * h)‖ := norm_pos_iff.2 hxT
  have hT0 : (0 : ℝ) ≤ m * h := by positivity
  have hg1 : 1 ≤ gRatio A x0 b (m * h) := by
    have := le_gRatio A x0 b hX ⟨hT0, le_rfl⟩
    rwa [le_mul_iff_one_le_left hX] at this
  have hsmall := small_of_545 hδ0 hδe (norm_nonneg b) hX hh hkf
  have hi' : (i : ℝ) ≤ m := by exact_mod_cast hi
  have hsi : i * Real.exp 2 / ((k + 1)! : ℝ) ≤ 1 := by
    refine le_trans ?_ hsmall
    gcongr
  have herr := error_le hh hA hsi x0 b
  rw [exp_two_eq] at herr
  have hxi : ‖odeSol A x0 b (i * h)‖ ≤ gRatio A x0 b (m * h) * ‖odeSol A x0 b (m * h)‖ :=
    le_gRatio A x0 b hX ⟨by positivity, mul_le_mul_of_nonneg_right hi' hh⟩
  have hy : ‖ySeq A h k x0 b i‖ ≤ ‖odeSol A x0 b (i * h)‖ +
      ((Real.exp 1 - 1) * i * (Real.exp 1 * Real.exp 1) / ((k + 1)! : ℝ) * ‖odeSol A x0 b (i * h)‖ +
        h * i * (Real.exp 1 * Real.exp 1 * Real.exp 1) / ((k + 1)! : ℝ) * ‖b‖) := by
    have := norm_sub_norm_le (ySeq A h k x0 b i) (odeSol A x0 b (i * h))
    rw [norm_sub_rev] at this
    linarith
  exact y_arith (by linarith [Real.add_one_le_exp 1]) (by positivity) hg1 (norm_nonneg b) hh hi hm
    (norm_nonneg _) hxi (cond545_mul hδ0 hX hkf) hy

/-- The outcomes `{m, …, 2m−1}` carry `m‖y_m‖²`. -/
lemma num_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) (hk : 1 ≤ k)
    (x0 b : EuclideanSpace ℂ (Fin N)) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin (m + m) × (Fin (k + 1) × Fin N) => m ≤ (x.1 : ℕ)),
      ‖solState A h m m k x0 b x‖ ^ 2 = m * ‖ySeq A h k x0 b m‖ ^ 2 := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have e : ∀ i : Fin (m + m), ∑ w : Fin (k + 1) × Fin N,
      (if m ≤ (i : ℕ) then ‖solState A h m m k x0 b (i, w)‖ ^ 2 else 0) =
      ‖ySeq A h k x0 b m‖ ^ 2 - (if (i : ℕ) < m then ‖ySeq A h k x0 b m‖ ^ 2 else 0) := by
    intro i
    by_cases hi : m ≤ (i : ℕ)
    · simp only [hi, ↓reduceIte]
      rw [sum_slot A h m m k hk x0 b i, min_eq_right hi, ite_neg' (show ¬ (i : ℕ) < m by omega),
        ite_neg' (show ¬ (i : ℕ) < m by omega), add_zero, sub_zero]
    · simp [hi, show (i : ℕ) < m by omega]
  simp_rw [e]
  rw [Finset.sum_sub_distrib, sum_ite_lt (m + m) m (by omega), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The squared norm of the state: `Σ_i ‖y_{min(i,m)}‖² + mh²‖b‖² ≤ 2m((1+δ)G)² + mh²‖b‖²`. -/
lemma den_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) (hk : 1 ≤ k)
    (x0 b : EuclideanSpace ℂ (Fin N)) {Y : ℝ} (hy : ∀ i : ℕ, i ≤ m → ‖ySeq A h k x0 b i‖ ≤ Y) :
    ∑ x : Fin (m + m) × (Fin (k + 1) × Fin N), ‖solState A h m m k x0 b x‖ ^ 2 ≤
      2 * m * Y ^ 2 + m * (h ^ 2 * ‖b‖ ^ 2) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_slot A h m m k hk x0 b]
  rw [Finset.sum_add_distrib, sum_ite_lt (m + m) m (by omega)]
  have hle : ∑ i : Fin (m + m), ‖ySeq A h k x0 b (min (i : ℕ) m)‖ ^ 2 ≤ ∑ _i : Fin (m + m), Y ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hy _ (min_le_right _ _)) 2
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  push_cast at hle
  linarith

/-! ## Theorem 5 -/

/-- **Kro22 Theorem 5, in the form its proof supports** (R11). -/
theorem theorem5 : Theorem5 := by
  intro N A h m k δ x0 b hh hA hδ0 hδ12 hk hm hxT hkf
  have hδe : δ ≤ Real.exp 1 := hδ12.trans (by linarith [Real.add_one_le_exp 1])
  have hX : 0 < ‖odeSol A x0 b (m * h)‖ := norm_pos_iff.2 hxT
  have hg1 : 1 ≤ gRatio A x0 b (m * h) := by
    have := le_gRatio A x0 b hX ⟨by positivity, le_rfl⟩
    rwa [le_mul_iff_one_le_left hX] at this
  have hy := ySeq_le hh hA hδ0 hδe hm hxT hkf
  have h3 := theorem3 N A h m k δ x0 b hh hA hδ0 hδe hxT hkf
  have hym : (1 - δ) * ‖odeSol A x0 b (m * h)‖ ≤ ‖ySeq A h k x0 b m‖ := by
    have := norm_sub_norm_le (odeSol A x0 b (m * h)) (ySeq A h k x0 b m)
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hnum := num_eq A h m k hk x0 b
  have hden := den_le A h m k hk x0 b hy
  have hden0 : 0 < ∑ x : Fin (m + m) × (Fin (k + 1) × Fin N), ‖solState A h m m k x0 b x‖ ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun x : Fin (m + m) × (Fin (k + 1) × Fin N) => m ≤ (x.1 : ℕ)) Finset.univ)
      (fun x _ _ => sq_nonneg ‖solState A h m m k x0 b x‖)
    rw [hnum] at hsub
    have h1 : 0 < (1 - δ) * ‖odeSol A x0 b (m * h)‖ := by
      have : 0 < 1 - δ := by linarith
      positivity
    have h2 : 0 < ‖ySeq A h k x0 b m‖ := lt_of_lt_of_le h1 hym
    have : 0 < (m : ℝ) * ‖ySeq A h k x0 b m‖ ^ 2 := by positivity
    linarith
  rw [lInv_psiIn A h m m k x0 b hk hm, succProb]
  exact prob_arith hm0 hX (by linarith) hδ0 hδ12 hym hnum hden hden0

end

end QCertBench.KROVIODE
