import QCertBench.KROVIODE.Lemma10

/-!
# KROVIODE: Kro22 Theorem 3 and the correctness part of Theorem 7

* `ySeq_eq`: `y_m = L₀′x₀ + L₁′b` (Eqs. (5.8)–(5.9)).
* `error_eq`: `x_T − y_m = (L₀ − L₀′)L₀⁻¹ x_T + (L₁ − L₁′)L₀⁻¹ b` (Eqs. (5.50)–(5.53), with Lemma 11's identities and
  the commutation of `A`, `phiInt`, `L₁′` and `exp(−TA)`).
* `error_le`: `‖x_T − y_m‖ ≤ (e − 1)me²/(k+1)! ‖x_T‖ + Te³/(k+1)! ‖b‖` when `me²/(k+1)! ≤ 1` (Lemmas 9 and 10,
  (5.54)–(5.55)); it also serves Theorem 5 at every intermediate step.
* `theorem3` (5.56)–(5.57), and `theorem7Correct` (Eqs. (6.8)–(6.11)).
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

local notation "toE" => toEuclideanCLM (𝕜 := ℂ)

lemma toE_mul_apply (M M' : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    toE (M * M') v = toE M (toE M' v) := by
  rw [map_mul]
  rfl

lemma toE_add_apply (M M' : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    toE (M + M') v = toE M v + toE M' v := by
  rw [map_add]
  rfl

lemma toE_sub_apply (M M' : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    toE (M - M') v = toE M v - toE M' v := by
  rw [map_sub]
  rfl

lemma toE_smul_apply (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    toE (c • M) v = c • toE M v := by
  rw [map_smul]
  rfl

/-- `L₁′` after one more step: `L₁′(m+1) = T_k(Ah) L₁′(m) + hS_k(Ah)`. -/
lemma lOneP_succ (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    lOneP A h (m + 1) k = tayT k ((h : ℂ) • A) * lOneP A h m k + (h : ℂ) • tayS k ((h : ℂ) • A) := by
  rw [lOneP, lOneP, Finset.sum_range_succ', pow_zero, Matrix.one_mul, smul_add, Matrix.mul_smul,
    Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', Matrix.mul_assoc]

/-- **`y_m = L₀′x₀ + L₁′b`** (Eqs. (5.8)–(5.9)). -/
lemma ySeq_eq (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (k : ℕ) (x0 b : EuclideanSpace ℂ (Fin N)) (m : ℕ) :
    ySeq A h k x0 b m = toE (tayT k ((h : ℂ) • A) ^ m) x0 + toE (lOneP A h m k) b := by
  induction m with
  | zero => simp [ySeq, lOneP]
  | succ m ih =>
    rw [ySeq, ih, lOneP_succ, pow_succ', toE_mul_apply, toE_add_apply, toE_mul_apply, toE_smul_apply,
      map_add, map_smul]
    abel

/-- `phiInt − L₁′ = (L₀ − L₀′)L₀⁻¹ phiInt + (L₁ − L₁′)L₀⁻¹`. -/
lemma phiInt_sub_lOneP_eq (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) :
    phiInt A (m * h) - lOneP A h m k =
      (NormedSpace.exp (((m * h : ℝ) : ℂ) • A) - tayT k ((h : ℂ) • A) ^ m) *
          NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A)) * phiInt A (m * h) + idLeft A h m k := by
  set P := phiInt A (m * h)
  set L := lOneP A h m k
  set L0 := NormedSpace.exp (((m * h : ℝ) : ℂ) • A)
  set E := NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A))
  have hAP : A * P = L0 - 1 := mul_phiInt A (m * h)
  have hdiff : L0 - tayT k ((h : ℂ) • A) ^ m = A * (P - L) := by
    rw [Matrix.mul_sub, hAP, mul_lOneP, sub_sub_sub_cancel_right]
  have hcA : Commute A (P - L) := by
    refine (commute_phiInt A (m * h)).sub_right ?_
    unfold L lOneP
    refine (Commute.sum_right _ _ _ fun j _ => ?_).smul_right _
    exact ((commute_A_tayT A (h : ℂ) k).pow_right j).mul_right
      (Commute.sum_right _ _ _ fun i _ => (((Commute.refl A).smul_right _).pow_right _).smul_right _)
  have hEP : E * P = P * E :=
    ((((commute_phiInt A (m * h)).smul_left (((m * h : ℝ) : ℂ))).neg_left).exp_left).eq
  have hL0E : L0 * E = 1 := exp_mul_exp_neg' _
  have key : (L0 - tayT k ((h : ℂ) • A) ^ m) * E * P = (P - L) - (P - L) * E := by
    rw [hdiff]
    calc A * (P - L) * E * P = A * (P - L) * (E * P) := Matrix.mul_assoc _ _ _
      _ = A * (P - L) * (P * E) := by rw [hEP]
      _ = (P - L) * A * (P * E) := by rw [hcA.eq]
      _ = (P - L) * ((A * P) * E) := by simp only [Matrix.mul_assoc]
      _ = (P - L) * ((L0 - 1) * E) := by rw [hAP]
      _ = (P - L) - (P - L) * E := by
          rw [Matrix.sub_mul L0 1 E, hL0E, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  rw [key]
  show P - L = (P - L) - (P - L) * E + (P - L) * E
  abel

/-- **`x_T − y_m = (L₀ − L₀′)L₀⁻¹ x_T + (L₁ − L₁′)L₀⁻¹ b`** (Eqs. (5.50)–(5.53)). -/
lemma error_eq (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m k : ℕ) (x0 b : EuclideanSpace ℂ (Fin N)) :
    odeSol A x0 b (m * h) - ySeq A h k x0 b m =
      toE ((NormedSpace.exp (((m * h : ℝ) : ℂ) • A) - tayT k ((h : ℂ) • A) ^ m) *
          NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A))) (odeSol A x0 b (m * h)) +
        toE (idLeft A h m k) b := by
  have hD0 : NormedSpace.exp (((m * h : ℝ) : ℂ) • A) - tayT k ((h : ℂ) • A) ^ m =
      (NormedSpace.exp (((m * h : ℝ) : ℂ) • A) - tayT k ((h : ℂ) • A) ^ m) *
        NormedSpace.exp (-(((m * h : ℝ) : ℂ) • A)) * NormedSpace.exp (((m * h : ℝ) : ℂ) • A) := by
    rw [Matrix.mul_assoc, exp_neg_mul_exp', Matrix.mul_one]
  have h2 := phiInt_sub_lOneP_eq A h m k
  rw [ySeq_eq, odeSol, map_add, add_assoc, ← toE_mul_apply, ← toE_mul_apply, ← toE_add_apply, ← h2,
    ← hD0, toE_sub_apply, toE_sub_apply]
  abel

lemma norm_toE_apply_le (M : Matrix (Fin N) (Fin N) ℂ) (v : EuclideanSpace ℂ (Fin N)) :
    ‖toE M v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM M]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **The error bound at any number of steps**: for `‖Ah‖ ≤ 1` and `me²/(k+1)! ≤ 1`,
`‖x_T − y_m‖ ≤ (e − 1)me²/(k+1)! ‖x_T‖ + hme³/(k+1)! ‖b‖` (Eqs. (5.54)–(5.55), with R8's constant). -/
lemma error_le {A : Matrix (Fin N) (Fin N) ℂ} {h : ℝ} (hh : 0 ≤ h) (hA : ‖(h : ℂ) • A‖ ≤ 1)
    {m k : ℕ} (hm : m * Real.exp 2 / (k + 1)! ≤ 1) (x0 b : EuclideanSpace ℂ (Fin N)) :
    ‖odeSol A x0 b (m * h) - ySeq A h k x0 b m‖ ≤
      (Real.exp 1 - 1) * m * Real.exp 2 / (k + 1)! * ‖odeSol A x0 b (m * h)‖ +
        h * m * (Real.exp 1 * Real.exp 1 * Real.exp 1) / (k + 1)! * ‖b‖ := by
  rw [error_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_toE_apply_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [lemma9_eq]
    exact norm_one_sub_uMat_pow_le' hA k m hm
  · exact (norm_toE_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_idLeft_le hh hA hm) (norm_nonneg _))

/-- `(5.45)` with `δ ≤ e` gives `me²/(k+1)! ≤ 1`. -/
lemma small_of_545 {m k : ℕ} {h δ B X : ℝ} (hδ0 : 0 < δ) (hδe : δ ≤ Real.exp 1) (hB : 0 ≤ B) (hX : 0 < X)
    (hh : 0 ≤ h) (hk : m * Real.exp 3 / δ * (1 + m * h * Real.exp 2 * B / X) ≤ (k + 1)!) :
    m * Real.exp 2 / (k + 1)! ≤ 1 := by
  have hF : (0 : ℝ) < (k + 1)! := by positivity
  rw [div_le_one hF]
  have h1 : (1 : ℝ) ≤ 1 + m * h * Real.exp 2 * B / X := by
    have : 0 ≤ m * h * Real.exp 2 * B / X := by positivity
    linarith
  have h2 : m * Real.exp 3 / δ ≤ (k + 1)! :=
    (le_mul_of_one_le_right (by positivity) h1).trans hk
  have h3 : (m : ℝ) * Real.exp 2 ≤ m * Real.exp 3 / δ := by
    rw [le_div_iff₀ hδ0]
    have e3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [e3]
    have : (m : ℝ) * Real.exp 2 * δ ≤ m * Real.exp 2 * Real.exp 1 :=
      mul_le_mul_of_nonneg_left hδe (by positivity)
    linarith
  linarith

/-- **Kro22 Theorem 3** (p. 16), with `δ ≤ e` (R7). -/
theorem theorem3 : Theorem3 := by
  intro N A h m k δ x0 b hh hA hδ0 hδe hxT hk
  set X := ‖odeSol A x0 b (m * h)‖ with hXdef
  have hX : 0 < X := norm_pos_iff.2 hxT
  have hm := small_of_545 hδ0 hδe (norm_nonneg b) hX hh hk
  refine (error_le hh hA hm x0 b).trans ?_
  set F : ℝ := (((k + 1)! : ℕ) : ℝ) with hFdef
  have hF : 0 < F := by positivity
  set B := ‖b‖
  have hB : 0 ≤ B := norm_nonneg _
  set e := Real.exp 1
  have he1 : 1 ≤ e := by linarith [Real.add_one_le_exp 1]
  have he2 : Real.exp 2 = e * e := exp_two_eq
  have he3 : Real.exp 3 = e * e * e := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
  -- (5.45) multiplied out: `me³(X + mhe²B) ≤ δFX`.
  have hk' : (m : ℝ) * (e * e * e) * (X + m * h * (e * e) * B) ≤ δ * F * X := by
    rw [he3, he2] at hk
    have e1 : (m : ℝ) * (e * e * e) / δ * (1 + m * h * (e * e) * B / X) =
        (m * (e * e * e) * (X + m * h * (e * e) * B)) / (δ * X) := by
      field_simp
    rw [e1, div_le_iff₀ (by positivity)] at hk
    linarith
  -- The two terms of `error_le` against `me³X` and `m²he⁵B`.
  have t1 : (e - 1) * m * (e * e) * X ≤ m * (e * e * e) * X := by
    have : (e - 1) * (e * e) ≤ e * e * e := by nlinarith
    have hmX : (0 : ℝ) ≤ m * X := by positivity
    nlinarith
  have t2 : h * m * (e * e * e) * B ≤ m * (e * e * e) * (m * h * (e * e) * B) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp [hm0]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
      have hee : 1 ≤ e * e := one_le_mul_of_one_le_of_one_le he1 he1
      have hbase : (0 : ℝ) ≤ h * m * (e * e * e) * B := by positivity
      calc h * m * (e * e * e) * B ≤ h * m * (e * e * e) * B * (m * (e * e)) :=
            le_mul_of_one_le_right hbase (one_le_mul_of_one_le_of_one_le hm1 hee)
        _ = m * (e * e * e) * (m * h * (e * e) * B) := by ring
  rw [he2]
  have goal : ((e - 1) * m * (e * e) * X + h * m * (e * e * e) * B) / F ≤ δ * X := by
    rw [div_le_iff₀ hF]
    nlinarith
  calc (e - 1) * m * (e * e) / F * X + h * m * (e * e * e) / F * B
      = ((e - 1) * m * (e * e) * X + h * m * (e * e * e) * B) / F := by ring
    _ ≤ δ * X := goal

/-- **The correctness part of Kro22 Theorem 7** (Eqs. (6.8)–(6.11)). -/
theorem theorem7Correct : Theorem7Correct := by
  intro N A h m k δ ε x0 b hh hA hδ0 hδe hε hxT hk
  have h3 := theorem3 N A h m k δ x0 b hh hA hδ0 hδe hxT hk
  set x := odeSol A x0 b (m * h)
  set y := ySeq A h k x0 b m
  have hX : 0 < ‖x‖ := norm_pos_iff.2 hxT
  -- `‖y/‖y‖ − y/‖x‖‖ = |‖x‖ − ‖y‖|/‖x‖ ≤ δ` and `‖y/‖x‖ − x/‖x‖‖ ≤ δ`.
  have hA1 : ‖((‖y‖⁻¹ : ℝ) : ℂ) • y - ((‖x‖⁻¹ : ℝ) : ℂ) • y‖ ≤ δ := by
    rw [← sub_smul, norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hy : y = 0
    · simp [hy]
      exact hδ0.le
    · have hY : 0 < ‖y‖ := norm_pos_iff.2 hy
      have e : |‖y‖⁻¹ - ‖x‖⁻¹| * ‖y‖ = |‖x‖ - ‖y‖| / ‖x‖ := by
        rw [inv_sub_inv hY.ne' hX.ne', abs_div, abs_mul, abs_of_pos hY, abs_of_pos hX]
        field_simp
      rw [e, div_le_iff₀ hX]
      have := abs_norm_sub_norm_le x y
      linarith
  have hA2 : ‖((‖x‖⁻¹ : ℝ) : ℂ) • y - ((‖x‖⁻¹ : ℝ) : ℂ) • x‖ ≤ δ := by
    rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hX),
      norm_sub_rev, inv_mul_le_iff₀ hX]
    linarith
  calc ‖((‖y‖⁻¹ : ℝ) : ℂ) • y - ((‖x‖⁻¹ : ℝ) : ℂ) • x‖
      = ‖(((‖y‖⁻¹ : ℝ) : ℂ) • y - ((‖x‖⁻¹ : ℝ) : ℂ) • y) +
          (((‖x‖⁻¹ : ℝ) : ℂ) • y - ((‖x‖⁻¹ : ℝ) : ℂ) • x)‖ := by rw [sub_add_sub_cancel]
    _ ≤ δ + δ := (norm_add_le _ _).trans (add_le_add hA1 hA2)
    _ ≤ ε := by linarith

end

end QCertBench.KROVIODE
