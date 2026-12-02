import QCertBench.KROVIODE.Statement
import QCertBench.ADIABATIC.Band

/-!
# KROVIODE: the matrix power series

Facts about `exp`, the truncated Taylor polynomials `T_k`, `S_k` and the series `phiInt(A, t) = Σ_n t^{n+1}Aⁿ/(n+1)!`
of item ODETAYLORLS, in the spectral norm:
* `‖Mⁿ‖ ≤ ‖M‖ⁿ`, `‖exp M‖ ≤ e^{‖M‖}`, and the tail `‖exp M − T_k(M)‖ ≤ e/(k+1)!` for `‖M‖ ≤ 1` (Kro22 Lemma 12);
* `M S_k(M) = T_k(M) − I` and `A phiInt(A, t) = exp(tA) − I` (the identities behind Kro22 Lemma 11);
* `phiInt(A, h) − hS_k(hA) = Σ_n h^{n+k+1}A^{n+k}/(n+k+1)!`, of norm at most `he/(k+1)!` for `‖hA‖ ≤ 1`;
* commutation of these matrices with `A`, and continuity of `phiInt` along `ε ↦ A + εI`.
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

/-! ## Norms -/

lemma norm_one_le' : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one]
  exact ContinuousLinearMap.norm_id_le

lemma norm_pow_le_pow (M : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) : ‖M ^ n‖ ≤ ‖M‖ ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using norm_one_le'
  · exact norm_pow_le' M hn

lemma factorial_mul_le (a b : ℕ) : (a ! : ℝ) * b ! ≤ (a + b)! := by
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)

/-! ## Real series -/

lemma hasSum_exp_one : HasSum (fun n : ℕ => 1 / (n ! : ℝ)) (Real.exp 1) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa [one_div] using h

lemma summable_inv_factorial_add (k : ℕ) : Summable (fun n : ℕ => 1 / ((n + k) ! : ℝ)) :=
  (summable_nat_add_iff k).2 hasSum_exp_one.summable

/-- `Σ_n 1/(n + k + 1)! ≤ e/(k+1)!`. -/
lemma tsum_inv_factorial_add_le (k : ℕ) :
    ∑' n : ℕ, 1 / ((n + (k + 1)) ! : ℝ) ≤ Real.exp 1 / (k + 1)! := by
  have hle : ∀ n : ℕ, 1 / ((n + (k + 1)) ! : ℝ) ≤ (1 / ((k + 1)! : ℝ)) * (1 / (n ! : ℝ)) := by
    intro n
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    have := factorial_mul_le (k + 1) n
    rw [add_comm (k + 1) n] at this
    linarith
  calc ∑' n : ℕ, 1 / ((n + (k + 1)) ! : ℝ)
      ≤ ∑' n : ℕ, (1 / ((k + 1)! : ℝ)) * (1 / (n ! : ℝ)) :=
        (summable_inv_factorial_add (k + 1)).tsum_le_tsum hle
          (hasSum_exp_one.summable.mul_left _)
    _ = Real.exp 1 / (k + 1)! := by
        rw [tsum_mul_left, hasSum_exp_one.tsum_eq]
        ring

/-! ## The exponential series -/

lemma norm_expTerm_le (M : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    ‖((n ! : ℂ)⁻¹) • M ^ n‖ ≤ ‖M‖ ^ n / n ! := by
  rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_pow_le_pow M n) (by positivity)

lemma summable_expTerm (M : Matrix (Fin N) (Fin N) ℂ) :
    Summable (fun n : ℕ => ((n ! : ℂ)⁻¹) • M ^ n) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖M‖) (norm_expTerm_le M)

lemma exp_eq_tsum' (M : Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp M = ∑' n : ℕ, ((n ! : ℂ)⁻¹) • M ^ n := by
  rw [NormedSpace.exp_eq_tsum ℂ]

/-- `‖exp M‖ ≤ e^{‖M‖}`. -/
lemma norm_exp_le (M : Matrix (Fin N) (Fin N) ℂ) : ‖NormedSpace.exp M‖ ≤ Real.exp ‖M‖ := by
  rw [exp_eq_tsum']
  have hs : Summable (fun n : ℕ => ‖M‖ ^ n / n !) := Real.summable_pow_div_factorial ‖M‖
  calc ‖∑' n : ℕ, ((n ! : ℂ)⁻¹) • M ^ n‖
      ≤ ∑' n : ℕ, ‖((n ! : ℂ)⁻¹) • M ^ n‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_expTerm_le M) hs)
    _ ≤ ∑' n : ℕ, ‖M‖ ^ n / n ! :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_expTerm_le M) hs).tsum_le_tsum
          (norm_expTerm_le M) hs
    _ = Real.exp ‖M‖ := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma norm_exp_le_e {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) : ‖NormedSpace.exp M‖ ≤ Real.exp 1 :=
  (norm_exp_le M).trans (Real.exp_le_exp.2 hM)

/-- `exp M − T_k(M) = Σ_n M^{n+k+1}/(n+k+1)!`. -/
lemma exp_sub_tayT (M : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    NormedSpace.exp M - tayT k M = ∑' n : ℕ, ((((n + (k + 1)) ! : ℕ) : ℂ)⁻¹) • M ^ (n + (k + 1)) := by
  rw [exp_eq_tsum', ← (summable_expTerm M).sum_add_tsum_nat_add (k + 1), tayT]
  abel

/-- **Kro22 Lemma 12**: `‖exp M − T_k(M)‖ ≤ e/(k+1)!` for `‖M‖ ≤ 1`. -/
lemma norm_exp_sub_tayT_le {M : Matrix (Fin N) (Fin N) ℂ} (hM : ‖M‖ ≤ 1) (k : ℕ) :
    ‖NormedSpace.exp M - tayT k M‖ ≤ Real.exp 1 / (k + 1)! := by
  rw [exp_sub_tayT]
  have hle : ∀ n : ℕ, ‖((((n + (k + 1)) ! : ℕ) : ℂ)⁻¹) • M ^ (n + (k + 1))‖ ≤
      1 / ((n + (k + 1)) ! : ℝ) := by
    intro n
    refine (norm_expTerm_le M (n + (k + 1))).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_one₀ (norm_nonneg _) hM
  have hs := summable_inv_factorial_add (k + 1)
  calc _ ≤ ∑' n : ℕ, ‖((((n + (k + 1)) ! : ℕ) : ℂ)⁻¹) • M ^ (n + (k + 1))‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs)
    _ ≤ ∑' n : ℕ, 1 / ((n + (k + 1)) ! : ℝ) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs).tsum_le_tsum hle hs
    _ ≤ Real.exp 1 / (k + 1)! := tsum_inv_factorial_add_le k

/-! ## `T_k`, `S_k` and `T_{ℓ,k}` -/

lemma tayS_eq (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    tayS k M = ∑ n ∈ Finset.range k, (((n + 1)! : ℂ)⁻¹) • M ^ n := by
  induction k with
  | zero => simp [tayS]
  | succ k ih =>
    rw [tayS, Finset.sum_Icc_succ_top (by omega), ← tayS, ih, Finset.sum_range_succ]
    simp

/-- `M S_k(M) = T_k(M) − I`. -/
lemma mul_tayS (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : M * tayS k M = tayT k M - 1 := by
  rw [tayS_eq, Finset.mul_sum, tayT, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Matrix.mul_smul, ← pow_succ']

lemma commute_tayT (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Commute M (tayT k M) :=
  Commute.sum_right _ _ _ fun j _ => ((Commute.refl M).pow_right j).smul_right _

lemma commute_tayS (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Commute M (tayS k M) :=
  Commute.sum_right _ _ _ fun _ _ => ((Commute.refl M).pow_right _).smul_right _

lemma commute_tayT_tayS (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Commute (tayT k M) (tayS k M) :=
  Commute.sum_left _ _ _ fun j _ =>
    ((Commute.sum_right _ _ _ fun _ _ => ((Commute.refl M).pow_pow j _).smul_right _).smul_left _)

/-! ## The series `phiInt` -/

lemma norm_phiTerm_le (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) (n : ℕ) :
    ‖((t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ)) • A ^ n‖ ≤ |t| * ((|t| * ‖A‖) ^ n / n !) := by
  rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have h1 := norm_pow_le_pow A n
  have h2 : (n ! : ℝ) ≤ (n + 1)! := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have h3 : (0 : ℝ) < n ! := by positivity
  rw [mul_pow, pow_succ]
  calc |t| ^ n * |t| / ((n + 1)! : ℝ) * ‖A ^ n‖ ≤ |t| ^ n * |t| / (n ! : ℝ) * ‖A‖ ^ n := by
        gcongr
    _ = |t| * (|t| ^ n * ‖A‖ ^ n / n !) := by ring

lemma summable_phiTerm (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Summable (fun n : ℕ => ((t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ)) • A ^ n) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial (|t| * ‖A‖)).mul_left |t|)
    (norm_phiTerm_le A t)

/-- `A phiInt(A, t) = exp(tA) − I` (the identity behind Kro22 Lemma 11). -/
lemma mul_phiInt (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    A * phiInt A t = NormedSpace.exp ((t : ℂ) • A) - 1 := by
  rw [phiInt, ← (summable_phiTerm A t).tsum_mul_left, exp_eq_tsum',
    (summable_expTerm _).tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_left]
  refine tsum_congr fun n => ?_
  rw [Matrix.mul_smul, ← pow_succ', smul_pow, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_comm]

lemma commute_phiInt (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Commute A (phiInt A t) := by
  show A * phiInt A t = phiInt A t * A
  rw [phiInt, ← (summable_phiTerm A t).tsum_mul_left, ← (summable_phiTerm A t).tsum_mul_right]
  exact tsum_congr fun n => (((Commute.refl A).pow_right n).smul_right _).eq

/-- `phiInt(A, h) − hS_k(hA) = Σ_n h^{n+k+1}A^{n+k}/(n+k+1)!`. -/
lemma phiInt_sub_tayS (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (k : ℕ) :
    phiInt A h - (h : ℂ) • tayS k ((h : ℂ) • A) =
      ∑' n : ℕ, ((h : ℂ) ^ (n + k + 1) / ((n + k + 1)! : ℂ)) • A ^ (n + k) := by
  rw [phiInt, ← (summable_phiTerm A h).sum_add_tsum_nat_add k, tayS_eq, Finset.smul_sum]
  have e : ∑ n ∈ Finset.range k, (h : ℂ) • ((((n + 1)! : ℂ)⁻¹) • ((h : ℂ) • A) ^ n) =
      ∑ n ∈ Finset.range k, ((h : ℂ) ^ (n + 1) / ((n + 1)! : ℂ)) • A ^ n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_pow, smul_smul, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp
  rw [e, add_sub_cancel_left]

/-- `‖phiInt(A, h) − hS_k(hA)‖ ≤ he/(k+1)!` for `h ≥ 0` and `‖hA‖ ≤ 1`. -/
lemma norm_phiInt_sub_tayS_le {A : Matrix (Fin N) (Fin N) ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hA : ‖(h : ℂ) • A‖ ≤ 1) (k : ℕ) :
    ‖phiInt A h - (h : ℂ) • tayS k ((h : ℂ) • A)‖ ≤ h * (Real.exp 1 / (k + 1)!) := by
  rw [phiInt_sub_tayS]
  have hhA : h * ‖A‖ ≤ 1 := by
    rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh] at hA
  have hle : ∀ n : ℕ, ‖((h : ℂ) ^ (n + k + 1) / ((n + k + 1)! : ℂ)) • A ^ (n + k)‖ ≤
      h * (1 / ((n + (k + 1)) ! : ℝ)) := by
    intro n
    rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh,
      Complex.norm_natCast]
    have h1 := norm_pow_le_pow A (n + k)
    have h2 : (h * ‖A‖) ^ (n + k) ≤ 1 := pow_le_one₀ (by positivity) hhA
    have h3 : (0 : ℝ) < (n + k + 1)! := by positivity
    rw [show n + (k + 1) = n + k + 1 by omega, pow_succ]
    calc h ^ (n + k) * h / ((n + k + 1)! : ℝ) * ‖A ^ (n + k)‖
        ≤ h ^ (n + k) * h / ((n + k + 1)! : ℝ) * ‖A‖ ^ (n + k) := by gcongr
      _ = h * ((h * ‖A‖) ^ (n + k) / ((n + k + 1)! : ℝ)) := by rw [mul_pow]; ring
      _ ≤ h * (1 / ((n + k + 1)! : ℝ)) := by gcongr
  have hs : Summable (fun n : ℕ => h * (1 / ((n + (k + 1)) ! : ℝ))) :=
    (summable_inv_factorial_add (k + 1)).mul_left h
  calc _ ≤ ∑' n : ℕ, ‖((h : ℂ) ^ (n + k + 1) / ((n + k + 1)! : ℂ)) • A ^ (n + k)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs)
    _ ≤ ∑' n : ℕ, h * (1 / ((n + (k + 1)) ! : ℝ)) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs).tsum_le_tsum hle hs
    _ ≤ h * (Real.exp 1 / (k + 1)!) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_inv_factorial_add_le k) hh

/-! ## Continuity of `phiInt` along `ε ↦ A + εI` -/

lemma continuousOn_phiInt_path (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    ContinuousOn (fun ε : ℝ => phiInt (A + (ε : ℂ) • 1) t) (Set.Icc (-1) 1) := by
  have hb : ∀ ε ∈ Set.Icc (-1 : ℝ) 1, ‖A + (ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ‖A‖ + 1 := by
    intro ε hε
    have h1 : ‖(ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (abs_le.2 ⟨by linarith [hε.1], hε.2⟩) norm_one_le' (norm_nonneg _) zero_le_one).trans
        (by norm_num)
    linarith [norm_add_le A ((ε : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))]
  refine continuousOn_tsum (u := fun n => |t| * ((|t| * (‖A‖ + 1)) ^ n / n !)) (fun n => ?_)
    ((Real.summable_pow_div_factorial _).mul_left _) (fun n ε hε => ?_)
  · exact Continuous.continuousOn (by fun_prop)
  · refine (norm_phiTerm_le _ t n).trans ?_
    gcongr
    exact hb ε hε

end

end QCertBench.KROVIODE
