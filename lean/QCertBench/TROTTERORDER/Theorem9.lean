import QCertBench.TROTTERORDER.Theorem8
import QCertBench.TROTTER.Taylor

/-!
# TROTTERORDER: CSTWZ Theorem 9 (order conditions of Trotter error)

CSTWZ App. B, p. 51. `orderConditions_of` proves the four equivalences for any `𝒮, 𝒯, ℰ, ℳ`
satisfying (36), assuming only that `𝒮` is smooth and `𝒯`, `ℰ` are continuous:
* the additive form and item TORDERED's `Lemma1` give `𝒮′ = H𝒮 + 𝒮𝒯` (`hasDerivAt_of_additive`);
  the exponentiated form gives `𝒮′ = (H + ℰ)𝒮` and that `𝒮(t)` is invertible for every `t`
  (`TORDERED.ExistsUnique`, `TORDERED.Lemma3`); so `𝒮𝒯 = ℰ𝒮 =: ℛ` (`mul_T_eq`);
* `𝒮(t) = e^{tH} + O(t^{p+1})` iff `ℛ(τ) = O(τ^p)` (`isOrder_iff_R`): `D = 𝒮 − e^{tH}` has
  `D′ = HD + ℛ`; one way, the derivatives of `D` of order `≤ p` vanish at `0` (Lemma B.1, item
  TROTTER's `iteratedDeriv_eq_zero_of_isBigO`), so `D′ = O(τ^p)` (item TROTTER's
  `isBigO_of_iteratedDeriv_eq_zero`); the other way, `D(t) = ∫₀ᵗ e^{(t−τ)H} ℛ(τ) dτ` (the
  integration rule);
* `𝒯 = 𝒮⁻¹ℛ` and `ℰ = ℛ𝒮⁻¹` with `𝒮, 𝒮⁻¹` bounded near `0` (the multiplication rule), and
  `ℳ(t) = e^{−tH}(𝒮(t) − e^{tH})` (R10: `1 ⇔ 3` without Proposition B.3's exponentiation rule,
  TROTORD-2).
`theorem9` is Theorem 9 as printed; `orderConditions` applies `orderConditions_of` to the product
formula, which is smooth with continuous `𝒯` and `ℰ` (no smoothness of `ℳ` is needed, R9).
-/

namespace QCertBench.TROTTERORDER

open Matrix Filter Topology Asymptotics Set
open scoped Matrix.Norms.L2Operator ContDiff
open QCertBench.TROTTER (IsOrder productFormula)
open QCertBench.TORDERED (texp IsTOE)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {S T E M : ℝ → Matrix ι ι ℂ}

theorem isBigO_one_of_continuous {F : ℝ → Matrix ι ι ℂ} (hF : Continuous F) :
    F =O[𝓝 0] fun _ : ℝ => (1 : ℝ) :=
  (hF.tendsto 0).isBigO_one ℝ

/-- The additive form gives `𝒮′ = H𝒮 + 𝒮𝒯` (item TORDERED's `Lemma1`). -/
theorem hasDerivAt_of_additive (hS : Continuous S) (hT : Continuous T)
    (hadd : ∀ t : ℝ, S t = NormedSpace.exp (t • H) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * S τ * T τ) (t : ℝ) :
    HasDerivAt S (H * S t + S t * T t) t := by
  have hcc : ∀ (A : Matrix ι ι ℂ) (s u : ℝ),
      texp (fun _ => A) s u = NormedSpace.exp ((u - s) • A) := (TORDERED.statement ι).2.1
  have hL1 := (TORDERED.statement ι).2.2.2.1 (fun _ => H) (fun τ => S τ * T τ)
    continuous_const (hS.mul hT) 1
  have hSeq : S = TORDERED.variationOfParameters (fun _ => H) (fun τ => S τ * T τ) 1 := by
    funext u
    rw [hadd u, TORDERED.variationOfParameters]
    simp only [hcc, sub_zero, mul_one]
    congr 1
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [mul_assoc]
  have hd := hL1.1.2 t
  rw [← hSeq] at hd
  exact hd

/-- The exponentiated form gives `𝒮′ = (H + ℰ)𝒮` (item TORDERED's `ExistsUnique`). -/
theorem hasDerivAt_of_exponentiated (hE : Continuous E)
    (hexp : ∀ t : ℝ, S t = texp (fun τ => H + E τ) 0 t) (t : ℝ) :
    HasDerivAt S ((H + E t) * S t) t := by
  have hSeq : S = texp (fun τ => H + E τ) 0 := funext hexp
  have h := ((TORDERED.statement ι).1 (fun τ => H + E τ) (continuous_const.add hE) 0).1.2 t
  rw [← hSeq] at h
  exact h

theorem eq_one_of_exponentiated (hE : Continuous E)
    (hexp : ∀ t : ℝ, S t = texp (fun τ => H + E τ) 0 t) : S 0 = 1 := by
  rw [hexp 0]
  exact ((TORDERED.statement ι).1 (fun τ => H + E τ) (continuous_const.add hE) 0).1.1

/-- The exponentiated form makes `𝒮(t)` invertible for every `t` (item TORDERED's `Lemma3`). -/
theorem isUnit_of_exponentiated (hE : Continuous E)
    (hexp : ∀ t : ℝ, S t = texp (fun τ => H + E τ) 0 t) (t : ℝ) : IsUnit (S t) := by
  have hS0 := eq_one_of_exponentiated hE hexp
  have h := (TORDERED.statement ι).2.2.2.2.1 S (fun τ => H + E τ) (continuous_const.add hE)
    (by rw [hS0]; exact isUnit_one) (fun τ => by rw [hS0, mul_one]; exact hexp τ)
  exact h.1 t

/-- `𝒮𝒯 = ℰ𝒮`: both are `𝒮′ − H𝒮`. -/
theorem mul_T_eq (hS : Continuous S) (hT : Continuous T) (hE : Continuous E)
    (hadd : ∀ t : ℝ, S t = NormedSpace.exp (t • H) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * S τ * T τ)
    (hexp : ∀ t : ℝ, S t = texp (fun τ => H + E τ) 0 t) (t : ℝ) :
    S t * T t = E t * S t := by
  have h := (hasDerivAt_of_additive hS hT hadd t).unique (hasDerivAt_of_exponentiated hE hexp t)
  rw [add_mul] at h
  exact add_left_cancel h

/-- **Condition 1 ⇔ `ℛ = 𝒮𝒯 = O(τ^p)`** (CSTWZ p. 51, the differentiation and integration rules
from Lemma B.1). -/
theorem isOrder_iff_R (hS : ContDiff ℝ ∞ S) (hT : Continuous T)
    (hadd : ∀ t : ℝ, S t = NormedSpace.exp (t • H) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * S τ * T τ) (p : ℕ) :
    IsOrder p S H ↔ (fun τ => S τ * T τ) =O[𝓝 0] fun τ : ℝ => τ ^ p := by
  set D : ℝ → Matrix ι ι ℂ := fun t => S t - NormedSpace.exp (t • H) with hDdef
  have hD : ContDiff ℝ ∞ D := hS.sub (TROTTER.contDiff_expPath H)
  have hderivD : ∀ t, HasDerivAt D (H * D t + S t * T t) t := by
    intro t
    have h1 := hasDerivAt_of_additive hS.continuous hT hadd t
    have h3 := h1.sub (TROTTER.hasDerivAt_expPath H t)
    have hfun : D = S - TROTTER.expPath H := funext fun _ => rfl
    rw [hfun]
    convert h3 using 1
    simp only [Pi.sub_apply, TROTTER.expPath, mul_sub]
    abel
  have hReq : (fun τ => S τ * T τ) = fun τ => deriv D τ - H * D τ := by
    funext τ
    rw [(hderivD τ).deriv]
    abel
  constructor
  · intro h
    have hO : D =O[𝓝 0] fun t : ℝ => t ^ (p + 1) := h
    have h0 := TROTTER.iteratedDeriv_eq_zero_of_isBigO hD hO
    have hdD : ContDiff ℝ ∞ (deriv D) := (contDiff_infty_iff_deriv.1 hD).2
    have hderivO : deriv D =O[𝓝 0] fun τ : ℝ => τ ^ p := by
      rcases p with _ | q
      · simpa using isBigO_one_of_continuous hdD.continuous
      · refine TROTTER.isBigO_of_iteratedDeriv_eq_zero hdD fun k hk => ?_
        rw [← iteratedDeriv_succ']
        exact h0 (k + 1) (by omega)
    have hHD : (fun τ => H * D τ) =O[𝓝 0] fun τ : ℝ => τ ^ p := by
      have h1 : (fun τ => H * D τ) =O[𝓝 0] D :=
        IsBigO.of_bound ‖H‖ (Eventually.of_forall fun τ => norm_mul_le _ _)
      exact h1.trans (hO.trans (isLittleO_pow_pow (by omega)).isBigO)
    rw [hReq]
    exact hderivO.sub hHD
  · intro h
    show D =O[𝓝 0] fun t : ℝ => t ^ (p + 1)
    obtain ⟨c, hc, hcw⟩ := h.exists_pos
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hcw.bound
    set K : ℝ := Real.exp (2 * ‖H‖) with hK
    refine IsBigO.of_bound (K * c) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε one_pos)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at ht
    have hDt : D t = ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * (S τ * T τ) := by
      simp only [D]
      rw [hadd t, add_sub_cancel_left]
      refine intervalIntegral.integral_congr fun τ _ => ?_
      simp only [mul_assoc]
    have hbound : ∀ τ ∈ Set.uIoc 0 t,
        ‖NormedSpace.exp ((t - τ) • H) * (S τ * T τ)‖ ≤ K * c * |t| ^ p := by
      intro τ hτ
      have hτt : |τ| ≤ |t| := by
        simpa using Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hτ)
      have hτε : dist τ 0 < ε := by
        rw [Real.dist_eq, sub_zero]; linarith
      have hR : ‖S τ * T τ‖ ≤ c * |t| ^ p := by
        have h1 := hball hτε
        rw [norm_pow, Real.norm_eq_abs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hτt p) hc.le)
      have hexp : ‖NormedSpace.exp ((t - τ) • H)‖ ≤ K := by
        refine (TROTTER.norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have : |t - τ| ≤ 2 := by
          have := abs_sub (t) (τ); linarith
        nlinarith [norm_nonneg H]
      calc ‖NormedSpace.exp ((t - τ) • H) * (S τ * T τ)‖
          ≤ ‖NormedSpace.exp ((t - τ) • H)‖ * ‖S τ * T τ‖ := norm_mul_le _ _
        _ ≤ K * (c * |t| ^ p) :=
            mul_le_mul hexp hR (norm_nonneg _) (Real.exp_pos _).le
        _ = K * c * |t| ^ p := by ring
    rw [hDt]
    calc ‖∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * (S τ * T τ)‖
        ≤ K * c * |t| ^ p * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = K * c * ‖t ^ (p + 1)‖ := by
          rw [sub_zero, norm_pow, Real.norm_eq_abs, pow_succ]; ring

/-- **`𝒯 = O(τ^p)` ⇔ `𝒮𝒯 = O(τ^p)`**: `𝒮` and `𝒮⁻¹` are bounded near `0` (the multiplication
rule). -/
theorem T_iff_R (hS : Continuous S) (hunit : ∀ t, IsUnit (S t)) (hS0 : S 0 = 1) (p : ℕ) :
    T =O[𝓝 0] (fun τ : ℝ => τ ^ p) ↔
      (fun τ => S τ * T τ) =O[𝓝 0] fun τ : ℝ => τ ^ p := by
  have hSO := isBigO_one_of_continuous hS
  have hinv : (fun τ => Ring.inverse (S τ)) =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
    have hc : ContinuousAt (fun τ => Ring.inverse (S τ)) 0 := by
      have h := NormedRing.inverse_continuousAt (1 : (Matrix ι ι ℂ)ˣ)
      rw [Units.val_one, ← hS0] at h
      exact h.comp hS.continuousAt
    exact hc.tendsto.isBigO_one ℝ
  constructor
  · intro h
    simpa using hSO.mul h
  · intro h
    have h2 := hinv.mul h
    simp only [one_mul] at h2
    refine h2.congr_left fun τ => ?_
    rw [← mul_assoc, Ring.inverse_mul_cancel _ (hunit τ), one_mul]

/-- **`ℰ = O(τ^p)` ⇔ `ℰ𝒮 = O(τ^p)`**. -/
theorem E_iff_R (hS : Continuous S) (hunit : ∀ t, IsUnit (S t)) (hS0 : S 0 = 1) (p : ℕ) :
    E =O[𝓝 0] (fun τ : ℝ => τ ^ p) ↔
      (fun τ => E τ * S τ) =O[𝓝 0] fun τ : ℝ => τ ^ p := by
  have hSO := isBigO_one_of_continuous hS
  have hinv : (fun τ => Ring.inverse (S τ)) =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
    have hc : ContinuousAt (fun τ => Ring.inverse (S τ)) 0 := by
      have h := NormedRing.inverse_continuousAt (1 : (Matrix ι ι ℂ)ˣ)
      rw [Units.val_one, ← hS0] at h
      exact h.comp hS.continuousAt
    exact hc.tendsto.isBigO_one ℝ
  constructor
  · intro h
    simpa using h.mul hSO
  · intro h
    have h2 := h.mul hinv
    simp only [mul_one] at h2
    refine h2.congr_left fun τ => ?_
    rw [mul_assoc, Ring.mul_inverse_cancel _ (hunit τ), mul_one]

/-- **Condition 1 ⇔ condition 4**: `ℳ(t) = e^{−tH}(𝒮(t) − e^{tH})` (the multiplication rule). -/
theorem isOrder_iff_M (hmul : ∀ t : ℝ, S t = NormedSpace.exp (t • H) * (1 + M t)) (p : ℕ) :
    IsOrder p S H ↔ M =O[𝓝 0] fun t : ℝ => t ^ (p + 1) := by
  have hD : ∀ t : ℝ, S t - NormedSpace.exp (t • H) = NormedSpace.exp (t • H) * M t := by
    intro t; rw [hmul t, mul_add, mul_one, add_sub_cancel_left]
  have hM : ∀ t : ℝ, M t = NormedSpace.exp ((-t) • H) * (S t - NormedSpace.exp (t • H)) := by
    intro t; rw [hD t, ← mul_assoc, exp_neg_mul_exp, one_mul]
  have he := isBigO_one_of_continuous (continuous_exp_smul H)
  have he' := isBigO_one_of_continuous ((continuous_exp_smul H).comp continuous_neg)
  constructor
  · intro h
    have h2 := he'.mul (show (fun t : ℝ => S t - NormedSpace.exp (t • H)) =O[𝓝 0]
      fun t : ℝ => t ^ (p + 1) from h)
    simp only [one_mul] at h2
    exact h2.congr_left fun t => (hM t).symm
  · intro h
    have h2 := he.mul h
    simp only [one_mul] at h2
    exact h2.congr_left fun t => (hD t).symm

/-- **The order conditions** for any `𝒮, 𝒯, ℰ, ℳ` with (36), `𝒮` smooth and `𝒯`, `ℰ`
continuous. -/
theorem orderConditions_of (hS : ContDiff ℝ ∞ S) (hT : Continuous T) (hE : Continuous E)
    (hadd : ∀ t : ℝ, S t = NormedSpace.exp (t • H) +
      ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • H) * S τ * T τ)
    (hexp : ∀ t : ℝ, S t = texp (fun τ => H + E τ) 0 t)
    (hmul : ∀ t : ℝ, S t = NormedSpace.exp (t • H) * (1 + M t)) (p : ℕ) :
    (IsOrder p S H ↔ T =O[𝓝 0] fun τ : ℝ => τ ^ p) ∧
    (IsOrder p S H ↔ E =O[𝓝 0] fun τ : ℝ => τ ^ p) ∧
    (IsOrder p S H ↔ M =O[𝓝 0] fun t : ℝ => t ^ (p + 1)) := by
  have hunit := isUnit_of_exponentiated hE hexp
  have hS0 := eq_one_of_exponentiated hE hexp
  have h1 := isOrder_iff_R hS hT hadd p
  have hRE : (fun τ => S τ * T τ) = fun τ => E τ * S τ :=
    funext (mul_T_eq hS.continuous hT hE hadd hexp)
  refine ⟨h1.trans (T_iff_R hS.continuous hunit hS0 p).symm, ?_, isOrder_iff_M hmul p⟩
  rw [hRE] at h1
  exact h1.trans (E_iff_R hS.continuous hunit hS0 p).symm

/-- **CSTWZ Theorem 9**, as printed. -/
theorem theorem9 : Theorem9 := by
  intro ι _ _ H S T E M hS hT hE _ hadd hexp hmul p
  exact orderConditions_of hS hT.continuous hE.continuous hadd hexp hmul p

/-- **Theorem 9 for the operators of Theorem 8.** -/
theorem orderConditions : OrderConditions := by
  intro ι _ _ Υ Γ a π H p
  exact orderConditions_of (contDiff_productFormula a π H) (continuous_errT a π H)
    (continuous_errE a π H) (additive_form a π H) (exponentiated_form a π H)
    (multiplicative_form a π H) p

end QCertBench.TROTTERORDER
