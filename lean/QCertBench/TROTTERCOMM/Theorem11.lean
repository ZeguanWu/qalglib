import QCertBench.TROTTERCOMM.Labels
import QCertBench.TROTTERCOMM.Statement2
import QCertBench.TROTTER.Corollary7

/-!
# TROTTERCOMM: Theorem 11 and Corollary 12

`theorem11Additive` proves the target `Statement2` (Theorem 11 for the additive error). `theorem11` and
`corollary12` prove the superseded first reading `Statement` (reading R13 in `ITEM.md`): they were written
before the scope answer, are kept so that no frozen statement is unproved, and are outside the target
(issues TC-1, TC-2).

* **The additive form** (`additive_form`): `𝒮(t) − e^{tH} = ∫₀ᵗ e^{(t−τ)H}(𝒮′(τ) − H𝒮(τ)) dτ`, by the
  fundamental theorem of calculus for `τ ↦ e^{(t−τ)H}𝒮(τ)` (CSTWZ Theorem 8.1, with
  `𝒮𝒯 = 𝒮′ − H𝒮`).
* **The additive error** (`norm_additive_le`, `norm_additive_le_antiHermitian`): with
  `‖𝒮′(τ) − H𝒮(τ)‖ ≤ Υ^{p+1} α̃_comm τ^p e^{τΥ∑‖H_γ‖}` (`norm_errF_le`) and
  `‖e^{(t−τ)H}‖ ≤ e^{(t−τ)∑‖H_γ‖}`, `‖𝒜(t)‖ ≤ (Υ^{p+1}/(p+1)) α̃_comm t^{p+1} e^{tΥ∑‖H_γ‖}`; without the
  exponential for anti-Hermitian summands.
* **The multiplicative error**: `ℳ(t) = e^{−tH}𝒮(t) − I = e^{−tH}𝒜(t)`, so `‖ℳ(t)‖ ≤ e^{t∑‖H_γ‖}‖𝒜(t)‖`,
  or `≤ ‖𝒜(t)‖` for anti-Hermitian summands (reading R7).
* **Corollary 12**: `‖𝒮(t/r)^r − e^{tH}‖ ≤ r‖𝒮(t/r) − e^{(t/r)H}‖` (item TROTTER's `norm_pow_sub_pow_le`,
  from item HYBRID) `≤ K α̃_comm t^{p+1}/r^p`, which is `≤ ε` once `r ≥ K^{1/p} α̃^{1/p} t^{1+1/p}/ε^{1/p}`.
-/

namespace QCertBench.TROTTERCOMM

open Matrix Filter Topology Asymptotics MeasureTheory Set QCertBench.HADAMARDLEMMA QCertBench.TROTTER
open scoped Matrix.Norms.L2Operator Nat

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Υ Γ : ℕ}

local notation "M" => Matrix ι ι ℂ

theorem errF_eq_deriv (L : List M) (H : M) (τ : ℝ) :
    errF L H τ = deriv (listExp L) τ - H * listExp L τ := by
  rw [errF, (hasDerivAt_listExp L τ).deriv]

theorem continuous_errF (L : List M) (H : M) : Continuous (errF L H) := by
  have h : errF L H = fun τ => deriv (listExp L) τ - H * listExp L τ :=
    funext (errF_eq_deriv L H)
  rw [h]
  exact ((contDiff_listExp L).continuous_deriv (by exact_mod_cast le_top)).sub
    (continuous_const.mul (contDiff_listExp L).continuous)

/-- **The additive form** (CSTWZ Theorem 8.1): `𝒮(t) − e^{tH} = ∫₀ᵗ e^{(t−τ)H}(𝒮′(τ) − H𝒮(τ)) dτ`. -/
theorem additive_form (L : List M) (H : M) (t : ℝ) :
    listExp L t - expPath H t = ∫ τ in (0 : ℝ)..t, expPath H (t - τ) * errF L H τ := by
  have hderiv : ∀ τ ∈ uIcc (0 : ℝ) t, HasDerivAt (fun τ => expPath H (t - τ) * listExp L τ)
      (expPath H (t - τ) * errF L H τ) τ := by
    intro τ _
    have hE : HasDerivAt (fun τ => expPath H (t - τ)) ((-1 : ℝ) • (H * expPath H (t - τ))) τ :=
      (hasDerivAt_expPath H (t - τ)).scomp τ ((hasDerivAt_id τ).const_sub t)
    convert hE.mul (hasDerivAt_listExp L τ) using 1
    have hc : H * expPath H (t - τ) = expPath H (t - τ) * H :=
      ((Commute.refl H).smul_right (t - τ)).exp_right.eq
    rw [errF, neg_one_smul, hc]
    noncomm_ring
  have hint : IntervalIntegrable (fun τ => expPath H (t - τ) * errF L H τ) volume 0 t :=
    (((contDiff_expPath H).continuous.comp (continuous_const.sub continuous_id)).mul
      (continuous_errF L H)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [expPath_zero, listExp_zero]

theorem norm_sum_le' (H : Fin Γ → M) : ‖∑ γ, H γ‖ ≤ ∑ γ, ‖H γ‖ :=
  norm_sum_le _ _

omit [Fintype ι] [DecidableEq ι] in
theorem antiHermitian_sum (H : Fin Γ → M) (hH : ∀ γ, (H γ)ᴴ = -H γ) : (∑ γ, H γ)ᴴ = -∑ γ, H γ := by
  rw [conjTranspose_sum, Finset.sum_congr rfl fun γ _ => hH γ, Finset.sum_neg_distrib]

/-- `∫₀ᵗ c τ^p dτ = c t^{p+1}/(p+1)`. -/
theorem integral_const_mul_pow (c t : ℝ) (p : ℕ) :
    ∫ τ in (0 : ℝ)..t, c * τ ^ p = c * (t ^ (p + 1) / (p + 1)) := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp

/-- **The additive error, in general**: `‖𝒜(t)‖ ≤ (Υ^{p+1}/(p+1)) α̃_comm t^{p+1} e^{tΥ∑‖H_γ‖}`. -/
theorem norm_additive_le (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ)) (H : Fin Γ → M)
    (ha : ∀ υ γ, |a υ γ| ≤ 1) {p : ℕ} (hp : 1 ≤ p)
    (h : IsOrder p (productFormula a π H) (∑ γ, H γ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
      (Υ : ℝ) ^ (p + 1) * alphaTilde H p * (t ^ (p + 1) / (p + 1)) *
        Real.exp (t * Υ * ∑ γ, ‖H γ‖) := by
  set K := ∑ γ, ‖H γ‖
  set L := pfList a π H
  have hK : 0 ≤ K := Finset.sum_nonneg fun γ _ => norm_nonneg _
  have hα : 0 ≤ alphaTilde H p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hW : (L.map fun B => ‖B‖).sum ≤ Υ * K := sum_norm_pfList_le a π H ha
  have hpt : ∀ τ ∈ Ioc (0 : ℝ) t, ‖expPath (∑ γ, H γ) (t - τ) * errF L (∑ γ, H γ) τ‖ ≤
      (Υ : ℝ) ^ (p + 1) * alphaTilde H p * Real.exp (t * Υ * K) * τ ^ p := by
    intro τ hτ
    have hτ0 : 0 ≤ τ := hτ.1.le
    have hF := norm_errF_le a π H ha hp h (fun B => ‖B‖) hτ0 (fun B _ => norm_nonneg B)
      (fun B _ u hu _ => by
        refine (norm_exp_le _).trans (le_of_eq ?_)
        rw [norm_smul, Real.norm_of_nonneg hu])
    have hE : ‖expPath (∑ γ, H γ) (t - τ)‖ ≤ Real.exp ((t - τ) * K) := by
      refine (norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le' H) (sub_nonneg.2 hτ.2)
    refine (norm_mul_le _ _).trans ((mul_le_mul hE hF (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rcases Nat.eq_zero_or_pos Υ with hΥ | hΥ
    · subst hΥ; simp
    · have hΥ1 : (1 : ℝ) ≤ Υ := by exact_mod_cast hΥ
      have hexp : Real.exp ((t - τ) * K) * Real.exp (τ * (L.map fun B => ‖B‖).sum) ≤
          Real.exp (t * Υ * K) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : (t - τ) * K ≤ (t - τ) * (Υ * K) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sub_nonneg.2 hτ.2)
        have h2 : τ * (L.map fun B => ‖B‖).sum ≤ τ * (Υ * K) := mul_le_mul_of_nonneg_left hW hτ0
        nlinarith
      calc Real.exp ((t - τ) * K) * ((Υ : ℝ) ^ (p + 1) * alphaTilde H p * τ ^ p *
            Real.exp (τ * (L.map fun B => ‖B‖).sum))
          = (Υ : ℝ) ^ (p + 1) * alphaTilde H p * τ ^ p *
              (Real.exp ((t - τ) * K) * Real.exp (τ * (L.map fun B => ‖B‖).sum)) := by ring
        _ ≤ (Υ : ℝ) ^ (p + 1) * alphaTilde H p * τ ^ p * Real.exp (t * Υ * K) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring
  rw [productFormula_eq_listExp, show NormedSpace.exp (t • ∑ γ, H γ) = expPath (∑ γ, H γ) t from rfl,
    additive_form]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall hpt)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (le_of_eq ?_)
  rw [integral_const_mul_pow]
  ring

/-- **The additive error, anti-Hermitian summands**: `‖𝒜(t)‖ ≤ (Υ^{p+1}/(p+1)) α̃_comm t^{p+1}`. -/
theorem norm_additive_le_antiHermitian (a : Fin Υ → Fin Γ → ℝ) (π : Fin Υ → Equiv.Perm (Fin Γ))
    (H : Fin Γ → M) (ha : ∀ υ γ, |a υ γ| ≤ 1) (hH : ∀ γ, (H γ)ᴴ = -H γ) {p : ℕ} (hp : 1 ≤ p)
    (h : IsOrder p (productFormula a π H) (∑ γ, H γ)) {t : ℝ} (ht : 0 ≤ t) :
    ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤
      (Υ : ℝ) ^ (p + 1) * alphaTilde H p * (t ^ (p + 1) / (p + 1)) := by
  set L := pfList a π H
  have hα : 0 ≤ alphaTilde H p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL := antiHermitian_of_mem_pfList a π H hH
  have hpt : ∀ τ ∈ Ioc (0 : ℝ) t, ‖expPath (∑ γ, H γ) (t - τ) * errF L (∑ γ, H γ) τ‖ ≤
      (Υ : ℝ) ^ (p + 1) * alphaTilde H p * τ ^ p := by
    intro τ hτ
    have hF := norm_errF_le a π H ha hp h (fun _ => 0) hτ.1.le (fun B _ => le_rfl)
      (fun B hB u _ _ => by simpa [expPath] using norm_expPath_le_one (hL B hB) u)
    simp only [List.map_const', List.sum_replicate, smul_zero, mul_zero, Real.exp_zero,
      mul_one] at hF
    have hE : ‖expPath (∑ γ, H γ) (t - τ)‖ ≤ 1 := norm_expPath_le_one (antiHermitian_sum H hH) _
    calc ‖expPath (∑ γ, H γ) (t - τ) * errF L (∑ γ, H γ) τ‖
        ≤ 1 * ((Υ : ℝ) ^ (p + 1) * alphaTilde H p * τ ^ p) :=
          (norm_mul_le _ _).trans (mul_le_mul hE hF (norm_nonneg _) zero_le_one)
      _ = _ := one_mul _
  rw [productFormula_eq_listExp, show NormedSpace.exp (t • ∑ γ, H γ) = expPath (∑ γ, H γ) t from rfl,
    additive_form]
  refine (intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall hpt)
    (Continuous.intervalIntegrable (by fun_prop) _ _)).trans (le_of_eq ?_)
  rw [integral_const_mul_pow]

/-- **CSTWZ Theorem 11 for the additive error**, (54)–(55) for `𝒜`: the target `Statement2`. -/
theorem theorem11Additive : Theorem11Additive := by
  intro p Υ hp ι _ _ Γ a π H ha h t ht
  set K := ∑ γ, ‖H γ‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun γ _ => norm_nonneg _
  have hα : 0 ≤ alphaTilde H p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  set B := (Υ : ℝ) ^ (p + 1) * alphaTilde H p * (t ^ (p + 1) / (p + 1))
  have hB : 0 ≤ B := by positivity
  have hBB : B = (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) := by
    simp only [B]; ring
  refine ⟨?_, fun hH => ?_⟩
  · refine (norm_additive_le a π H ha hp h ht).trans ?_
    have h1 : Real.exp (t * Υ * K) ≤ Real.exp (2 * t * Υ * K) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg ht (Nat.cast_nonneg Υ)) hK])
    calc B * Real.exp (t * Υ * K) ≤ (2 * B) * Real.exp (2 * t * Υ * K) :=
          mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by linarith)
      _ = _ := by rw [hBB]; ring
  · refine (norm_additive_le_antiHermitian a π H ha hH hp h ht).trans ?_
    rw [show (Υ : ℝ) ^ (p + 1) * alphaTilde H p * (t ^ (p + 1) / (p + 1)) = B from rfl, hBB]
    have := mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg Υ) (p + 1)) hp1.le) hα)
      (pow_nonneg ht (p + 1))
    linarith [show 2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) =
      2 * ((Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1)) by ring]

/-- `ℳ(t) = e^{−tH}𝒜(t)` (for the superseded first reading; issue TC-2). -/
theorem mul_error_eq (S X : M) (t : ℝ) :
    NormedSpace.exp (-t • X) * S - 1 = NormedSpace.exp (-t • X) * (S - NormedSpace.exp (t • X)) := by
  rw [mul_sub, neg_smul, exp_neg_mul_exp]

/-- **CSTWZ Theorem 11, first reading** (superseded, R13): both errors. Outside the target (TC-2). -/
theorem theorem11 : Theorem11 := by
  intro p Υ hp ι _ _ Γ a π H ha h t ht
  set K := ∑ γ, ‖H γ‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun γ _ => norm_nonneg _
  have hα : 0 ≤ alphaTilde H p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  set B := (Υ : ℝ) ^ (p + 1) * alphaTilde H p * (t ^ (p + 1) / (p + 1))
  have hB : 0 ≤ B := by positivity
  have hBB : B = (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) := by
    simp only [B]; ring
  have hA := norm_additive_le a π H ha hp h ht
  have hM : ‖NormedSpace.exp (-t • ∑ γ, H γ) * productFormula a π H t - 1‖ ≤
      ‖NormedSpace.exp (-t • ∑ γ, H γ)‖ *
        ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ := by
    rw [mul_error_eq]; exact norm_mul_le _ _
  have hEneg : ‖NormedSpace.exp (-t • ∑ γ, H γ)‖ ≤ Real.exp (t * K) := by
    refine (norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (norm_sum_le' H) ht
  refine ⟨⟨?_, ?_⟩, fun hH => ⟨?_, ?_⟩⟩
  · refine hA.trans ?_
    have h1 : Real.exp (t * Υ * K) ≤ Real.exp (2 * t * Υ * K) :=
      Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg ht (Nat.cast_nonneg Υ)) hK])
    calc B * Real.exp (t * Υ * K) ≤ (2 * B) * Real.exp (2 * t * Υ * K) :=
          mul_le_mul (by linarith) h1 (Real.exp_pos _).le (by linarith)
      _ = _ := by rw [hBB]; ring
  · refine hM.trans ?_
    rcases Nat.eq_zero_or_pos Υ with hΥ | hΥ
    · subst hΥ
      have hA0 : ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ ≤ 0 := by
        simpa using hA
      have := norm_nonneg (productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ))
      have hz : ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖ = 0 := le_antisymm hA0 this
      rw [hz, mul_zero]
      simp
    · have hΥ1 : (1 : ℝ) ≤ Υ := by exact_mod_cast hΥ
      calc ‖NormedSpace.exp (-t • ∑ γ, H γ)‖ *
            ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖
          ≤ Real.exp (t * K) * (B * Real.exp (t * Υ * K)) :=
            mul_le_mul hEneg hA (norm_nonneg _) (Real.exp_pos _).le
        _ = B * Real.exp (t * K + t * Υ * K) := by rw [Real.exp_add]; ring
        _ ≤ (2 * B) * Real.exp (2 * t * Υ * K) := by
            refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by linarith)
            nlinarith [mul_nonneg ht hK]
        _ = _ := by rw [hBB]; ring
  · refine (norm_additive_le_antiHermitian a π H ha hH hp h ht).trans ?_
    rw [show (Υ : ℝ) ^ (p + 1) * alphaTilde H p * (t ^ (p + 1) / (p + 1)) = B from rfl, hBB]
    have := mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg Υ) (p + 1)) hp1.le) hα)
      (pow_nonneg ht (p + 1))
    linarith [show 2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) =
      2 * ((Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1)) by ring]
  · refine hM.trans ?_
    have hE1 : ‖NormedSpace.exp (-t • ∑ γ, H γ)‖ ≤ 1 := by
      simpa [expPath] using norm_expPath_le_one (antiHermitian_sum H hH) (-t)
    have hA' := norm_additive_le_antiHermitian a π H ha hH hp h ht
    calc ‖NormedSpace.exp (-t • ∑ γ, H γ)‖ *
          ‖productFormula a π H t - NormedSpace.exp (t • ∑ γ, H γ)‖
        ≤ 1 * B := mul_le_mul hE1 hA' (norm_nonneg _) zero_le_one
      _ = (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) := by rw [one_mul, hBB]
      _ ≤ _ := by
          have := mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg Υ) (p + 1))
            hp1.le) hα) (pow_nonneg ht (p + 1))
          linarith [show 2 * (Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1) =
            2 * ((Υ : ℝ) ^ (p + 1) / (p + 1) * alphaTilde H p * t ^ (p + 1)) by ring]

/-- The arithmetic of (56): if `r ≥ K^{1/p} α^{1/p} t^{1+1/p}/ε^{1/p}` with `K, α, t ≥ 0`, `ε > 0`,
`r > 0`, then `K α t^{p+1}/r^p ≤ ε`. -/
theorem steps_bound' {p : ℕ} (hp : 1 ≤ p) {K α t ε r : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hε : 0 < ε) (hr : 0 < r)
    (h : K ^ ((1 : ℝ) / p) * α ^ ((1 : ℝ) / p) * t ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p) ≤ r) :
    K * α * t ^ (p + 1) / r ^ p ≤ ε := by
  have hp0 : p ≠ 0 := by omega
  set y := K * α * t ^ (p + 1) / ε with hy
  have hy0 : 0 ≤ y := by positivity
  have hX : K ^ ((1 : ℝ) / p) * α ^ ((1 : ℝ) / p) * t ^ ((1 : ℝ) + 1 / p) / ε ^ ((1 : ℝ) / p) =
      y ^ ((p : ℝ)⁻¹) := by
    have ht' : t ^ ((1 : ℝ) + 1 / p) = (t ^ (p + 1)) ^ ((p : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
      congr 1
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
      field_simp
      push_cast; ring
    rw [hy, Real.div_rpow (by positivity) hε.le, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hK hα, ht', one_div]
  rw [hX] at h
  have hpow : y ≤ r ^ p := by
    have := pow_le_pow_left₀ (by positivity) h p
    rwa [Real.rpow_inv_natCast_pow hy0 hp0] at this
  rw [div_le_iff₀ (pow_pos hr p)]
  rw [hy, div_le_iff₀ hε] at hpow
  linarith

/-- **CSTWZ Corollary 12, first reading** (superseded, R13). Outside the target (TC-1). -/
theorem corollary12 : Corollary12 := by
  intro p Υ hp
  set K : ℝ := 2 * (Υ : ℝ) ^ (p + 1) / (p + 1)
  have hK : 0 ≤ K := by positivity
  refine ⟨K ^ ((1 : ℝ) / p), fun ι _ _ Γ a π H ha hH h t ht ε hε r hr hthr => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hα : 0 ≤ alphaTilde H p := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htr : 0 ≤ t / r := div_nonneg ht hr0.le
  have hstep := ((theorem11 p Υ hp ι Γ a π H ha h (t / r) htr).2 hH).1
  have hX : productFormula a π H (t / r) ∈ unitaryGroup ι ℂ := by
    rw [productFormula_eq_listExp]
    exact listExp_mem_unitaryGroup _ (antiHermitian_of_mem_pfList a π H hH) _
  have hY : NormedSpace.exp ((t / r) • ∑ γ, H γ) ∈ unitaryGroup ι ℂ :=
    expPath_mem_unitaryGroup (antiHermitian_sum H hH) (t / r)
  rw [exp_smul_eq_pow (∑ γ, H γ) t (by omega : r ≠ 0)]
  refine (norm_pow_sub_pow_le hX hY r).trans ?_
  have hb : (r : ℝ) * ‖productFormula a π H (t / r) - NormedSpace.exp ((t / r) • ∑ γ, H γ)‖ ≤
      K * alphaTilde H p * t ^ (p + 1) / r ^ p := by
    calc (r : ℝ) * ‖productFormula a π H (t / r) - NormedSpace.exp ((t / r) • ∑ γ, H γ)‖
        ≤ r * (K * alphaTilde H p * (t / r) ^ (p + 1)) :=
          mul_le_mul_of_nonneg_left hstep hr0.le
      _ = K * alphaTilde H p * t ^ (p + 1) / r ^ p := by
          have := hr0.ne'
          rw [div_pow, pow_succ (r : ℝ) p]
          field_simp
  refine hb.trans (steps_bound' hp hK hα ht hε hr0 ?_)
  exact hthr

end QCertBench.TROTTERCOMM
