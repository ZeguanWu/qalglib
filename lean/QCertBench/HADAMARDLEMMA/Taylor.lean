import QCertBench.HADAMARDLEMMA.Statement

/-!
# HADAMARDLEMMA: Taylor's theorem for a conjugation, and KLLR17 Lemma 19

In a real Banach algebra, `conjPath A X u = e^{uA} X e^{−uA}`:
* `hasDerivAt_conjPath`: `(d/du) e^{uA}Xe^{−uA} = e^{uA} ad_A(X) e^{−uA}` (KLLR17 (90));
* `iteratedDeriv_conjPath`: `(dⁿ/duⁿ) e^{uA}Xe^{−uA} = e^{uA} ad_A^n(X) e^{−uA}` (KLLR17 (91));
* `taylor_conjPath`: Taylor's theorem with integral remainder,
  `e^{τA}Xe^{−τA} = ∑_{n≤m} (τⁿ/n!) ad_A^n(X) + ∫₀^τ ((τ−u)^m/m!) e^{uA} ad_A^{m+1}(X) e^{−uA} du`
  (CSTWZ19 (38)–(39)), proved by the fundamental theorem of calculus for the telescoping sum
  `∑_{n≤m} ((τ−u)ⁿ/n!) e^{uA} ad_A^n(X) e^{−uA}`;
* `tendsto_taylor_conjPath`: the remainder tends to `0`, so the Taylor series converges to
  `e^{τA}Xe^{−τA}` (the step KLLR17 (93) leaves unargued);
* `hasSum_conjPath`, `conjPath_eq_exp_ad`: the series sums to `e^{τA}Xe^{−τA} = e^{ad_{τA}}(X)`;
* `lemma19`: KLLR17 Lemma 19 with (89)–(93).
-/

namespace QCertBench.HADAMARDLEMMA

open Filter Topology Set
open scoped Nat ContDiff

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

theorem ad_apply' (A X : 𝔸) : ad A X = A * X - X * A := by
  simp [ad]

theorem clm_mul_apply (f g : 𝔸 →L[ℝ] 𝔸) (X : 𝔸) : (f * g) X = f (g X) := rfl

theorem ad_pow_succ_apply (A X : 𝔸) (n : ℕ) : (ad A ^ (n + 1)) X = ad A ((ad A ^ n) X) := by
  rw [pow_succ', clm_mul_apply]

theorem ad_smul_apply (t : ℝ) (A X : 𝔸) : ad (t • A) X = t • ad A X := by
  simp [ad_apply', smul_sub]

theorem ad_pow_smul (t : ℝ) (A X : 𝔸) : ∀ n : ℕ, (ad (t • A) ^ n) X = t ^ n • (ad A ^ n) X
  | 0 => by simp
  | n + 1 => by
    rw [ad_pow_succ_apply, ad_pow_smul t A X n, ad_smul_apply, map_smul, ad_pow_succ_apply,
      smul_smul, pow_succ']

theorem bracketN_eq (A B : 𝔸) : ∀ n, bracketN A B n = (ad A ^ n) B
  | 0 => by simp [bracketN]
  | n + 1 => by
    rw [bracketN, bracketN_eq A B n, Ring.lie_def, ad_pow_succ_apply, ad_apply']

theorem conjPath_zero (A X : 𝔸) : conjPath A X 0 = X := by
  simp [conjPath]

theorem norm_conjPath_le (A X : 𝔸) (u : ℝ) :
    ‖conjPath A X u‖ ≤ ‖NormedSpace.exp (u • A)‖ * ‖NormedSpace.exp (-(u • A))‖ * ‖X‖ := by
  unfold conjPath
  calc ‖NormedSpace.exp (u • A) * X * NormedSpace.exp (-(u • A))‖
      ≤ ‖NormedSpace.exp (u • A)‖ * ‖X‖ * ‖NormedSpace.exp (-(u • A))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by ring

variable [CompleteSpace 𝔸]

theorem hasDerivAt_exp_smul (A : 𝔸) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t :=
  hasDerivAt_exp_smul_const' A t

/-- KLLR17 (90) for any `X`: `(d/du) e^{uA}Xe^{−uA} = e^{uA} ad_A(X) e^{−uA}`. -/
theorem hasDerivAt_conjPath (A X : 𝔸) (t : ℝ) :
    HasDerivAt (conjPath A X) (conjPath A (ad A X) t) t := by
  have h1 := (hasDerivAt_exp_smul A t).mul_const X
  have h2 : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • -A))
      (NormedSpace.exp (t • -A) * -A) t := hasDerivAt_exp_smul_const (-A) t
  have h3 := h1.fun_mul h2
  have hf : conjPath A X = fun u : ℝ =>
      NormedSpace.exp (u • A) * X * NormedSpace.exp (u • -A) := by
    funext u; simp [conjPath, smul_neg]
  rw [hf]
  convert h3 using 1
  have hc1 : A * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A :=
    (((Commute.refl A).smul_right t).exp_right).eq
  have hc2 : NormedSpace.exp (t • -A) * -A = -A * NormedSpace.exp (t • -A) :=
    (((Commute.refl (-A)).smul_right t).exp_right).eq.symm
  rw [hc1, hc2]
  simp only [conjPath, ad_apply', smul_neg]
  noncomm_ring

theorem continuous_conjPath (A X : 𝔸) : Continuous (conjPath A X) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_conjPath A X t).continuousAt

theorem deriv_conjPath (A X : 𝔸) : deriv (conjPath A X) = conjPath A (ad A X) :=
  funext fun t => (hasDerivAt_conjPath A X t).deriv

/-- KLLR17 (91) for any `X`: `(dⁿ/duⁿ) e^{uA}Xe^{−uA} = e^{uA} ad_A^n(X) e^{−uA}`. -/
theorem iteratedDeriv_conjPath (A X : 𝔸) :
    ∀ n : ℕ, iteratedDeriv n (conjPath A X) = conjPath A ((ad A ^ n) X)
  | 0 => by simp
  | n + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_conjPath A X n, deriv_conjPath, ad_pow_succ_apply]

theorem contDiff_conjPath (A X : 𝔸) : ContDiff ℝ ∞ (conjPath A X) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m _
  rw [iteratedDeriv_conjPath]
  exact fun t => (hasDerivAt_conjPath A _ t).differentiableAt

/-- The telescoping sum `∑_{n≤m} ((τ−u)ⁿ/n!) e^{uA} ad_A^n(X) e^{−uA}` of the proof of
`taylor_conjPath`. -/
noncomputable def taylorSum (A X : 𝔸) (τ : ℝ) (m : ℕ) (u : ℝ) : 𝔸 :=
  ∑ n ∈ Finset.range (m + 1), ((τ - u) ^ n / n !) • conjPath A ((ad A ^ n) X) u

theorem hasDerivAt_taylorSum (A X : 𝔸) (τ : ℝ) :
    ∀ (m : ℕ) (u : ℝ), HasDerivAt (taylorSum A X τ m)
      (((τ - u) ^ m / m !) • conjPath A ((ad A ^ (m + 1)) X) u) u
  | 0, u => by
    have h := hasDerivAt_conjPath A X u
    have hf : taylorSum A X τ 0 = conjPath A X := by
      funext v; simp [taylorSum]
    rw [hf]
    simpa [pow_one] using h
  | m + 1, u => by
    have ih := hasDerivAt_taylorSum A X τ m u
    have hc : HasDerivAt (fun v : ℝ => (τ - v) ^ (m + 1) / ((m + 1)! : ℝ))
        (((m + 1 : ℕ) : ℝ) * (τ - u) ^ m * (-1) / ((m + 1)! : ℝ)) u := by
      have := (((hasDerivAt_id u).const_sub τ).pow (m + 1)).div_const ((m + 1)! : ℝ)
      simpa using this
    have hg := hc.smul (hasDerivAt_conjPath A ((ad A ^ (m + 1)) X) u)
    have hsum := ih.add hg
    have hf : taylorSum A X τ (m + 1) = fun v => taylorSum A X τ m v +
        ((τ - v) ^ (m + 1) / ((m + 1)! : ℝ)) • conjPath A ((ad A ^ (m + 1)) X) v := by
      funext v; simp [taylorSum, Finset.sum_range_succ]
    rw [hf]
    convert hsum using 1
    rw [← ad_pow_succ_apply]
    have hm : ((m + 1 : ℕ) : ℝ) * (τ - u) ^ m * (-1) / ((m + 1)! : ℝ) = -((τ - u) ^ m / m !) := by
      rw [Nat.factorial_succ]; push_cast
      field_simp
    rw [hm, neg_smul]
    abel

/-- Taylor's theorem with integral remainder for `u ↦ e^{uA}Xe^{−uA}` (CSTWZ19 (38)–(39), with
`m = p − 1`): `e^{τA}Xe^{−τA} = ∑_{n≤m} (τⁿ/n!) ad_A^n(X)
  + ∫₀^τ ((τ−u)^m/m!) e^{uA} ad_A^{m+1}(X) e^{−uA} du`. -/
theorem taylor_conjPath (A X : 𝔸) (m : ℕ) (τ : ℝ) :
    conjPath A X τ = ∑ n ∈ Finset.range (m + 1), (τ ^ n / n !) • (ad A ^ n) X +
      ∫ u in (0 : ℝ)..τ, ((τ - u) ^ m / m !) • conjPath A ((ad A ^ (m + 1)) X) u := by
  have hint : IntervalIntegrable
      (fun u => ((τ - u) ^ m / m !) • conjPath A ((ad A ^ (m + 1)) X) u) MeasureTheory.volume 0 τ := by
    apply Continuous.intervalIntegrable
    exact ((continuous_const.sub continuous_id).pow m |>.div_const _).smul (continuous_conjPath _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_taylorSum A X τ m u) hint]
  have hτ : taylorSum A X τ m τ = conjPath A X τ := by
    simp [taylorSum, Finset.sum_range_succ']
  have h0 : taylorSum A X τ m 0 = ∑ n ∈ Finset.range (m + 1), (τ ^ n / n !) • (ad A ^ n) X := by
    simp [taylorSum, conjPath_zero]
  rw [hτ, h0]
  abel

omit [CompleteSpace 𝔸] in
/-- `‖ad_A^n(X)‖ ≤ ‖ad_A‖ⁿ ‖X‖`. -/
theorem norm_ad_pow_le (A X : 𝔸) : ∀ n : ℕ, ‖(ad A ^ n) X‖ ≤ ‖ad A‖ ^ n * ‖X‖
  | 0 => by simp
  | n + 1 => by
    rw [ad_pow_succ_apply]
    calc ‖ad A ((ad A ^ n) X)‖ ≤ ‖ad A‖ * ‖(ad A ^ n) X‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖ad A‖ * (‖ad A‖ ^ n * ‖X‖) :=
        mul_le_mul_of_nonneg_left (norm_ad_pow_le A X n) (norm_nonneg _)
      _ = ‖ad A‖ ^ (n + 1) * ‖X‖ := by ring

/-- The Taylor series of `u ↦ e^{uA}Xe^{−uA}` at `0` converges to it at every `τ`: the integral
remainder is at most `M ‖ad_A‖ ‖X‖ |τ| (|τ| ‖ad_A‖)^m / m!`, with
`M = sup_{u ∈ [0, τ]} ‖e^{uA}‖ ‖e^{−uA}‖`. -/
theorem tendsto_taylor_conjPath (A X : 𝔸) (τ : ℝ) :
    Tendsto (fun m => ∑ n ∈ Finset.range m, (τ ^ n / n !) • (ad A ^ n) X) atTop
      (𝓝 (conjPath A X τ)) := by
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := τ)).exists_bound_of_continuousOn
    (f := fun u : ℝ => ‖NormedSpace.exp (u • A)‖ * ‖NormedSpace.exp (-(u • A))‖)
    (by
      apply Continuous.continuousOn
      have he : Continuous fun u : ℝ => NormedSpace.exp (u • A) :=
        continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul A t).continuousAt
      have he' : Continuous fun u : ℝ => NormedSpace.exp (-(u • A)) := by
        have : Continuous fun u : ℝ => NormedSpace.exp (u • -A) :=
          continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul (-A) t).continuousAt
        simpa [smul_neg] using this
      exact he.norm.mul he'.norm)
  set K := ‖ad A‖
  -- the remainder after the terms `n ≤ m`
  set R : ℕ → 𝔸 := fun m =>
    ∫ u in (0 : ℝ)..τ, ((τ - u) ^ m / m !) • conjPath A ((ad A ^ (m + 1)) X) u
  have hR : ∀ m, ‖R m‖ ≤ M * K * ‖X‖ * |τ| * ((|τ| * K) ^ m / m !) := by
    intro m
    have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) τ,
        ‖((τ - u) ^ m / m !) • conjPath A ((ad A ^ (m + 1)) X) u‖ ≤
          |τ| ^ m / m ! * (M * (K ^ (m + 1) * ‖X‖)) := by
      intro u hu
      have hu' : u ∈ Set.uIcc (0 : ℝ) τ := Set.uIoc_subset_uIcc hu
      have hτu : |τ - u| ≤ |τ| := by
        rcases Set.mem_uIcc.1 hu' with h | h
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hMu : ‖NormedSpace.exp (u • A)‖ * ‖NormedSpace.exp (-(u • A))‖ ≤ M := by
        have := hM u hu'
        rwa [Real.norm_of_nonneg (by positivity)] at this
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
      apply mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hτu m)
        (by positivity)) _ (norm_nonneg _) (by positivity)
      calc ‖conjPath A ((ad A ^ (m + 1)) X) u‖
          ≤ ‖NormedSpace.exp (u • A)‖ * ‖NormedSpace.exp (-(u • A))‖ *
              ‖(ad A ^ (m + 1)) X‖ := norm_conjPath_le _ _ _
        _ ≤ M * (K ^ (m + 1) * ‖X‖) :=
          mul_le_mul hMu (norm_ad_pow_le A X (m + 1)) (norm_nonneg _)
            ((by positivity : (0 : ℝ) ≤ _).trans hMu)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    calc ‖R m‖ ≤ |τ| ^ m / m ! * (M * (K ^ (m + 1) * ‖X‖)) * |τ - 0| := this
      _ = M * K * ‖X‖ * |τ| * ((|τ| * K) ^ m / m !) := by
        rw [sub_zero, mul_pow, pow_succ]; ring
  have hR0 : Tendsto (fun m => R m) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun m : ℕ => M * K * ‖X‖ * |τ| * ((|τ| * K) ^ m / m !)) atTop (𝓝 0) := by
      simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (|τ| * K)).const_mul
        (M * K * ‖X‖ * |τ|)
    exact squeeze_zero (fun m => norm_nonneg _) hR hlim
  have hS : (fun m => ∑ n ∈ Finset.range (m + 1), (τ ^ n / n !) • (ad A ^ n) X) =
      fun m => conjPath A X τ - R m := by
    funext m; rw [taylor_conjPath A X m τ]; abel
  have h1 : Tendsto (fun m => ∑ n ∈ Finset.range (m + 1), (τ ^ n / n !) • (ad A ^ n) X) atTop
      (𝓝 (conjPath A X τ)) := by
    rw [hS]; simpa using (tendsto_const_nhds (x := conjPath A X τ)).sub hR0
  exact (tendsto_add_atTop_iff_nat 1).1 h1

/-- `e^{ad_A} = ∑ (1/n!) ad_A^n`, evaluated at `X`: Mathlib's exponential series in the Banach
algebra `𝔸 →L[ℝ] 𝔸`. -/
theorem hasSum_exp_ad (A X : 𝔸) :
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • (ad A ^ n) X) (NormedSpace.exp (ad A) X) := by
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (ad A)).mapL
    (ContinuousLinearMap.apply ℝ 𝔸 X)
  simpa using h

/-- KLLR17 (93): `e^{τA}Xe^{−τA} = e^{ad_{τA}}(X)`, and the series `∑ (τⁿ/n!) ad_A^n(X)` sums
to it. -/
theorem conjPath_eq_exp_ad (A X : 𝔸) (τ : ℝ) :
    conjPath A X τ = NormedSpace.exp (ad (τ • A)) X := by
  have h := (hasSum_exp_ad (τ • A) X).tendsto_sum_nat
  have h' : (fun m => ∑ n ∈ Finset.range m, ((n ! : ℝ)⁻¹) • (ad (τ • A) ^ n) X) =
      fun m => ∑ n ∈ Finset.range m, (τ ^ n / n !) • (ad A ^ n) X := by
    funext m
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ad_pow_smul, smul_smul]; congr 1; ring
  rw [h'] at h
  exact tendsto_nhds_unique (tendsto_taylor_conjPath A X τ) h

theorem hasSum_conjPath (A X : 𝔸) (τ : ℝ) :
    HasSum (fun n : ℕ => ((n ! : ℝ)⁻¹) • (ad (τ • A) ^ n) X) (conjPath A X τ) := by
  rw [conjPath_eq_exp_ad]; exact hasSum_exp_ad _ _

omit [CompleteSpace 𝔸] in
theorem bracketN_smul (t : ℝ) (A B : 𝔸) : ∀ n, t ^ n • bracketN A B n = bracketN (t • A) B n
  | 0 => by simp [bracketN]
  | n + 1 => by
    rw [bracketN, bracketN, ← bracketN_smul t A B n, Ring.lie_def, Ring.lie_def, pow_succ]
    simp only [smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul]
    ring_nf

end QCertBench.HADAMARDLEMMA

namespace QCertBench.HADAMARDLEMMA

open scoped Nat

/-- **KLLR17 Lemma 19** with (89)–(93). -/
theorem lemma19 : Lemma19 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro 𝔸 _ _ _ A B
    have h := hasSum_conjPath A B 1
    have he := conjPath_eq_exp_ad A B 1
    simp only [conjPath, one_smul] at h he
    exact ⟨he, h⟩
  · intro 𝔸 _ _ _ A B t
    refine ⟨?_, ?_⟩
    · convert hasDerivAt_conjPath A B t using 1
      simp only [conjPath, ad_apply']
      noncomm_ring
    · rw [Ring.lie_def]; noncomm_ring
  · intro 𝔸 _ _ _ A B
    refine ⟨contDiff_conjPath A B, fun n t => ?_⟩
    rw [iteratedDeriv_conjPath, bracketN_eq]; rfl
  · intro 𝔸 _ _ _ A B n
    rw [iteratedDeriv_conjPath, conjPath_zero, bracketN_eq]
    exact ⟨rfl, rfl⟩
  · intro 𝔸 _ _ _ A B t
    refine ⟨?_, fun n => ⟨bracketN_smul t A B n, bracketN_eq _ _ n⟩, hasSum_conjPath A B t,
      conjPath_eq_exp_ad A B t⟩
    convert hasSum_conjPath A B t using 1
    funext n
    rw [iteratedDeriv_conjPath, conjPath_zero, ad_pow_smul, smul_smul]

end QCertBench.HADAMARDLEMMA
