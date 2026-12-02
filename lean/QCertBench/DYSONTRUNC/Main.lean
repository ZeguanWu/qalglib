import QCertBench.DYSONTRUNC.Discrete

/-!
# DYSONTRUNC: main theorem

`statement` is the theorem of item `DYSONTRUNC`: what the proof of LW18 Lemma 5 supports
(`Statement.lean`).

* `ext H t` extends `H` from `[0, t]` to `ℝ` by clamping the time, so that `TORDERED` applies;
  every evolution on `[0, t]` is then `texp (generator (ext H t)) 0` there (`eq_texp_ext`).
* `norm_sub_le_integral`: `‖H(b) − H(a)‖ ≤ ∫_a^b ‖Ḣ‖`, LW18 (A9) (DYST-6), from Mathlib's fundamental
  theorem for a right-differentiable function with integrable derivative.
* `core`: the triangle inequality (A22), with `‖U(t) − ∑(−i)^k D_k(t)‖ ≤ ε/2` from any `K` whose tail is
  at most `ε/2`, and the discretization at most `ε/8` from the printed `M`.
-/

namespace QCertBench.DYSONTRUNC

open Matrix MeasureTheory Set Finset
open scoped Matrix.Norms.L2Operator Nat Interval
open QCertBench.TORDERED

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : ℝ → Matrix ι ι ℂ} {t : ℝ}

/-- The time clamped to `[0, t]`. -/
noncomputable def clamp (t s : ℝ) : ℝ := max 0 (min s t)

theorem clamp_mem (ht : 0 ≤ t) (s : ℝ) : clamp t s ∈ Icc 0 t :=
  ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩

theorem clamp_of_mem {s : ℝ} (hs : s ∈ Icc 0 t) : clamp t s = s := by
  rw [clamp, min_eq_left hs.2, max_eq_right hs.1]

/-- `H` extended from `[0, t]` to `ℝ`, constant outside. -/
noncomputable def ext (H : ℝ → Matrix ι ι ℂ) (t s : ℝ) : Matrix ι ι ℂ := H (clamp t s)

theorem ext_of_mem {s : ℝ} (hs : s ∈ Icc 0 t) : ext H t s = H s := by
  rw [ext, clamp_of_mem hs]

theorem continuous_ext (ht : 0 ≤ t) (hH : ContinuousOn H (Icc 0 t)) : Continuous (ext H t) :=
  hH.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) (clamp_mem ht)

theorem generator_ext_of_mem {s : ℝ} (hs : s ∈ Icc 0 t) :
    generator (ext H t) s = generator H s := by
  rw [generator, generator, ext_of_mem hs]

theorem isEvolutionOn_ext {U : ℝ → Matrix ι ι ℂ} :
    IsEvolutionOn (ext H t) t U ↔ IsEvolutionOn H t U := by
  refine and_congr_right fun _ => forall₂_congr fun s hs => ?_
  rw [generator_ext_of_mem hs]

/-- For `H` continuous on `ℝ`, `texp (generator H) 0` is an evolution on `[0, t]`. -/
theorem agreesWithTexp : AgreesWithTexp ι := by
  intro H t hH
  have hG := continuous_generator hH
  refine ⟨texp_self hG 0, fun s _ => ?_⟩
  simpa using (hasDerivAt_texp hG 0 s).hasDerivWithinAt

/-- Every evolution on `[0, t]` is the `texp` of the clamped generator there. -/
theorem eq_texp_ext (ht : 0 ≤ t) (hH : ContinuousOn H (Icc 0 t)) {U : ℝ → Matrix ι ι ℂ}
    (hU : IsEvolutionOn H t U) {s : ℝ} (hs : s ∈ Icc 0 t) :
    U s = texp (generator (ext H t)) 0 s := by
  have hU' := isEvolutionOn_ext.2 hU
  exact eq_texp_of_solvesOn (continuous_generator (continuous_ext ht hH)) ⟨le_rfl, ht⟩ hU'.1 hU'.2 s hs

theorem evolutionExistsUnique : EvolutionExistsUnique ι := by
  intro H t ht hH
  refine ⟨⟨_, isEvolutionOn_ext.1 (agreesWithTexp _ t (continuous_ext ht hH))⟩, ?_⟩
  intro U V hU hV s hs
  rw [eq_texp_ext ht hH hU hs, eq_texp_ext ht hH hV hs]

/-- LW18 (A9): `‖H(b) − H(a)‖ ≤ ∫_a^b ‖Ḣ‖`. -/
theorem norm_sub_le_integral (hR : Regular H t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t) :
    ‖H b - H a‖ ≤ ∫ r in a..b, ‖derivWithin H (Icc 0 t) r‖ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hsub : Icc a b ⊆ Icc 0 t := Icc_subset_Icc ha hb
  have hIoo : Ioo a b ⊆ Ioo 0 t := Ioo_subset_Ioo ha hb
  have ht : 0 ≤ t := ha.trans (hab.trans hb)
  have hd : ∀ x ∈ Ioo a b, HasDerivAt H (derivWithin H (Icc 0 t) x) x := fun x hx =>
    ((hR.1 x (hsub (Ioo_subset_Icc_self hx))).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds (hIoo hx).1 (hIoo hx).2)
  have hnorm : IntervalIntegrable (fun r => ‖derivWithin H (Icc 0 t) r‖) volume a b := by
    refine hR.2.mono_set ?_
    rw [uIcc_of_le hab, uIcc_of_le ht]
    exact hsub
  have hmeas : AEStronglyMeasurable (derivWithin H (Icc 0 t)) (volume.restrict (Ioc a b)) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine (aestronglyMeasurable_deriv H _).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hd x hx).deriv
  have hint : IntervalIntegrable (derivWithin H (Icc 0 t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrable_norm_iff hmeas).1 ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hnorm)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hR.1.continuousOn.mono hsub) (fun x hx => (hd x hx).hasDerivWithinAt) hint
  rw [← hftc]
  exact intervalIntegral.norm_integral_le_integral_norm hab

theorem norm_le_maxNorm (hH : ContinuousOn H (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖H s‖ ≤ maxNorm H t :=
  le_csSup ((isCompact_Icc.image_of_continuousOn hH.norm).bddAbove) ⟨s, hs, rfl⟩

/-- The statement's `B_k` is the grid sum of the clamped `H`. -/
theorem discreteB_eq_gridB (ht : 0 ≤ t) {M : ℕ} (hM : 0 < M) (k : ℕ) :
    discreteB H t M k = gridB (ext H t) (t / M) k M := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  unfold discreteB gridB
  refine Finset.sum_congr rfl fun s hs => ?_
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have hmM : m < M := Finset.mem_range.1 ((Finset.mem_powersetCard.1 hs).1 ((Finset.mem_sort _).1 hm))
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM.le
  have hmem : (m : ℝ) * (t / M) ∈ Icc 0 t := by
    refine ⟨by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ hM', mul_comm t]
    exact mul_le_mul_of_nonneg_right hmM' ht
  rw [ext_of_mem hmem, mul_div_assoc]

theorem real_smul_eq (x : ℝ) (A : Matrix ι ι ℂ) : ((x : ℂ)) • A = x • A := by
  ext i j
  simp

/-- `∑_{k≤K} (−i)^k D_k(t)` minus the truncated series is at most `∑_{k≤K} e_k(M)`. -/
theorem norm_S_sub_truncated_le (ht : 0 ≤ t) {M : ℕ} (hM : 0 < M) (K : ℕ) :
    ‖S (ext H t) (K + 1) t - truncatedSeries H t M K‖ ≤
      ∑ k ∈ range (K + 1), err (ext H t) (t / M) k M := by
  have hM' : (M : ℝ) ≠ 0 := (Nat.cast_pos.2 hM).ne'
  have htM : (M : ℝ) * (t / M) = t := by field_simp
  have heq : S (ext H t) (K + 1) t - truncatedSeries H t M K =
      ∑ k ∈ range (K + 1), (-Complex.I) ^ k •
        (D (ext H t) k ((M : ℝ) * (t / M)) - ((t / M) ^ k : ℝ) • gridB (ext H t) (t / M) k M) := by
    rw [S, truncatedSeries, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [discreteB_eq_gridB ht hM, smul_sub, htM, mul_pow, mul_smul, ← real_smul_eq]
    push_cast
    rfl
  rw [heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
  rfl

/-- **The core**: LW18 (A22), for any `K` with `1 ≤ K` whose tail is at most `ε/2`. -/
theorem core (ht : 0 ≤ t) (hR : Regular H t) {ε : ℝ} (hε : 0 < ε) {K M : ℕ}
    (hxlog : maxNorm H t * t ≤ Real.log 2) (hK1 : 1 ≤ K)
    (htail : expTail (K + 1) (maxNorm H t * t) ≤ ε / 2) (hM : MBound H t ε K M)
    {U : ℝ → Matrix ι ι ℂ} (hU : IsEvolutionOn H t U) :
    ‖U t - truncatedSeries H t M K‖ ≤ ε := by
  have hHc : ContinuousOn H (Icc 0 t) := hR.1.continuousOn
  have hc : Continuous (ext H t) := continuous_ext ht hHc
  have h0t : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht⟩
  have htt : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
  set α := maxNorm H t with hαdef
  have hα0 : 0 ≤ α := (norm_nonneg _).trans (norm_le_maxNorm hHc h0t)
  have hα : ∀ s ∈ Icc 0 t, ‖ext H t s‖ ≤ α := fun s hs => by
    rw [ext_of_mem hs]
    exact norm_le_maxNorm hHc hs
  -- the number of grid points
  have hMK : (K : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans hM
  have hM1 : (1 : ℝ) ≤ M := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    nlinarith
  have hM0 : 0 < M := by
    have : (0 : ℝ) < M := by linarith
    exact_mod_cast this
  have hMpos : (0 : ℝ) < M := by linarith
  set Δ := t / M with hΔdef
  have hΔ : 0 ≤ Δ := by positivity
  have hMΔ : (M : ℝ) * Δ = t := by rw [hΔdef]; field_simp
  -- the variation of `H`
  let V : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, ‖derivWithin H (Icc 0 t) r‖
  have hint : ∀ s ∈ Icc 0 t, IntervalIntegrable (fun r => ‖derivWithin H (Icc 0 t) r‖) volume 0 s := by
    intro s hs
    refine hR.2.mono_set ?_
    rw [uIcc_of_le hs.1, uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl hs.2
  have hV : ∀ a b, 0 ≤ a → a ≤ b → b ≤ t → ‖ext H t b - ext H t a‖ ≤ V b - V a := by
    intro a b ha hab hb
    have hamem : a ∈ Icc 0 t := ⟨ha, hab.trans hb⟩
    have hbmem : b ∈ Icc 0 t := ⟨ha.trans hab, hb⟩
    rw [ext_of_mem hamem, ext_of_mem hbmem]
    have := norm_sub_le_integral hR ha hab hb
    rw [← intervalIntegral.integral_interval_sub_left (hint b hbmem) (hint a hamem)] at this
    exact this
  set T := ∫ r in (0 : ℝ)..t, ‖derivWithin H (Icc 0 t) r‖ with hT
  have hT0 : 0 ≤ T := intervalIntegral.integral_nonneg ht fun _ _ => norm_nonneg _
  have hTavg : T = t * avgDeriv H t := by
    rcases eq_or_lt_of_le ht with h | h
    · rw [hT, ← h]
      simp
    · rw [avgDeriv, ← hT]
      field_simp
  -- the two errors
  have h1 : ‖texp (generator (ext H t)) 0 t - S (ext H t) (K + 1) t‖ ≤ ε / 2 :=
    (norm_texp_sub_le hc hα hα0 (K + 1) t htt).trans htail
  have h2 := norm_S_sub_truncated_le (H := H) ht hM0 K
  have h3 := sum_error_le (V := V) hc hα hα0 hV hΔ (K + 1) M hMΔ.le
  rw [hMΔ] at h3
  have hVt : V t - V 0 = T := by simp [V, hT]
  rw [hVt] at h3
  -- the printed `M`
  set Q := t * (T + t * α ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hMbound : 16 * Q ≤ M * ε := by
    have h4 : 16 * t ^ 2 / ε * (avgDeriv H t + α ^ 2) ≤ M := (le_max_left _ _).trans hM
    have h5 : Q = t ^ 2 * (avgDeriv H t + α ^ 2) := by
      rw [hQ, hTavg]
      ring
    have h6 : 16 * t ^ 2 / ε * (avgDeriv H t + α ^ 2) = 16 * Q / ε := by
      rw [h5]
      ring
    rw [h6, div_le_iff₀ hε] at h4
    exact h4
  have hexp : Real.exp (α * t) ≤ 2 := by
    have := Real.exp_le_exp.2 hxlog
    rwa [Real.exp_log (by norm_num)] at this
  have hQM : Δ * T + M * (α ^ 2 * Δ ^ 2) = Q / M := by
    rw [hQ, hΔdef]
    field_simp
  have hQMle : Q / M ≤ ε / 16 := by
    rw [div_le_iff₀ hMpos]
    linarith
  have h7 : Real.exp (α * t) * (Δ * T + M * (α ^ 2 * Δ ^ 2)) ≤ ε / 8 := by
    rw [hQM]
    have hQM0 : 0 ≤ Q / M := by positivity
    calc Real.exp (α * t) * (Q / M) ≤ 2 * (ε / 16) :=
          mul_le_mul hexp hQMle hQM0 (by norm_num)
      _ = ε / 8 := by ring
  rw [eq_texp_ext ht hHc hU htt]
  have htri := norm_sub_le_norm_sub_add_norm_sub (texp (generator (ext H t)) 0 t)
    (S (ext H t) (K + 1) t) (truncatedSeries H t M K)
  linarith

theorem lemma5Corrected : Lemma5Corrected ι := by
  intro H t ε K M ht hR hε hε2 hx hK hM U hU
  subst hK
  have hHc := hR.1.continuousOn
  have hα0 : 0 ≤ maxNorm H t := (norm_nonneg _).trans (norm_le_maxNorm hHc ⟨le_rfl, ht⟩)
  obtain ⟨h1, h2⟩ := expTail_correctedK_le hε hε2 (mul_nonneg hα0 ht) hx
  exact core ht hR hε hx h1 h2 hM hU

theorem lemma5ShortTime : Lemma5ShortTime ι := by
  intro H t ε K M ht hR hε hε2 hx hK hM U hU
  subst hK
  have hHc := hR.1.continuousOn
  have hα0 : 0 ≤ maxNorm H t := (norm_nonneg _).trans (norm_le_maxNorm hHc ⟨le_rfl, ht⟩)
  have hx0 : 0 ≤ maxNorm H t * t := mul_nonneg hα0 ht
  obtain ⟨h1, h2⟩ := expTail_printedK_le hε hε2 hx0 hx
  have hxlog : maxNorm H t * t ≤ Real.log 2 := by
    have he := Real.exp_one_gt_d9
    have hl := Real.log_two_gt_d9
    have : maxNorm H t * t * 2.7 ≤ maxNorm H t * t * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    linarith
  exact core ht hR hε hxlog h1 h2 hM hU

/-- **The main theorem of item `DYSONTRUNC`.** -/
theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨lemma5Corrected, lemma5ShortTime, evolutionExistsUnique, agreesWithTexp⟩

end QCertBench.DYSONTRUNC
