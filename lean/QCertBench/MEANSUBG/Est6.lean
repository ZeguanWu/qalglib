import QCertBench.MEANSUBG.Draw

/-!
# MEANSUBG: Problem 6 (KO Lemma 4.6) and the median of repeated runs

* `problem6`: one draw `m` misses `μ` by more than `2σ_bound` with probability at most `1/4`
  (Chebyshev); otherwise `y'' = (y − m)/(4σ_bound)` has `s''² ≤ 5/16 ≤ 1` ((79)), so Problem 3's
  algorithm misses `μ''` by more than `1/(4n)` with probability at most `1/3`, and the median of
  54 runs does so with probability at most `exp(−3) ≤ 1/12` (item MEDIAN's tail bound). In all,
  failure at most `1/4 + 1/12 = 1/3`, with `2 + 54 · 4n C₃` calls.
* `medianBoost`: item MEDIAN's powering lemma on `t` runs of Problem 6's algorithm.
-/

namespace QCertBench.MEANSUBG

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS QCertBench.KODIST
  QCertBench.ADAPTIVE QCertBench.ADAPTIVE.Alg Matrix MeasureTheory

noncomputable section

variable {a g b c : ℕ}

lemma isMedian_medianOf {t : ℕ} (xs : Fin t → ℝ) : MEDIAN.IsMedian xs (medianOf xs) := by
  unfold medianOf
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd (exists_isMedian' xs) h

lemma exp_neg_three_le : Real.exp (-3) ≤ 1 / 12 := by
  have h1 := Real.exp_one_gt_d9
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h5 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have h4 : (12 : ℝ) ≤ Real.exp 3 := by
    rw [h3]
    norm_num at h5
    linarith
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h4

/-- Problem 3's algorithm costs at most `C/ε`, for every decoding. -/
lemma est3_cost : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (ε : ℝ), 0 < ε →
    ((est3 a g b c dec 24 ε).maxQueries : ℝ) ≤ C / ε := by
  obtain ⟨C2, hC2, hT⟩ := testAlg_cost
  refine ⟨C2 * 6920, by positivity, fun a g b c dec ε hε => ?_⟩
  have h := search_cost dec hε hC2 (hT a g b c dec) (searchStages ε) (-1) 1 (by norm_num)
    (by norm_num)
  exact le_trans h (pot_costH_le hC2 hε _)

/-- Failure from success: `P(r < |x − μ|) ≤ 1 − P(|x − μ| ≤ r)`. -/
lemma fail_le_of_success {ι : Type} {size : ι → ℕ} {acc : ι → Access} {U : ∀ i, Op (size i)}
    (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (A : Alg ι size acc ℝ) (μ r : ℝ) :
    A.probOf U (fun x => r < |x - μ|) ≤ 1 - A.probOf U (fun x => |x - μ| ≤ r) := by
  have hsum := probOf_add_not hU (fun x => r < |x - μ|) A
  have hmono := probOf_mono (U := U) (fun x => |x - μ| ≤ r) (fun x => ¬ r < |x - μ|)
    (fun x hx => not_lt.2 hx) A
  calc A.probOf U (fun x => r < |x - μ|)
      = 1 - A.probOf U (fun b => ¬ (fun x => r < |x - μ|) b) := eq_sub_of_add_eq hsum
    _ ≤ 1 - A.probOf U (fun x => |x - μ| ≤ r) := sub_le_sub_left hmono 1

/-- Success from failure: `P(|x − μ| ≤ r) ≥ 1 − P(r < |x − μ|)`. -/
lemma success_of_fail {ι : Type} {size : ι → ℕ} {acc : ι → Access} {U : ∀ i, Op (size i)}
    (hU : ∀ i, U i ∈ unitaryGroup (Qubits (size i)) ℂ) (A : Alg ι size acc ℝ) (μ r : ℝ) :
    1 - A.probOf U (fun x => r < |x - μ|) ≤ A.probOf U (fun x => |x - μ| ≤ r) := by
  have hsum := probOf_add_not hU (fun x => |x - μ| ≤ r) A
  have hmono := probOf_mono (U := U) (fun x => ¬ |x - μ| ≤ r) (fun x => r < |x - μ|)
    (fun x hx => not_le.1 hx) A
  calc 1 - A.probOf U (fun x => r < |x - μ|)
      ≤ 1 - A.probOf U (fun b => ¬ (fun x => |x - μ| ≤ r) b) := sub_le_sub_left hmono 1
    _ = A.probOf U (fun x => |x - μ| ≤ r) := (eq_sub_of_add_eq hsum).symm

/-- **A good draw**: with `|m − μ| ≤ 2σ_bound`, the median of 54 runs of Problem 3's algorithm on
`(y − m)/(4σ_bound)` gives `m + 4σ_bound · median` within `σ_bound/n` of `μ` except with
probability at most `exp(−3) ≤ 1/12`. -/
lemma good_draw_le {P : Op (a + g)} {Y : Op (a + (b + c))} {p : Qubits a → ℝ}
    {code : Qubits a → Qubits b} (hP : IsSynthesizer a g P p) (hY : IsValueOracle a b c Y code)
    (dec : Qubits b → ℝ) {σb : ℝ} (hσ : 0 < σb) {n : ℕ} (hn : 0 < n)
    (hvar : variance p (value dec code) ≤ σb ^ 2) (hP3 : Problem3) (ε₀ : ℝ)
    (hε₀ : ε₀ = 1 / (4 * (n : ℝ))) (m : ℝ) (hm : |m - mean p (value dec code)| ≤ 2 * σb) :
    (Alg.repeat (est3 a g b c (affineDec dec m (4 * σb)) 24 ε₀) 54 fun xs =>
        Alg.ret (m + 4 * σb * medianOf xs)).probOf (boxes a g b c P Y)
      (fun x => σb / n < |x - mean p (value dec code)|) ≤ 1 / 12 := by
  obtain ⟨C3, hC3⟩ := hP3
  have hU := boxes_unitary hP.choose_spec.1 hY.1
  have hp1 := hP.choose_spec.2.2.1
  set μ := mean p (value dec code) with hμ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs'' : secondMoment p (value (affineDec dec m (4 * σb)) code) ≤ 1 := by
    have e := secondMoment_shift_scale (y := value dec code) hp1 m (4 * σb)
    have hv : value (affineDec dec m (4 * σb)) code =
        fun ℓ => (value dec code ℓ - m) / (4 * σb) := rfl
    rw [hv, e, div_le_one (by positivity)]
    have h2 : (mean p (value dec code) - m) ^ 2 ≤ (2 * σb) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hm 2
    nlinarith
  have hε0 : 0 < ε₀ := by rw [hε₀]; positivity
  have hε1 : ε₀ ≤ 1 := by
    rw [hε₀, div_le_one (by positivity)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set A := est3 a g b c (affineDec dec m (4 * σb)) 24 ε₀ with hA
  have h3 := (hC3 a g b c (affineDec dec m (4 * σb)) ε₀ P Y p code hε0 hε1 hP hY hs'').1
  set μ'' := mean p (value (affineDec dec m (4 * σb)) code) with hμ''
  have hfail3 : A.probOf (boxes a g b c P Y) (fun x => ε₀ < |x - μ''|) ≤ 1 / 3 := by
    have := fail_le_of_success hU A μ'' ε₀
    linarith
  have hμ''eq : μ'' = (μ - m) / (4 * σb) := by
    rw [hμ'', hμ]
    exact mean_affine hp1 m (4 * σb)
  rw [probOf_repeat_ret _ hU]
  have hbound := repeat_half_far_le hU A (by norm_num : 0 < 54)
    (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2) hfail3
  have hsub : {ω : Fin 54 → A.outs | σb / n <
        |m + 4 * σb * medianOf (fun i => (ω i : ℝ)) - μ|} ⊆
      {ω | 54 ≤ 2 * (Finset.univ.filter fun i => ε₀ < |(ω i : ℝ) - μ''|).card} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine MEDIAN.card_far_of_isMedian (isMedian_medianOf _) ?_
    rw [hμ''eq, hε₀]
    have e : m + 4 * σb * medianOf (fun i => (ω i : ℝ)) - μ =
        4 * σb * (medianOf (fun i => (ω i : ℝ)) - (μ - m) / (4 * σb)) := by
      field_simp
      ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * σb)] at hω
    have e2 : (1 : ℝ) / (4 * n) = σb / n / (4 * σb) := by field_simp
    rw [e2, div_lt_iff₀ (by positivity)]
    linarith
  have := lawMeasure_isProb hU A
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ Real.exp (-2 * (54 : ℕ) * (1 / 2 - 1 / 3) ^ 2) := hbound
    _ = Real.exp (-3) := by norm_num
    _ ≤ 1 / 12 := exp_neg_three_le

/-- **KO Lemma 4.6 (Problem 6).** -/
theorem problem6 : Problem6 := by
  have hP3 := problem3
  obtain ⟨C3', hC3'0, hC3'⟩ := est3_cost
  refine ⟨2 + 216 * C3', fun a g b c dec σb n P Y p code hn hσ hP hY hvar => ⟨?_, ?_⟩⟩
  · have hU := boxes_unitary hP.choose_spec.1 hY.1
    have hp := hP.choose_spec.2.1
    have hp1 := hP.choose_spec.2.2.1
    set μ := mean p (value dec code) with hμ
    refine le_trans ?_ (success_of_fail hU _ μ (σb / n))
    suffices hF : (est6 a g b c dec σb n).probOf (boxes a g b c P Y)
        (fun x => σb / n < |x - μ|) ≤ 1 / 3 by linarith
    rw [est6, probOf_bind_draw hP hY]
    rcases hσ.lt_or_eq with hσ0 | hσ0
    · -- `σ_bound > 0`: the draw, then the median of 54 runs of Problem 3's algorithm
      have hσne : σb ≠ 0 := hσ0.ne'
      calc _ ≤ ∑ ℓ, p ℓ * ((if 2 * σb < |value dec code ℓ - μ| then 1 else 0) + 1 / 12) := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hp ℓ)
            rw [ite_eq_right hσne]
            split_ifs with hfar
            · exact le_trans (probOf_le_one hU _ _) (by norm_num)
            · exact le_trans (good_draw_le hP hY dec hσ0 hn hvar hP3 _ (by ring) _
                (not_lt.1 hfar)) (by norm_num)
          _ = ∑ ℓ, p ℓ * (if 2 * σb < |value dec code ℓ - μ| then 1 else 0) +
                1 / 12 * ∑ ℓ, p ℓ := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              ring
          _ ≤ 1 / 4 + 1 / 12 * 1 := by
              rw [hp1]
              linarith [draw_far_le hp hσ0 hvar]
          _ = 1 / 3 := by norm_num
    · -- `σ_bound = 0`: `y` is constant on the support, and the draw is `μ`
      subst hσ0
      have hzero : ∀ ℓ, p ℓ * (value dec code ℓ - μ) ^ 2 = 0 := by
        have h0 : variance p (value dec code) = 0 :=
          le_antisymm (by simpa using hvar) (variance_nonneg hp)
        intro ℓ
        exact (Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ => mul_nonneg (hp ℓ) (sq_nonneg _)).1
          h0 ℓ (Finset.mem_univ ℓ)
      refine le_of_eq_of_le (Finset.sum_eq_zero fun ℓ _ => ?_) (by norm_num)
      rw [ite_eq_left rfl, Alg.probOf, zero_div]
      by_cases h : 0 < |value dec code ℓ - μ|
      · have hne : value dec code ℓ - μ ≠ 0 := abs_pos.1 h
        have : p ℓ = 0 := by
          rcases mul_eq_zero.1 (hzero ℓ) with h' | h'
          · exact h'
          · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h') hne
        rw [this, zero_mul]
      · rw [ite_eq_right h, mul_zero]
  · -- the cost: `2 + 54 · 4n C₃`
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hfl0 : (0 : ℝ) ≤ 4 * n * C3' := by positivity
    set B : ℕ := 54 * ⌊4 * n * C3'⌋₊ with hB
    rw [est6]
    refine le_trans (Nat.cast_le.2 (maxQueries_bind_draw dec _ B fun m => ?_)) ?_
    · split_ifs
      · simp [Alg.maxQueries]
      · refine le_trans (maxQueries_repeat_le _ 54 _ 0 fun xs => by simp [Alg.maxQueries]) ?_
        rw [add_zero, hB]
        refine Nat.mul_le_mul_left _ (Nat.le_floor ?_)
        refine le_trans (hC3' a g b c _ _ (by positivity)) (le_of_eq ?_)
        field_simp
    · calc ((2 + B : ℕ) : ℝ) = 2 + 54 * (⌊4 * n * C3'⌋₊ : ℝ) := by rw [hB]; push_cast; ring
        _ ≤ 2 + 54 * (4 * n * C3') := by
            have := Nat.floor_le hfl0
            linarith
        _ ≤ (2 + 216 * C3') * n := by nlinarith

/-- **The median of repeated runs** (Theorem 1.1's parenthetical, for Problem 6's estimator). -/
theorem medianBoost : MedianBoost := by
  obtain ⟨C6, hC6⟩ := problem6
  obtain ⟨C1, hC1⟩ := MEDIAN.statement.{0} (1 / 3) (by norm_num)
  refine ⟨C1, C6, fun δ hδ t ht a g b c dec σb n P Y p code hn hσ hP hY hvar => ⟨?_, ?_⟩⟩
  · have hU := boxes_unitary hP.choose_spec.1 hY.1
    set μ := mean p (value dec code) with hμ
    have h6 := (hC6 a g b c dec σb n P Y p code hn hσ hP hY hvar).1
    set A := est6 a g b c dec σb n with hA
    have hfail : A.probOf (boxes a g b c P Y) (fun x => σb / n < |x - μ|) ≤ 1 / 3 := by
      have := fail_le_of_success hU A μ (σb / n)
      linarith
    have := lawMeasure_isProb hU A
    have hmed := hC1 δ hδ t ht (Fin t → A.outs) (Measure.pi fun _ : Fin t => lawMeasure _ A)
      (fun i ω => (ω i : ℝ)) μ (σb / n)
      (fun i => measurable_subtype_coe.comp (measurable_pi_apply i)) (pi_indep hU A t)
      fun i => by
        have h := pi_coord_real hU A i {x | σb / n < |x - μ|}
        simp only [Set.mem_ofPred_eq] at h
        rw [h]
        exact hfail
    have hF : (medianAlg a g b c dec σb n t).probOf (boxes a g b c P Y)
        (fun x => σb / n < |x - μ|) ≤ δ := by
      rw [medianAlg, ← hA, probOf_repeat_ret _ hU]
      refine le_trans (measureReal_mono fun ω hω => ?_) hmed
      exact ⟨_, isMedian_medianOf _, hω⟩
    linarith [success_of_fail hU (medianAlg a g b c dec σb n t) μ (σb / n)]
  · have h6 := (hC6 a g b c dec σb n P Y p code hn hσ hP hY hvar).2
    have hrep := maxQueries_repeat_le (est6 a g b c dec σb n) t
      (fun xs => (Alg.ret (medianOf xs) : CodeAlg a g b c ℝ)) 0 fun xs => by
        simp [Alg.maxQueries]
    rw [medianAlg]
    calc (((est6 a g b c dec σb n).repeat t fun xs => Alg.ret (medianOf xs)).maxQueries : ℝ)
        ≤ ((t * (est6 a g b c dec σb n).maxQueries + 0 : ℕ) : ℝ) := by exact_mod_cast hrep
      _ = t * ((est6 a g b c dec σb n).maxQueries : ℝ) := by push_cast; ring
      _ ≤ t * (C6 * n) := mul_le_mul_of_nonneg_left h6 (by positivity)

end

end QCertBench.MEANSUBG
