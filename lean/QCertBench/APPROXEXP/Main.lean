import QCertBench.APPROXEXP.Taylor
import QCertBench.APPROXMONO.Main

/-!
# APPROXEXP: main theorem

`SV14` Lemma 4.2, Theorem 4.1 on `δ ∈ (0, 1/2]`, `GSLW` Corollary 64. The proof of Lemma 4.2 is the source's
(p. 27): split the Taylor series at `t`; Theorem 3.3 on the first part, where the term `i = 0` vanishes
because `p_{0,d} = 1` (the printed `e^{−d²/2i}` has no value there); the tail on the second part. Then
`t ≥ log 2/δ` and `d ≥ √(2t log 4/δ)` make each part at most `δ/2`.

Theorem 4.1 is the source's substitution `z = x/λ − 1` at `λ = b/2`, and Corollary 64 is the reflection
`x ↦ −x` at `λ = β`.
-/

namespace QCertBench.APPROXEXP

open Polynomial QCertBench.APPROXMONO

noncomputable section

/-- The value of `q` is the printed `e^{−λ} ∑_{i=0}^t ((−λ)^i / i!) p_{i,d}(x)`. -/
theorem eval_q (lam : ℝ) (t d : ℕ) (x : ℝ) :
    (q lam t d).eval x = Real.exp (-lam) *
      ∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * (p i d).eval x := by
  simp [q, eval_finsetSum]

/-- **`SV14`, the sentence before Lemma 4.2:** `q_{λ,t,d}` has degree at most `d`. -/
theorem natDegree_q_le (lam : ℝ) (t d : ℕ) : (q lam t d).natDegree ≤ d := by
  refine (natDegree_C_mul_le _ _).trans ?_
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans (natDegree_p_le i d)

/-- `Theorem 3.3` for `0 ≤ i ≤ t`, with one bound: the term `i = 0` vanishes, since `p_{0,d} = 1`. -/
theorem term_error_le {i t : ℕ} (d : ℕ) (hi : i ≤ t) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |x ^ i - (p i d).eval x| ≤ 2 * Real.exp (-(d : ℝ) ^ 2 / (2 * t)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have h0 : p 0 d = 1 := by simp [p, patternSum]
    simp only [h0, pow_zero, eval_one, sub_self, abs_zero]
    positivity
  · rw [abs_sub_comm]
    refine (error_le i d hx).trans ?_
    have hi1 : (0 : ℝ) < i := by exact_mod_cast hi0
    have hit : (i : ℝ) ≤ t := by exact_mod_cast hi
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-- **`SV14`, the proof of Lemma 4.2, the bound.** -/
theorem lemma42Bound : Lemma42Bound := by
  intro lam t d hlam ht x hx
  have habs : |x| ≤ 1 := abs_le.2 hx
  have hy : |-lam * x| ≤ lam := by
    rw [abs_mul, abs_neg, abs_of_pos hlam]
    exact mul_le_of_le_one_right hlam.le habs
  have hE := taylor_tail hlam ht hy
  have hS : |∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * (x ^ i - (p i d).eval x)| ≤
      Real.exp lam * (2 * Real.exp (-(d : ℝ) ^ 2 / (2 * t))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range (t + 1), |(-lam) ^ i / (i.factorial : ℝ) * (x ^ i - (p i d).eval x)|
        ≤ ∑ i ∈ Finset.range (t + 1),
            lam ^ i / (i.factorial : ℝ) * (2 * Real.exp (-(d : ℝ) ^ 2 / (2 * t))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hlam, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left
            (term_error_le d (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hx) (by positivity)
      _ = (∑ i ∈ Finset.range (t + 1), lam ^ i / (i.factorial : ℝ)) *
            (2 * Real.exp (-(d : ℝ) ^ 2 / (2 * t))) := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg hlam.le _) (by positivity)
  have hsplit : Real.exp (-lam - lam * x) - (q lam t d).eval x = Real.exp (-lam) *
      ((Real.exp (-lam * x) - ∑ i ∈ Finset.range (t + 1), (-lam * x) ^ i / (i.factorial : ℝ)) +
        ∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * (x ^ i - (p i d).eval x)) := by
    have h1 : Real.exp (-lam - lam * x) = Real.exp (-lam) * Real.exp (-lam * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : ∑ i ∈ Finset.range (t + 1), (-lam * x) ^ i / (i.factorial : ℝ) =
        ∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * x ^ i :=
      Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
    have h3 : ∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * (x ^ i - (p i d).eval x) =
        ∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * x ^ i -
          ∑ i ∈ Finset.range (t + 1), (-lam) ^ i / (i.factorial : ℝ) * (p i d).eval x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eval_q, h1, h2, h3]
    ring
  have hexp : Real.exp (-lam) * Real.exp lam = 1 := by
    rw [← Real.exp_add]
    simp
  have hexp2 : Real.exp (-lam - t) = Real.exp (-lam) * Real.exp (-(t : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
  have hpos := Real.exp_pos (-lam)
  rw [hsplit, abs_mul, abs_of_pos hpos, hexp2]
  calc Real.exp (-lam) * |_ + _|
      ≤ Real.exp (-lam) *
          (Real.exp (-(t : ℝ)) + Real.exp lam * (2 * Real.exp (-(d : ℝ) ^ 2 / (2 * t)))) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hE hS)) hpos.le
    _ = (Real.exp (-lam) * Real.exp lam) * (2 * Real.exp (-(d : ℝ) ^ 2 / (2 * t))) +
          Real.exp (-lam) * Real.exp (-(t : ℝ)) := by ring
    _ = _ := by rw [hexp, one_mul]

section Choice

variable {lam δ : ℝ}

/-- `t ≥ λe²` at the proof's choice. -/
theorem le_chosenT_left : lam * Real.exp 2 ≤ chosenT lam δ :=
  (le_max_left _ _).trans (Nat.le_ceil _)

/-- `t ≥ log 2/δ` at the proof's choice. -/
theorem le_chosenT_right : Real.log (2 / δ) ≤ chosenT lam δ :=
  (le_max_right _ _).trans (Nat.le_ceil _)

/-- `t > 0` at the proof's choice. -/
theorem chosenT_pos (hlam : 0 < lam) : 0 < chosenT lam δ := by
  have h : (0 : ℝ) < chosenT lam δ :=
    lt_of_lt_of_le (mul_pos hlam (Real.exp_pos 2)) le_chosenT_left
  exact_mod_cast h

/-- `log(1/δ) ≥ 1/2`, `log(2/δ) ≤ 2 log(1/δ)`, `log(4/δ) ≤ 3 log(1/δ)`, on `(0, 1/2]`. -/
theorem log_bounds (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    1 / 2 ≤ Real.log (1 / δ) ∧ Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) ∧
      Real.log (4 / δ) ≤ 3 * Real.log (1 / δ) := by
  have hd : 1 / δ ≠ 0 := (one_div_pos.2 h0).ne'
  have h2 : Real.log 2 ≤ Real.log (1 / δ) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ h0]
    linarith
  have h3 := Real.log_two_gt_d9
  have h4 : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [← Real.log_mul (by norm_num) hd]
    congr 1
    ring
  have h5 : Real.log (4 / δ) = Real.log 2 + Real.log (2 / δ) := by
    rw [← Real.log_mul (by norm_num) (div_ne_zero (by norm_num) h0.ne')]
    congr 1
    ring
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `t = O(max{λ, log 1/δ})` at the proof's choice. -/
theorem chosenT_le (hlam : 0 < lam) (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    (chosenT lam δ : ℝ) ≤ 10 * max lam (Real.log (1 / δ)) := by
  obtain ⟨hL, h2, -⟩ := log_bounds h0 h1
  have hM : 1 / 2 ≤ max lam (Real.log (1 / δ)) := hL.trans (le_max_right _ _)
  have hM1 : lam ≤ max lam (Real.log (1 / δ)) := le_max_left _ _
  have hM2 : Real.log (1 / δ) ≤ max lam (Real.log (1 / δ)) := le_max_right _ _
  have he : Real.exp 2 ≤ 8 := by
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h4 := Real.exp_one_lt_d9
    have h5 := Real.exp_pos 1
    rw [h3]
    nlinarith
  have hm : max (lam * Real.exp 2) (Real.log (2 / δ)) ≤ 8 * max lam (Real.log (1 / δ)) := by
    refine max_le ?_ (by linarith)
    calc lam * Real.exp 2 ≤ lam * 8 := mul_le_mul_of_nonneg_left he hlam.le
      _ ≤ _ := by linarith
  have hm0 : 0 ≤ max (lam * Real.exp 2) (Real.log (2 / δ)) :=
    (mul_pos hlam (Real.exp_pos 2)).le.trans (le_max_left _ _)
  have hc := Nat.ceil_lt_add_one hm0
  unfold chosenT
  linarith

/-- `d = O(√(t log 1/δ))` at the proof's choice. -/
theorem chosenD_le (hlam : 0 < lam) (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    (chosenD lam δ : ℝ) ≤ 5 * Real.sqrt ((chosenT lam δ : ℝ) * Real.log (1 / δ)) := by
  obtain ⟨hL, -, h3⟩ := log_bounds h0 h1
  have ht : (1 : ℝ) ≤ chosenT lam δ := by exact_mod_cast chosenT_pos (δ := δ) hlam
  have hA : 1 / 4 ≤ (chosenT lam δ : ℝ) * Real.log (1 / δ) := by nlinarith
  have hA0 : 0 ≤ (chosenT lam δ : ℝ) * Real.log (1 / δ) := by linarith
  have hs : 1 / 2 ≤ Real.sqrt ((chosenT lam δ : ℝ) * Real.log (1 / δ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hr : Real.sqrt (2 * (chosenT lam δ : ℝ) * Real.log (4 / δ)) ≤
      3 * Real.sqrt ((chosenT lam δ : ℝ) * Real.log (1 / δ)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hA0]
    nlinarith
  have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg (2 * (chosenT lam δ : ℝ) * Real.log (4 / δ)))
  unfold chosenD
  linarith

/-- The degree in the form of Theorem 4.1 and Corollary 64: `d = O(√(max{λ, log 1/δ} log 1/δ))`. -/
theorem chosenD_le_max (hlam : 0 < lam) (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    (chosenD lam δ : ℝ) ≤
      20 * Real.sqrt (max lam (Real.log (1 / δ)) * Real.log (1 / δ)) := by
  obtain ⟨hL, -, -⟩ := log_bounds h0 h1
  have hM : 0 ≤ max lam (Real.log (1 / δ)) * Real.log (1 / δ) :=
    mul_nonneg (hlam.le.trans (le_max_left _ _)) (by linarith)
  have hs : Real.sqrt ((chosenT lam δ : ℝ) * Real.log (1 / δ)) ≤
      4 * Real.sqrt (max lam (Real.log (1 / δ)) * Real.log (1 / δ)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hM]
    have ht := chosenT_le hlam h0 h1
    have hL0 : 0 ≤ Real.log (1 / δ) := by linarith
    have := mul_le_mul_of_nonneg_right ht hL0
    nlinarith
  have := chosenD_le hlam h0 h1
  linarith

/-- **`SV14`, the proof of Lemma 4.2, the choice:** `2e^{−d²/2t} + e^{−λ−t} ≤ δ/2 + δ/2`. -/
theorem lemma42Choice : Lemma42Choice := by
  intro lam δ hlam h0 h1 x hx
  refine (lemma42Bound lam _ _ hlam le_chosenT_left x hx).trans ?_
  have ht : 0 < chosenT lam δ := chosenT_pos hlam
  have h2 : 2 * Real.exp (-(chosenD lam δ : ℝ) ^ 2 / (2 * (chosenT lam δ : ℝ))) ≤ δ / 2 := by
    refine bound_le_of_ceil_le ht (by positivity) ?_
    have h3 : (2 : ℝ) / (δ / 2) = 4 / δ := by
      field_simp
      norm_num
    rw [h3]
    exact le_rfl
  have h3 : Real.exp (-lam - (chosenT lam δ : ℝ)) ≤ δ / 2 := by
    have h4 : -lam - (chosenT lam δ : ℝ) ≤ -Real.log (2 / δ) := by
      linarith [le_chosenT_right (lam := lam) (δ := δ)]
    calc Real.exp (-lam - (chosenT lam δ : ℝ)) ≤ Real.exp (-Real.log (2 / δ)) := Real.exp_le_exp.2 h4
      _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  linarith

end Choice

/-- **`SV14` Lemma 4.2.** -/
theorem lemma42 : Lemma42 :=
  ⟨10, 5, fun lam δ hlam h0 h1 =>
    ⟨chosenT lam δ, chosenD lam δ, chosenT_le hlam h0 h1, chosenD_le hlam h0 h1,
      lemma42Choice lam δ hlam h0 h1⟩⟩

/-- The source's `r_{b,δ} = q_{λ,t,d}(1/λ · (x − λ))`, `λ = b/2`. -/
def r (b δ : ℝ) : ℝ[X] :=
  (q (b / 2) (chosenT (b / 2) δ) (chosenD (b / 2) δ)).comp (C (b / 2)⁻¹ * (X - C (b / 2)))

/-- **`SV14` Theorem 4.1,** on `δ ∈ (0, 1/2]`. -/
theorem theorem41 : Theorem41 := by
  refine ⟨20, fun b δ hb h0 h1 => ⟨r b δ, ?_, fun x hx => ?_⟩⟩
  · have hlam : 0 < b / 2 := by positivity
    have hdeg : (r b δ).natDegree ≤ chosenD (b / 2) δ := by
      refine natDegree_comp_le.trans ?_
      have h2 : (C (b / 2)⁻¹ * (X - C (b / 2)) : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
      calc _ ≤ (q (b / 2) (chosenT (b / 2) δ) (chosenD (b / 2) δ)).natDegree * 1 :=
            Nat.mul_le_mul_left _ h2
        _ ≤ _ := by rw [mul_one]; exact natDegree_q_le _ _ _
    have hdeg' : ((r b δ).natDegree : ℝ) ≤ chosenD (b / 2) δ := by exact_mod_cast hdeg
    refine hdeg'.trans ((chosenD_le_max hlam h0 h1).trans ?_)
    obtain ⟨hL, -, -⟩ := log_bounds h0 h1
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact max_le_max (by linarith) le_rfl
  · have hlam : 0 < b / 2 := by positivity
    have hz : (b / 2)⁻¹ * (x - b / 2) ∈ Set.Icc (-1 : ℝ) 1 := by
      have h2 : (b / 2)⁻¹ * (x - b / 2) = x / (b / 2) - 1 := by
        field_simp
      rw [h2]
      constructor
      · have := div_nonneg hx.1 hlam.le
        linarith
      · have : x / (b / 2) ≤ 2 := by
          rw [div_le_iff₀ hlam]
          linarith [hx.2]
        linarith
    have h3 := lemma42Choice (b / 2) δ hlam h0 h1 _ hz
    have h4 : -(b / 2) - b / 2 * ((b / 2)⁻¹ * (x - b / 2)) = -x := by
      field_simp
      ring
    rw [h4] at h3
    simpa [r, eval_comp] using h3

/-- **`GSLW` Corollary 64,** without "efficiently constructable": `P(x) = q_{β,t,d}(−x)`. -/
theorem corollary64 : Corollary64 := by
  refine ⟨20, fun β ε hβ h0 h1 =>
    ⟨(q β (chosenT β ε) (chosenD β ε)).comp (-X), ?_, fun x hx => ?_⟩⟩
  · have hdeg : ((q β (chosenT β ε) (chosenD β ε)).comp (-X)).natDegree ≤ chosenD β ε := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_neg, natDegree_X, mul_one]
      exact natDegree_q_le _ _ _
    have hdeg' : (((q β (chosenT β ε) (chosenD β ε)).comp (-X)).natDegree : ℝ) ≤ chosenD β ε := by
      exact_mod_cast hdeg
    exact hdeg'.trans (chosenD_le_max hβ h0 h1)
  · have hz : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h3 := lemma42Choice β ε hβ h0 h1 _ hz
    have h4 : -β - β * -x = -β * (1 - x) := by ring
    rw [h4] at h3
    simpa [eval_comp] using h3

/-- **The target:** `SV14` Lemma 4.2 with the degree of `q_{λ,t,d}` and the bound and the choice of its proof,
`SV14` Theorem 4.1 on `δ ∈ (0, 1/2]`, and `GSLW` Corollary 64. -/
theorem statement : Statement where
  degree := natDegree_q_le
  lemma42Bound := lemma42Bound
  lemma42Choice := lemma42Choice
  lemma42 := lemma42
  theorem41 := theorem41
  corollary64 := corollary64

end

end QCertBench.APPROXEXP
