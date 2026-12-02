import QCertBench.KPTOMO.Statement

/-!
# KPTOMO: multiplicative Chernoff bounds for counts of independent samples (Fact 4.1)

KP18 cites Fact 4.1 to Angluin–Valiant; the proof of Theorem 4.3 uses it, so it is proved here
(AGENTS.md rule 4) for what the proof applies it to: `X = countIn T ω`, the number of `N` independent
samples of a distribution `q` that lie in `T`.

The route is the exponential moment. `E[e^{tX}] = (1 + (e^t − 1) q(T))^N`; Markov's inequality and
`1 + y ≤ e^y` give `Pr[X ≥ k] ≤ exp(−tk + N q̄ (e^t − 1))` for `t ≥ 0` and any `q̄ ≥ q(T)`, and
`Pr[X ≤ k] ≤ exp(sk − N q̲ (1 − e^{−s}))` for `s ≥ 0` and any `q̲ ≤ q(T)`. With `t = ln(1 + β)` and
`ln(1 + β) ≥ 2β/(2 + β)`, and with `s = −ln(1 − β)` and `(1 − β) ln(1 − β) + β ≥ β²/2`, these are the
two parts of Fact 4.1, for a mean bound `q̄` or `q̲` in place of `q(T)` (`upper_tail`, `lower_tail`).
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open Finset Real

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-! ## Two real inequalities -/

/-- `ln(1 + β) ≥ 2β/(2 + β)` for `β ≥ 0`: the first term of the series of `ln(1 + a⁻¹)`. -/
lemma two_mul_div_le_log_one_add {β : ℝ} (hβ : 0 ≤ β) : 2 * β / (2 + β) ≤ log (1 + β) := by
  rcases hβ.eq_or_lt with h | h
  · subst h; simp
  have hs := Real.hasSum_log_one_add_inv (inv_pos.mpr h)
  rw [inv_inv] at hs
  have h0 := le_hasSum hs 0 fun j _ => by positivity
  have hterm : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * β⁻¹ + 1)) ^ (2 * 0 + 1) =
      2 * β / (2 + β) := by
    have h2 : (2 : ℝ) + β ≠ 0 := by linarith
    have hb : β ≠ 0 := h.ne'
    rw [show (1 : ℝ) / (2 * β⁻¹ + 1) = β / (2 + β) by field_simp]
    push_cast
    ring
  linarith [hterm ▸ h0]

/-- `(1 − β) ln(1 − β) + β ≥ β²/2` for `0 ≤ β < 1`, from `sinh u ≥ u` at `u = −ln(1 − β)`. -/
lemma sq_div_two_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β < 1) : β ^ 2 / 2 ≤ (1 - β) * log (1 - β) + β := by
  have hy : 0 < 1 - β := by linarith
  have hlog : log (1 - β) ≤ 0 := log_nonpos hy.le (by linarith)
  have hs := (Real.self_le_sinh_iff (x := -log (1 - β))).mpr (neg_nonneg.mpr hlog)
  rw [Real.sinh_eq, neg_neg, Real.exp_log hy, Real.exp_neg, Real.exp_log hy] at hs
  have hm := mul_le_mul_of_nonneg_left hs hy.le
  have hinv : (1 - β) * (1 - β)⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
  have : (1 - β) * (((1 - β)⁻¹ - (1 - β)) / 2) = (1 - (1 - β) ^ 2) / 2 := by
    rw [mul_div_assoc', mul_sub, hinv]; ring
  rw [this] at hm
  nlinarith

/-! ## Weights of outcome sequences -/

omit [DecidableEq A] in
/-- `∑_ω ∏_j f_j(ω_j) = ∏_j ∑_a f_j(a)`. -/
lemma sum_prod_apply (N : ℕ) (f : Fin N → A → ℝ) :
    ∑ ω : Fin N → A, ∏ j, f j (ω j) = ∏ j, ∑ a, f j a :=
  (Fintype.prod_sum f).symm

omit [Fintype A] [DecidableEq A] in
lemma weight_nonneg {q : A → ℝ} (hq : ∀ a, 0 ≤ q a) {N : ℕ} (ω : Fin N → A) :
    0 ≤ ∏ j, q (ω j) :=
  prod_nonneg fun _ _ => hq _

omit [Fintype A] in
lemma countIn_eq_sum (T : Finset A) {N : ℕ} (ω : Fin N → A) :
    (countIn T ω : ℝ) = ∑ j, if ω j ∈ T then (1 : ℝ) else 0 := by
  rw [countIn, Finset.card_filter]
  push_cast
  rfl

omit [Fintype A] in
lemma countIn_le (T : Finset A) {N : ℕ} (ω : Fin N → A) : countIn T ω ≤ N := by
  unfold countIn
  exact (card_filter_le _ _).trans (by simp)

/-- The marginal of one sample: `∑_ω w(ω) g(ω_j) = ∑_a q(a) g(a)`. -/
lemma sum_weight_mul_apply {q : A → ℝ} (hsum : ∑ a, q a = 1) {N : ℕ} (j : Fin N) (g : A → ℝ) :
    ∑ ω : Fin N → A, (∏ k, q (ω k)) * g (ω j) = ∑ a, q a * g a := by
  have h : ∀ ω : Fin N → A, (∏ k, q (ω k)) * g (ω j) =
      ∏ k, (q (ω k) * if k = j then g (ω k) else 1) := by
    intro ω
    rw [prod_mul_distrib, prod_ite_eq' univ j fun k => g (ω k)]
    simp
  rw [sum_congr rfl fun ω _ => h ω]
  refine (sum_prod_apply N (fun k a => q a * if k = j then g a else 1)).trans ?_
  have h2 : ∀ k, ∑ a, q a * (if k = j then g a else 1) = if k = j then ∑ a, q a * g a else 1 := by
    intro k
    split_ifs <;> simp [hsum]
  simp_rw [h2]
  rw [prod_ite_eq' univ j fun _ => ∑ a, q a * g a]
  simp

/-- The total weight is `(∑_a q a)^N`. -/
lemma sum_weight (q : A → ℝ) (N : ℕ) : ∑ ω : Fin N → A, ∏ j, q (ω j) = (∑ a, q a) ^ N := by
  rw [sum_prod_apply (f := fun _ a => q a)]
  simp

/-! ## `sampleProb` -/

section SampleProb

variable {q : A → ℝ} {N : ℕ}

lemma sampleProb_nonneg (hq : ∀ a, 0 ≤ q a) (E : Set (Fin N → A)) : 0 ≤ sampleProb q N E :=
  sum_nonneg fun ω _ => Set.indicator_nonneg (fun ω _ => weight_nonneg hq ω) ω

lemma sampleProb_mono (hq : ∀ a, 0 ≤ q a) {E F : Set (Fin N → A)} (h : E ⊆ F) :
    sampleProb q N E ≤ sampleProb q N F :=
  sum_le_sum fun ω _ =>
    Set.indicator_le_indicator_of_subset h (fun ω => weight_nonneg hq ω) ω

lemma sampleProb_univ (hsum : ∑ a, q a = 1) : sampleProb q N Set.univ = 1 := by
  rw [sampleProb]
  simp only [Set.indicator_univ]
  rw [sum_weight, hsum, one_pow]

lemma sampleProb_add_compl (hsum : ∑ a, q a = 1) (E : Set (Fin N → A)) :
    sampleProb q N E + sampleProb q N Eᶜ = 1 := by
  rw [← sampleProb_univ (N := N) hsum, sampleProb, sampleProb, sampleProb, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ E <;> simp [h]

lemma sampleProb_union_le (hq : ∀ a, 0 ≤ q a) (E F : Set (Fin N → A)) :
    sampleProb q N (E ∪ F) ≤ sampleProb q N E + sampleProb q N F := by
  rw [sampleProb, sampleProb, sampleProb, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  have hw := weight_nonneg hq ω
  by_cases hE : ω ∈ E <;> by_cases hF : ω ∈ F <;>
    simp [hE, hF, hw]

lemma sampleProb_iUnion_le (hq : ∀ a, 0 ≤ q a) {ι : Type*} (s : Finset ι)
    (E : ι → Set (Fin N → A)) :
    sampleProb q N {ω | ∃ i ∈ s, ω ∈ E i} ≤ ∑ i ∈ s, sampleProb q N (E i) := by
  unfold sampleProb
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  have hw := weight_nonneg hq ω
  by_cases h : ∃ i ∈ s, ω ∈ E i
  · obtain ⟨i, hi, hiE⟩ := h
    rw [Set.indicator_of_mem (show ω ∈ {ω | ∃ i ∈ s, ω ∈ E i} from ⟨i, hi, hiE⟩)]
    calc (∏ j, q (ω j)) = (E i).indicator (fun ω => ∏ j, q (ω j)) ω := by
          rw [Set.indicator_of_mem hiE]
      _ ≤ ∑ i ∈ s, (E i).indicator (fun ω => ∏ j, q (ω j)) ω :=
          single_le_sum (f := fun i => (E i).indicator (fun ω => ∏ j, q (ω j)) ω)
            (fun i _ => Set.indicator_nonneg (fun ω _ => weight_nonneg hq ω) ω) hi
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | ∃ i ∈ s, ω ∈ E i} from h)]
    exact sum_nonneg fun i _ => Set.indicator_nonneg (fun ω _ => weight_nonneg hq ω) ω

end SampleProb

/-! ## The exponential moment -/

/-- `E[e^{tX}] = (∑_a q(a) e^{t[a ∈ T]})^N`. -/
lemma mgf_countIn (q : A → ℝ) (N : ℕ) (T : Finset A) (t : ℝ) :
    ∑ ω : Fin N → A, (∏ j, q (ω j)) * exp (t * countIn T ω) =
      (∑ a, q a * exp (t * if a ∈ T then 1 else 0)) ^ N := by
  have h : ∀ ω : Fin N → A, (∏ j, q (ω j)) * exp (t * countIn T ω) =
      ∏ j, (q (ω j) * exp (t * if ω j ∈ T then 1 else 0)) := by
    intro ω
    rw [countIn_eq_sum, mul_sum, Real.exp_sum, ← prod_mul_distrib]
  rw [sum_congr rfl fun ω _ => h ω]
  refine (sum_prod_apply N (fun _ a => q a * exp (t * if a ∈ T then 1 else 0))).trans ?_
  simp

lemma mgf_base (q : A → ℝ) (T : Finset A) (t : ℝ) :
    ∑ a, q a * exp (t * if a ∈ T then 1 else 0) =
      ∑ a, q a + (exp t - 1) * ∑ a ∈ T, q a := by
  have h : ∀ a, q a * exp (t * if a ∈ T then 1 else 0) =
      q a + (exp t - 1) * (if a ∈ T then q a else 0) := by
    intro a
    split_ifs <;> simp; ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter]

/-- The mean of `X`: `E[X] = N q(T)`. -/
lemma mean_countIn {q : A → ℝ} (hsum : ∑ a, q a = 1) (N : ℕ) (T : Finset A) :
    ∑ ω : Fin N → A, (∏ j, q (ω j)) * (countIn T ω : ℝ) = N * ∑ a ∈ T, q a := by
  simp_rw [countIn_eq_sum, mul_sum]
  rw [sum_comm]
  simp_rw [sum_weight_mul_apply hsum _ (fun a => if a ∈ T then (1 : ℝ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_sum]

lemma qT_nonneg {q : A → ℝ} (hq : ∀ a, 0 ≤ q a) (T : Finset A) : 0 ≤ ∑ a ∈ T, q a :=
  sum_nonneg fun a _ => hq a

lemma qT_le_one {q : A → ℝ} (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (T : Finset A) :
    ∑ a ∈ T, q a ≤ 1 :=
  hsum ▸ sum_le_sum_of_subset_of_nonneg (subset_univ T) fun a _ _ => hq a

/-! ## Markov's inequality on the exponential moment -/

section Tails

variable {q : A → ℝ} (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) {N : ℕ} {T : Finset A}
include hq hsum

/-- `Pr[X ≥ k] ≤ exp(−tk + N q̄ (e^t − 1))` for `t ≥ 0` and `q(T) ≤ q̄`. -/
lemma upper_mgf {qbar : ℝ} (hqb : ∑ a ∈ T, q a ≤ qbar) (k t : ℝ) (ht : 0 ≤ t) :
    sampleProb q N {ω | k ≤ (countIn T ω : ℝ)} ≤ exp (-(t * k) + N * qbar * (exp t - 1)) := by
  have hmarkov : sampleProb q N {ω | k ≤ (countIn T ω : ℝ)} ≤
      exp (-(t * k)) * ∑ ω : Fin N → A, (∏ j, q (ω j)) * exp (t * countIn T ω) := by
    rw [sampleProb, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have hw := weight_nonneg hq ω
    by_cases h : k ≤ (countIn T ω : ℝ)
    · rw [Set.indicator_of_mem (show ω ∈ {ω | k ≤ (countIn T ω : ℝ)} from h)]
      have : 1 ≤ exp (-(t * k)) * exp (t * countIn T ω) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      nlinarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | k ≤ (countIn T ω : ℝ)} from h)]
      positivity
  refine hmarkov.trans ?_
  rw [mgf_countIn, mgf_base, hsum]
  have het : 0 ≤ exp t - 1 := by linarith [Real.one_le_exp ht]
  have hb0 : 0 ≤ 1 + (exp t - 1) * ∑ a ∈ T, q a :=
    add_nonneg zero_le_one (mul_nonneg het (qT_nonneg hq T))
  have hb1 : 1 + (exp t - 1) * ∑ a ∈ T, q a ≤ exp ((exp t - 1) * qbar) := by
    have := Real.add_one_le_exp ((exp t - 1) * ∑ a ∈ T, q a)
    have h2 : (exp t - 1) * ∑ a ∈ T, q a ≤ (exp t - 1) * qbar := mul_le_mul_of_nonneg_left hqb het
    linarith [Real.exp_le_exp.mpr h2]
  calc exp (-(t * k)) * (1 + (exp t - 1) * ∑ a ∈ T, q a) ^ N
      ≤ exp (-(t * k)) * exp ((exp t - 1) * qbar) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb1 N) (Real.exp_pos _).le
    _ = exp (-(t * k) + N * qbar * (exp t - 1)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- `Pr[X ≤ k] ≤ exp(sk − N q̲ (1 − e^{−s}))` for `s ≥ 0` and `q̲ ≤ q(T)`. -/
lemma lower_mgf {qlow : ℝ} (hql : qlow ≤ ∑ a ∈ T, q a) (k s : ℝ) (hs : 0 ≤ s) :
    sampleProb q N {ω | (countIn T ω : ℝ) ≤ k} ≤ exp (s * k - N * qlow * (1 - exp (-s))) := by
  have hmarkov : sampleProb q N {ω | (countIn T ω : ℝ) ≤ k} ≤
      exp (s * k) * ∑ ω : Fin N → A, (∏ j, q (ω j)) * exp (-s * countIn T ω) := by
    rw [sampleProb, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have hw := weight_nonneg hq ω
    by_cases h : (countIn T ω : ℝ) ≤ k
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (countIn T ω : ℝ) ≤ k} from h)]
      have : 1 ≤ exp (s * k) * exp (-s * countIn T ω) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      nlinarith
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (countIn T ω : ℝ) ≤ k} from h)]
      positivity
  refine hmarkov.trans ?_
  rw [mgf_countIn, mgf_base, hsum]
  have hes : exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hes0 : 0 < exp (-s) := Real.exp_pos _
  have hqT := qT_le_one hq hsum T
  have hb0 : 0 ≤ 1 + (exp (-s) - 1) * ∑ a ∈ T, q a := by
    nlinarith [qT_nonneg hq T]
  have hb1 : 1 + (exp (-s) - 1) * ∑ a ∈ T, q a ≤ exp (-(1 - exp (-s)) * qlow) := by
    have := Real.add_one_le_exp ((exp (-s) - 1) * ∑ a ∈ T, q a)
    have h2 : (exp (-s) - 1) * ∑ a ∈ T, q a ≤ -(1 - exp (-s)) * qlow := by nlinarith
    linarith [Real.exp_le_exp.mpr h2]
  calc exp (s * k) * (1 + (exp (-s) - 1) * ∑ a ∈ T, q a) ^ N
      ≤ exp (s * k) * exp (-(1 - exp (-s)) * qlow) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb1 N) (Real.exp_pos _).le
    _ = exp (s * k - N * qlow * (1 - exp (-s))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

/-- **Fact 4.1, part 2, with a mean bound:** if `q(T) ≤ q̄`, then for `β ≥ 0`,
`Pr[X ≥ (1 + β) N q̄] ≤ e^{−β² N q̄/(2 + β)}`. -/
lemma upper_tail {qbar : ℝ} (hqb : ∑ a ∈ T, q a ≤ qbar) {β : ℝ} (hβ : 0 ≤ β) :
    sampleProb q N {ω | (1 + β) * (N * qbar) ≤ (countIn T ω : ℝ)} ≤
      exp (-(β ^ 2 * (N * qbar) / (2 + β))) := by
  have hqb0 : 0 ≤ qbar := (qT_nonneg hq T).trans hqb
  have h1β : 0 < 1 + β := by linarith
  refine (upper_mgf hq hsum hqb _ (log (1 + β)) (Real.log_nonneg (by linarith))).trans ?_
  rw [Real.exp_log h1β]
  apply Real.exp_le_exp.mpr
  have hl := two_mul_div_le_log_one_add hβ
  have hNq : 0 ≤ (N : ℝ) * qbar := mul_nonneg (Nat.cast_nonneg N) hqb0
  have h2β : 0 < 2 + β := by linarith
  have key : β ^ 2 / (2 + β) ≤ (1 + β) * log (1 + β) - β := by
    have : β ^ 2 / (2 + β) = (1 + β) * (2 * β / (2 + β)) - β := by field_simp; ring
    rw [this]
    nlinarith
  have := mul_le_mul_of_nonneg_left key hNq
  have e1 : -(β ^ 2 * (N * qbar) / (2 + β)) = -((N * qbar) * (β ^ 2 / (2 + β))) := by ring
  rw [e1]
  nlinarith

/-- **Fact 4.1, part 1, with a mean bound:** if `0 ≤ q̲ ≤ q(T)`, then for `0 ≤ β ≤ 1`,
`Pr[X ≤ (1 − β) N q̲] ≤ e^{−β² N q̲/2}`. -/
lemma lower_tail {qlow : ℝ} (hql0 : 0 ≤ qlow) (hql : qlow ≤ ∑ a ∈ T, q a) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    sampleProb q N {ω | (countIn T ω : ℝ) ≤ (1 - β) * (N * qlow)} ≤
      exp (-(β ^ 2 * (N * qlow) / 2)) := by
  have hNq : 0 ≤ (N : ℝ) * qlow := mul_nonneg (Nat.cast_nonneg N) hql0
  rcases hβ1.lt_or_eq with h1 | h1
  · have hy : 0 < 1 - β := by linarith
    have hs : 0 ≤ -log (1 - β) := neg_nonneg.mpr (log_nonpos hy.le (by linarith))
    refine (lower_mgf hq hsum hql _ (-log (1 - β)) hs).trans ?_
    rw [neg_neg, Real.exp_log hy]
    apply Real.exp_le_exp.mpr
    have key := sq_div_two_le hβ0 h1
    have := mul_le_mul_of_nonneg_left key hNq
    nlinarith
  · subst h1
    have hl2 : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
    refine (lower_mgf hq hsum hql _ (log 2) hl2).trans ?_
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith

end Tails

/-! ## Fact 4.1 -/

theorem fact41 : Fact41 := by
  intro A _ _ q hq hsum N T
  set μ : ℝ := N * ∑ a ∈ T, q a with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg N) (qT_nonneg hq T)
  refine ⟨mean_countIn hsum N T, ?_, ?_, ?_⟩
  · intro β hβ0 hβ1
    simpa [hμ] using (lower_tail (N := N) hq hsum (qT_nonneg hq T) le_rfl hβ0.le hβ1.le)
  · intro β hβ
    simpa [hμ] using (upper_tail (N := N) hq hsum le_rfl hβ.le)
  · intro β hβ0 hβ1
    have hsub : {ω : Fin N → A | β * μ ≤ |(countIn T ω : ℝ) - μ|} ⊆
        {ω | (countIn T ω : ℝ) ≤ (1 - β) * μ} ∪ {ω | (1 + β) * μ ≤ (countIn T ω : ℝ)} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω
      rcases le_abs'.mp hω with h | h
      · left; simp only [Set.mem_ofPred_eq]; linarith
      · right; simp only [Set.mem_ofPred_eq]; linarith
    have hlow := lower_tail (N := N) hq hsum (qT_nonneg hq T) le_rfl hβ0.le hβ1.le
    have hup := upper_tail (N := N) hq hsum (le_refl (∑ a ∈ T, q a)) hβ0.le
    rw [← hμ] at hlow hup
    calc sampleProb q N {ω | β * μ ≤ |(countIn T ω : ℝ) - μ|}
        ≤ sampleProb q N ({ω | (countIn T ω : ℝ) ≤ (1 - β) * μ} ∪
            {ω | (1 + β) * μ ≤ (countIn T ω : ℝ)}) := sampleProb_mono hq hsub
      _ ≤ _ := sampleProb_union_le hq _ _
      _ ≤ exp (-(β ^ 2 * μ / 2)) + exp (-(β ^ 2 * μ / (2 + β))) := add_le_add hlow hup
      _ ≤ exp (-(β ^ 2 * μ / 3)) + exp (-(β ^ 2 * μ / 3)) := by
          apply add_le_add <;> apply Real.exp_le_exp.mpr
          · have : β ^ 2 * μ / 3 ≤ β ^ 2 * μ / 2 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
            linarith
          · have : β ^ 2 * μ / 3 ≤ β ^ 2 * μ / (2 + β) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
            linarith
      _ = 2 * exp (-(β ^ 2 * μ / 3)) := by ring

end

end QCertBench.KPTOMO
