import QCertBench.KPTOMO.Tools

/-!
# KPTOMO: probability tools

* powers of `d` as exponentials: `1/d^k = e^{−k ln d}`, `1/d^{0.83} = e^{−0.83 ln d}`;
* the combined Chernoff bound for `0 < β ≤ 1` (the proof of Theorem 4.3 needs `β = 1` when
  `x_i² = δ²/d`, KPTOMO-2);
* an event of a coordinate of probability `0` has probability `0` for `N` samples;
* the two-stage bound: if stage 2 succeeds with probability at least `c ≥ 0` from every stage-1
  outcome in `G`, the joint probability is at least `c · Pr[G]`.
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix Finset Real

noncomputable section

/-! ## Powers of `d` -/

lemma one_div_pow_eq_exp {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    1 / (d : ℝ) ^ k = exp (-(k * log d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hd0, one_div]

lemma signFail_eq {d : ℕ} (hd : 1 ≤ d) : signFail d = exp (-(0.83 * log d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [signFail, Real.rpow_def_of_pos hd0, one_div, ← Real.exp_neg, mul_comm]

lemma signFail_le_one {d : ℕ} (hd : 1 ≤ d) : signFail d ≤ 1 := by
  rw [signFail_eq hd]
  have : 0 ≤ log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  exact Real.exp_le_one_iff.mpr (by nlinarith)

lemma log_d_nonneg {d : ℕ} (hd : 1 ≤ d) : 0 ≤ log (d : ℝ) :=
  Real.log_nonneg (by exact_mod_cast hd)

/-- `d · e^{−c ln d} = e^{−(c−1) ln d}`. -/
lemma d_mul_exp {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    (d : ℝ) * exp (-(c * log d)) = exp (-((c - 1) * log d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rw [show -((c - 1) * log (d : ℝ)) = log d + -(c * log d) by ring, Real.exp_add, Real.exp_log hd0]

/-! ## The combined bound for `0 < β ≤ 1` -/

section Combined

variable {A : Type*} [Fintype A] [DecidableEq A] {q : A → ℝ} {N : ℕ}

lemma combined_tail (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (T : Finset A) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    sampleProb q N {ω | β * (N * ∑ a ∈ T, q a) ≤ |(countIn T ω : ℝ) - N * ∑ a ∈ T, q a|} ≤
      2 * exp (-(β ^ 2 * (N * ∑ a ∈ T, q a) / 3)) := by
  set μ : ℝ := N * ∑ a ∈ T, q a with hμ
  have hμ0 : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg N) (qT_nonneg hq T)
  have hsub : {ω : Fin N → A | β * μ ≤ |(countIn T ω : ℝ) - μ|} ⊆
      {ω | (countIn T ω : ℝ) ≤ (1 - β) * μ} ∪ {ω | (1 + β) * μ ≤ (countIn T ω : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs'.mp hω with h | h
    · left; simp only [Set.mem_ofPred_eq]; linarith
    · right; simp only [Set.mem_ofPred_eq]; linarith
  have hlow := lower_tail (N := N) hq hsum (qT_nonneg hq T) le_rfl hβ0.le hβ1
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

/-- If `q a = 0` whenever `P a`, then no sample satisfies `P`, with probability `1`. -/
lemma sampleProb_exists_zero (hq : ∀ a, 0 ≤ q a) (hsum : ∑ a, q a = 1) (P : A → Prop)
    (hP : ∀ a, P a → q a = 0) : sampleProb q N {ω | ∃ j, P (ω j)} = 0 := by
  classical
  refine le_antisymm ?_ (sampleProb_nonneg hq _)
  have hsub : {ω : Fin N → A | ∃ j, P (ω j)} ⊆ {ω | ∃ j ∈ (univ : Finset (Fin N)), ω ∈ {ω | P (ω j)}} :=
    fun ω ⟨j, hj⟩ => ⟨j, mem_univ j, hj⟩
  refine (sampleProb_mono hq hsub).trans ((sampleProb_iUnion_le hq univ _).trans ?_)
  refine (sum_nonpos fun j _ => ?_)
  have h : sampleProb q N {ω | P (ω j)} = ∑ a, q a * (if P a then 1 else 0) := by
    rw [← sum_weight_mul_apply hsum j]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h : P (ω j) <;> simp [h]
  rw [h]
  refine le_of_eq (sum_eq_zero fun a _ => ?_)
  by_cases h : P a <;> simp [h, hP a]

end Combined

/-! ## Two stages -/

variable {n : ℕ}

/-- If from every stage-1 outcome in `G` stage 2 lands in `E` with probability at least `c ≥ 0`,
then `Pr[E] ≥ c · Pr[G]`. -/
lemma jointProb_ge (A : TwoStageAlg n) (U : Op n) (Q : (Qubits n → ℝ) → Op n)
    (E : Set ((Fin A.N → Qubits n) × (Fin A.N → Qubits (1 + n))))
    (G : Set (Fin A.N → Qubits n)) {c g : ℝ} (hc : 0 ≤ c)
    (h₁ : g ≤ sampleProb (dist₁ A U) A.N G)
    (h₂ : ∀ ω₁ ∈ G, c ≤ sampleProb (dist₂ A U (Q (A.store ω₁))) A.N {ω₂ | (ω₁, ω₂) ∈ E}) :
    c * g ≤ jointProb A U Q E := by
  have hq₁ := dist₁_nonneg A U
  calc c * g ≤ c * sampleProb (dist₁ A U) A.N G := mul_le_mul_of_nonneg_left h₁ hc
    _ = ∑ ω₁ : Fin A.N → Qubits n, G.indicator (fun ω => ∏ j, dist₁ A U (ω j)) ω₁ * c := by
        rw [sampleProb, mul_sum]
        exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ jointProb A U Q E := by
        unfold jointProb
        refine sum_le_sum fun ω₁ _ => ?_
        have hw := weight_nonneg hq₁ ω₁
        have hP := sampleProb_nonneg (dist₂_nonneg A U (Q (A.store ω₁))) (N := A.N)
          {ω₂ | (ω₁, ω₂) ∈ E}
        by_cases h : ω₁ ∈ G
        · rw [Set.indicator_of_mem h]
          exact mul_le_mul_of_nonneg_left (h₂ ω₁ h) hw
        · rw [Set.indicator_of_notMem h, zero_mul]
          exact mul_nonneg hw hP

end

end QCertBench.KPTOMO
