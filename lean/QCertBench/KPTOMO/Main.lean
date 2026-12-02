import QCertBench.KPTOMO.Stage1

/-!
# KPTOMO: Lemma 4.2, Theorem 4.3 and the cost (proof of `Statement`)

KP18's route (§4, pp. 11–12), with the corrections recorded in `Statement.lean`:

* **Lemma 4.2.** On the stage-1 event `A₁` (fails with probability `≤ 2/d²`, `fail1`), each sign on
  `S` is wrong with probability `≤ d^{−1.83}` (`sign_wrong_le`, both signs), so all are right with
  probability `≥ 1 − d · d^{−1.83} = 1 − 1/d^{0.83}` (`signs_ok`). Conditioning: `jointProb_ge`.
* **Theorem 4.3.** On `A₀ ∩ A₁ ∩ A₂ ∩ A₃` (fails with probability `≤ stage1Fail d`) and right signs on
  `S`, the output lies in `ℝ^d` and `∑_i (x̃_i − x_i)² ≤ δ² + 2∑_{i∉S}(x_i² + p_i) ≤ 7δ²`
  (`success_of_good`, KP18's (3)).
* **Cost**, read from the programs.
-/

set_option linter.unusedSectionVars false

namespace QCertBench.KPTOMO

open QCertBench.CIRCUIT QCertBench.Query Matrix Finset Real

noncomputable section

variable {n : ℕ}

/-! ## The output -/

lemma kpSign_sq {N : ℕ} (ω₁ : Fin N → Qubits n) (ω₂ : Fin N → Qubits (1 + n)) (i : Qubits n) :
    kpSign ω₁ ω₂ i ^ 2 = 1 := by
  unfold kpSign; split_ifs <;> norm_num

lemma kpEstimate_sq {N : ℕ} (ω₁ : Fin N → Qubits n) (ω₂ : Fin N → Qubits (1 + n))
    (i : Qubits n) : kpEstimate ω₁ ω₂ i ^ 2 = empirical ω₁ i := by
  rw [kpEstimate, mul_pow, kpSign_sq, one_mul, Real.sq_sqrt (empirical_nonneg ω₁ i)]

/-- Step 3: the output is a unit vector, for every outcome. -/
lemma sum_kpEstimate_sq {N : ℕ} (hN : 1 ≤ N) (ω₁ : Fin N → Qubits n)
    (ω₂ : Fin N → Qubits (1 + n)) : ∑ i, kpEstimate ω₁ ω₂ i ^ 2 = 1 := by
  simp_rw [kpEstimate_sq]
  exact (empirical_isDist hN ω₁).2

/-! ## The sign stage on all of `S` -/

/-- From stage-1 outcomes on `A₁`, every sign on `S` is right with probability at least
`1 − 1/d^{0.83}`. -/
lemma signs_ok {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) {U : Op n}
    {Q : (Qubits n → ℝ) → Op n} {x : Qubits n → ℝ} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (hx : act U (ket 0) = realState x) (hsupp : ∀ i, d ≤ toNat i → x i = 0) (hQ : IsQRAM Q)
    (ω₁ : Fin (sampleCount d δ) → Qubits n)
    (hA1 : ∀ i ∈ bigSet d δ x, |x i ^ 2 - empirical ω₁ i| < x i ^ 2 / 2) :
    1 - signFail d ≤ sampleProb (dist₂ (kpAlg n d δ) U (Q (empirical ω₁))) (sampleCount d δ)
      {ω₂ | ∀ i, δ ^ 2 / d ≤ x i ^ 2 → kpSign ω₁ ω₂ i = Real.sign (x i)} := by
  have hN1 := one_le_sampleCount d δ
  have hpd := empirical_isDist hN1 ω₁
  obtain ⟨-, hQp⟩ := hQ _ hpd
  have hq := dist₂_nonneg (kpAlg n d δ) U (Q (empirical ω₁))
  have hsum := sum_dist₂ d δ hU hx hQp hpd.1 hpd.2
  set E : Set (Fin (sampleCount d δ) → Qubits (1 + n)) :=
    {ω₂ | ∀ i, δ ^ 2 / d ≤ x i ^ 2 → kpSign ω₁ ω₂ i = Real.sign (x i)} with hE
  have hcompl : Eᶜ ⊆ {ω₂ | ∃ i ∈ bigSet d δ x,
      ω₂ ∈ {ω₂ : Fin (sampleCount d δ) → Qubits (1 + n) | kpSign ω₁ ω₂ i ≠ Real.sign (x i)}} := by
    intro ω₂ hω
    simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨i, hi, hne⟩ := hω
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, hne⟩
  have hbad : sampleProb (dist₂ (kpAlg n d δ) U (Q (empirical ω₁))) (sampleCount d δ) Eᶜ ≤
      signFail d := by
    refine (sampleProb_mono hq hcompl).trans ((sampleProb_iUnion_le hq _ _).trans ?_)
    calc ∑ i ∈ bigSet d δ x, sampleProb (dist₂ (kpAlg n d δ) U (Q (empirical ω₁)))
            (sampleCount d δ) {ω₂ | kpSign ω₁ ω₂ i ≠ Real.sign (x i)}
        ≤ ∑ _i ∈ bigSet d δ x, exp (-(1.83 * log d)) :=
          sum_le_sum fun i hi =>
            sign_wrong_le hd hδ hU hx ω₁ hQp (mem_filter.mp hi).2 (hA1 i hi)
      _ = ((bigSet d δ x).card : ℝ) * exp (-(1.83 * log d)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ d * exp (-(1.83 * log d)) :=
          mul_le_mul_of_nonneg_right (card_bigSet_le hδ hd hsupp) (by positivity)
      _ = signFail d := by rw [d_mul_exp hd, signFail_eq hd]; norm_num
  have := sampleProb_add_compl hsum (N := sampleCount d δ) E
  linarith

/-! ## Lemma 4.2 -/

theorem lemma42 : Lemma42 := by
  intro n d δ hd hδ U Q x hU hx hsupp hQ
  have hc : 0 ≤ 1 - signFail d := sub_nonneg.mpr (signFail_le_one hd)
  obtain ⟨hq, hsum, -⟩ := stage1_facts (d := d) (δ := δ) hU hx
  set G : Set (Fin (sampleCount d δ) → Qubits n) :=
    {ω₁ | ∀ i ∈ bigSet d δ x, |x i ^ 2 - empirical ω₁ i| < x i ^ 2 / 2} with hG
  refine jointProb_ge (kpAlg n d δ) U Q _ G hc ?_ fun ω₁ hω₁ => signs_ok hd hδ hU hx hsupp hQ ω₁ hω₁
  have hsub : Gᶜ ⊆ {ω₁ | ∃ i ∈ bigSet d δ x, x i ^ 2 / 2 ≤ |x i ^ 2 - empirical ω₁ i|} := by
    intro ω hω
    simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨i, hi, h⟩ := hω
    exact ⟨i, hi, h⟩
  have h1 := (sampleProb_mono hq hsub).trans (fail1 hd hδ hU hx hsupp)
  have h2 := sampleProb_add_compl hsum (N := sampleCount d δ) G
  show 1 - 2 / (d : ℝ) ^ 2 ≤ sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) G
  linarith

/-! ## Theorem 4.3 -/

/-- KP18's (3): on the good stage-1 event and with the right signs on `S`, the output is in `ℝ^d`
and within `√7δ` of `x`. -/
lemma success_of_good {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) {x : Qubits n → ℝ}
    (hsupp : ∀ i, d ≤ toNat i → x i = 0) (ω₁ : Fin (sampleCount d δ) → Qubits n)
    (ω₂ : Fin (sampleCount d δ) → Qubits (1 + n)) (h0 : ∀ j, x (ω₁ j) ≠ 0)
    (h2 : ∀ i ∈ bigSet d δ x, |(|x i| - Real.sqrt (empirical ω₁ i))| < δ / Real.sqrt d)
    (h3 : (countIn (bigSet d δ x)ᶜ ω₁ : ℝ) <
      sampleCount d δ * (∑ i ∈ (bigSet d δ x)ᶜ, x i ^ 2 + δ ^ 2))
    (hs : ∀ i, δ ^ 2 / d ≤ x i ^ 2 → kpSign ω₁ ω₂ i = Real.sign (x i)) :
    (∀ i, d ≤ toNat i → kpEstimate ω₁ ω₂ i = 0) ∧
      Real.sqrt (∑ i, (kpEstimate ω₁ ω₂ i - x i) ^ 2) ≤ Real.sqrt 7 * δ := by
  have hN1 := one_le_sampleCount d δ
  have hNr : (0 : ℝ) < sampleCount d δ := by exact_mod_cast hN1
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  constructor
  · intro i hi
    have hxi := hsupp i hi
    have hc : countIn {i} ω₁ = 0 := countIn_eq_zero_of_forall fun j hj => by
      rw [mem_singleton] at hj
      exact h0 j (by rw [hj, hxi])
    simp [kpEstimate, empirical, hc]
  set S := bigSet d δ x with hS
  set s := ∑ i ∈ Sᶜ, x i ^ 2 with hsdef
  have hsδ : s ≤ δ ^ 2 := sum_small_le hδ hd hsupp
  -- the coordinates in `S`
  have hin : ∀ i ∈ S, (kpEstimate ω₁ ω₂ i - x i) ^ 2 ≤ δ ^ 2 / d := by
    intro i hi
    have hi' : δ ^ 2 / d ≤ x i ^ 2 := (mem_filter.mp hi).2
    have hsg := hs i hi'
    have hlt := h2 i hi
    have hsq : (|x i| - Real.sqrt (empirical ω₁ i)) ^ 2 < (δ / Real.sqrt d) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos (div_pos hδ hsd)])
    rw [div_pow, Real.sq_sqrt hd0.le] at hsq
    have he : (kpEstimate ω₁ ω₂ i - x i) ^ 2 = (|x i| - Real.sqrt (empirical ω₁ i)) ^ 2 := by
      rw [kpEstimate, hsg]
      rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
      · rw [hzero] at hi'
        have : 0 < δ ^ 2 / d := by positivity
        norm_num at hi'; linarith
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
    rw [he]; exact hsq.le
  -- the coordinates outside `S`
  have hout : ∀ i ∈ Sᶜ, (kpEstimate ω₁ ω₂ i - x i) ^ 2 ≤ 2 * (empirical ω₁ i + x i ^ 2) := by
    intro i _
    have h := kpEstimate_sq ω₁ ω₂ i
    nlinarith [sq_nonneg (kpEstimate ω₁ ω₂ i + x i)]
  have hpS : ∑ i ∈ Sᶜ, empirical ω₁ i < s + δ ^ 2 := by
    rw [sum_empirical_set, div_lt_iff₀ hNr]
    linarith
  have hsum_in : ∑ i ∈ S, (kpEstimate ω₁ ω₂ i - x i) ^ 2 ≤ δ ^ 2 :=
    calc ∑ i ∈ S, (kpEstimate ω₁ ω₂ i - x i) ^ 2 ≤ ∑ _i ∈ S, δ ^ 2 / d := sum_le_sum hin
      _ = (S.card : ℝ) * (δ ^ 2 / d) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ d * (δ ^ 2 / d) :=
          mul_le_mul_of_nonneg_right (card_bigSet_le hδ hd hsupp) (by positivity)
      _ = δ ^ 2 := by field_simp
  have hsum_out : ∑ i ∈ Sᶜ, (kpEstimate ω₁ ω₂ i - x i) ^ 2 ≤ 6 * δ ^ 2 :=
    calc ∑ i ∈ Sᶜ, (kpEstimate ω₁ ω₂ i - x i) ^ 2
        ≤ ∑ i ∈ Sᶜ, 2 * (empirical ω₁ i + x i ^ 2) := sum_le_sum hout
      _ = 2 * (∑ i ∈ Sᶜ, empirical ω₁ i + s) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ 6 * δ ^ 2 := by linarith
  have htotal : ∑ i, (kpEstimate ω₁ ω₂ i - x i) ^ 2 ≤ 7 * δ ^ 2 := by
    rw [← sum_add_sum_compl S]
    linarith
  calc Real.sqrt (∑ i, (kpEstimate ω₁ ω₂ i - x i) ^ 2) ≤ Real.sqrt (7 * δ ^ 2) :=
        Real.sqrt_le_sqrt htotal
    _ = Real.sqrt 7 * δ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hδ.le]

theorem theorem43 : Theorem43 := by
  intro n d δ hd hδ U Q x hU hx hsupp hQ
  refine ⟨fun ω₁ ω₂ => sum_kpEstimate_sq (one_le_sampleCount d δ) ω₁ ω₂, ?_⟩
  have hc : 0 ≤ 1 - signFail d := sub_nonneg.mpr (signFail_le_one hd)
  obtain ⟨hq, hsum, -⟩ := stage1_facts (d := d) (δ := δ) hU hx
  set S := bigSet d δ x with hS
  set s := ∑ i ∈ Sᶜ, x i ^ 2 with hsdef
  set G : Set (Fin (sampleCount d δ) → Qubits n) :=
    {ω₁ | (∀ j, x (ω₁ j) ≠ 0) ∧ (∀ i ∈ S, |x i ^ 2 - empirical ω₁ i| < x i ^ 2 / 2) ∧
      (∀ i ∈ S, |(|x i| - Real.sqrt (empirical ω₁ i))| < δ / Real.sqrt d) ∧
      (countIn Sᶜ ω₁ : ℝ) < sampleCount d δ * (s + δ ^ 2)} with hG
  refine jointProb_ge (kpAlg n d δ) U Q _ G hc ?_ ?_
  · -- stage 1: `Pr[G] ≥ 1 − stage1Fail d`
    set F0 : Set (Fin (sampleCount d δ) → Qubits n) := {ω₁ | ∃ j, x (ω₁ j) = 0}
    set F1 : Set (Fin (sampleCount d δ) → Qubits n) :=
      {ω₁ | ∃ i ∈ S, x i ^ 2 / 2 ≤ |x i ^ 2 - empirical ω₁ i|}
    set F2 : Set (Fin (sampleCount d δ) → Qubits n) :=
      {ω₁ | ∃ i ∈ S, δ / Real.sqrt d ≤ |(|x i| - Real.sqrt (empirical ω₁ i))|}
    set F3 : Set (Fin (sampleCount d δ) → Qubits n) :=
      {ω₁ | (sampleCount d δ : ℝ) * (s + δ ^ 2) ≤ (countIn Sᶜ ω₁ : ℝ)}
    have hsub : Gᶜ ⊆ ((F0 ∪ F1) ∪ F2) ∪ F3 := by
      intro ω hω
      by_contra hcon
      apply hω
      simp only [F0, F1, F2, F3, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and,
        not_le] at hcon
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hcon
      exact ⟨h0, h1, h2, h3⟩
    have hbad : sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) Gᶜ ≤ stage1Fail d := by
      refine (sampleProb_mono hq hsub).trans ?_
      refine (sampleProb_union_le hq _ _).trans ?_
      have hf3 : sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) F3 ≤
          1 / (d : ℝ) ^ (12 * d) := fail3 hd hδ hU hx hsupp
      have hf2 : sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) F2 ≤ 2 / (d : ℝ) ^ 11 :=
        fail2 hd hδ hU hx hsupp
      have hf1 : sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) F1 ≤ 2 / (d : ℝ) ^ 2 :=
        fail1 hd hδ hU hx hsupp
      have hf0 : sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) F0 = 0 := fail0 hU hx
      have h01 := sampleProb_union_le hq F0 F1
      have h012 := sampleProb_union_le hq (F0 ∪ F1) F2
      unfold stage1Fail
      linarith
    have h2 := sampleProb_add_compl hsum (N := sampleCount d δ) G
    show 1 - stage1Fail d ≤ sampleProb (dist₁ (kpAlg n d δ) U) (sampleCount d δ) G
    linarith
  · -- stage 2: from `G`, the right signs give success
    intro ω₁ hω₁
    obtain ⟨h0, h1, h2, h3⟩ := hω₁
    refine (signs_ok hd hδ hU hx hsupp hQ ω₁ h1).trans (sampleProb_mono (dist₂_nonneg _ U _) ?_)
    intro ω₂ hsg
    exact success_of_good hd hδ hsupp ω₁ ω₂ h0 h2 h3 hsg

/-! ## The cost -/

theorem cost : Cost := by
  intro n d δ
  refine ⟨fun hd hδ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show max 1 _ = _
    apply max_eq_right
    have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd)
    have : 0 < 36 * (d : ℝ) * Real.log d / δ ^ 2 := by
      have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  all_goals simp [uCalls, qramCalls, Program.calls, Circuit.count, kpAlg, stage1, stage2,
    BoxSym.call]

/-! ## The statement -/

theorem statement : Statement :=
  ⟨fact41, runs, lemma42, theorem43, cost⟩

end

end QCertBench.KPTOMO
