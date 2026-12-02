import QCertBench.MEANBOUNDED.Lemma4

/-!
# MEANBOUNDED: Lemma 4 assembled (`meanL2 : MeanL2`)

* `run_costs`: a run with `t ≥ 1` iterations makes one copy, at most `2t` uses of `U` and at most `12t` calls.
* `l2_fail`: Theorem 3 for each piece (`median_core`) and the union bound give failure at most `1/5`.
* The numbers for `ε ≤ 1/100` (`log_facts`), the count of runs (`sum_l2Runs`) and the cost bounds.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

/-- What one run with `t ≥ 1` iterations costs. -/
lemma run_costs {a g b c : ℕ} (f : Qubits b → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    copiesOf (runProg a g b c f (aeBits t)) = 1 ∧
      (usesOf (runProg a g b c f (aeBits t)) : ℝ) ≤ 2 * t ∧
      (samples (runProg a g b c f (aeBits t)) : ℝ) ≤ 12 * t := by
  obtain ⟨h1, h2, -, -, -, h6⟩ := runCounts a g b c f (aeBits t)
  have hM : 2 ^ aeBits t < 2 * t := aeBits_lt ht
  have hM1 : 1 ≤ 2 ^ aeBits t := Nat.one_le_two_pow
  refine ⟨?_, ?_, ?_⟩
  · unfold copiesOf
    rw [h1, h2]
    omega
  · unfold usesOf
    rw [h2]
    have : 2 ^ aeBits t - 1 ≤ 2 * t := by omega
    exact_mod_cast this
  · rw [h6]
    have : 6 * 2 ^ aeBits t - 3 ≤ 12 * t := by omega
    exact_mod_cast this

/-- The failure probability of each piece. -/
def l2Delta (ε : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 / 10 else 1 / (10 * l2k ε)

lemma l2Runs_ge {C₀ ε : ℝ} (j : ℕ) : C₀ * Real.log (1 / l2Delta ε j) ≤ l2Runs C₀ ε j := by
  unfold l2Runs l2Delta runs
  split_ifs <;> exact Nat.le_ceil _

lemma l2Delta_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) (j : ℕ) :
    0 < l2Delta ε j ∧ l2Delta ε j < 1 := by
  have hk : (1 : ℝ) ≤ l2k ε := by exact_mod_cast l2k_pos hε hε2
  unfold l2Delta
  split_ifs
  · norm_num
  · constructor
    · positivity
    · rw [div_lt_one (by positivity)]
      linarith

lemma sum_l2Delta {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∑ j : Fin (l2k ε + 1), l2Delta ε j = 1 / 5 := by
  have hk : (1 : ℝ) ≤ l2k ε := by exact_mod_cast l2k_pos hε hε2
  rw [Fin.sum_univ_succ]
  simp only [l2Delta, Fin.val_zero, ite_true, Fin.val_succ, Nat.add_one_ne_zero, ite_false,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  norm_num

/-- **Lemma 4's failure probability.** -/
theorem l2_fail {C₀ : ℝ} (hcore : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ R : ℕ, C₀ * Real.log (1 / δ) ≤ R →
    ∀ (a g b c : ℕ) (dec : Qubits b → ℝ) (t : ℕ), 1 ≤ t →
    ∀ (P : Op (a + g)) (p : Qubits a → ℝ) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b),
      IsSynthesizer a g P p → IsValueOracle a b c Y code →
      (∀ ℓ, 0 ≤ value dec code ℓ ∧ value dec code ℓ ≤ 1) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
        (X : Fin R → Ω → Qubits (aeBits t)),
        (∀ i, Measurable (X i)) → iIndepFun X Pr →
        (∀ i y, Pr.real {ω | X i ω = y} = runProb a g b c dec (aeBits t) P Y y) →
        Pr.real {ω | ∃ med, MEDIAN.IsMedian (fun i => runEst (aeBits t) (X i ω)) med ∧
          Real.pi ^ 2 * (Real.sqrt (mean p (value dec code)) / t + 1 / (t : ℝ) ^ 2) <
            |med - mean p (value dec code)|} ≤ δ)
    (a g b c : ℕ) (dec : Qubits b → ℝ) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (P : Op (a + g)) (p : Qubits a → ℝ) (Y : Op (a + (b + c))) (code : Qubits a → Qubits b)
    (hP : IsSynthesizer a g P p) (hY : IsValueOracle a b c Y code) (hv : ∀ ℓ, 0 ≤ value dec code ℓ)
    (Ω : Type) [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (X : (j : Fin (l2k ε + 1)) → Fin (l2Runs C₀ ε j) → Ω → Qubits (aeBits (l2t dconst ε)))
    (hXm : ∀ j i, Measurable (X j i)) (hXi : ∀ j, iIndepFun (X j) Pr)
    (hXl : ∀ j i y, Pr.real {ω | X j i ω = y} =
      runProb a g b c (l2Dec dec j) (aeBits (l2t dconst ε)) P Y y) :
    Pr.real {ω | ∃ μ : Fin (l2k ε + 1) → ℝ,
      (∀ j, MEDIAN.IsMedian (fun i => runEst (aeBits (l2t dconst ε)) (X j i ω)) (μ j)) ∧
      ε * (Real.sqrt (secondMoment p (value dec code)) + 1) ^ 2 <
        |l2Out μ - mean p (value dec code)|} ≤ 1 / 5 := by
  obtain ⟨garb, hPg⟩ := hP
  set B : Fin (l2k ε + 1) → Set Ω := fun j => {ω | ∃ med,
    MEDIAN.IsMedian (fun i => runEst (aeBits (l2t dconst ε)) (X j i ω)) med ∧
      Real.pi ^ 2 * (Real.sqrt (mean p (value (l2Dec dec j) code)) / (l2t dconst ε) +
        1 / (l2t dconst ε : ℝ) ^ 2) < |med - mean p (value (l2Dec dec j) code)|} with hB
  have hBj : ∀ j, Pr.real (B j) ≤ l2Delta ε j := fun j =>
    hcore (l2Delta ε j) (l2Delta_pos hε hε2 j).1 (l2Delta_pos hε hε2 j).2 (l2Runs C₀ ε j) (l2Runs_ge j)
      a g b c (l2Dec dec j) (l2t dconst ε) (l2t_pos hε hε2) P p Y code ⟨garb, hPg⟩ hY
      (fun ℓ => ⟨pc_nonneg _ _, pc_le_one _ _⟩) Ω Pr (X j) (hXm j) (hXi j) (hXl j)
  have hsub : {ω | ∃ μ : Fin (l2k ε + 1) → ℝ,
      (∀ j, MEDIAN.IsMedian (fun i => runEst (aeBits (l2t dconst ε)) (X j i ω)) (μ j)) ∧
      ε * (Real.sqrt (secondMoment p (value dec code)) + 1) ^ 2 <
        |l2Out μ - mean p (value dec code)|} ⊆ ⋃ j, B j := by
    rintro ω ⟨μ, hmed, hfar⟩
    by_contra hω
    simp only [Set.mem_iUnion, not_exists] at hω
    have hμ : ∀ j : Fin (l2k ε + 1), |μ j - mean p (fun ℓ => pc j (value dec code ℓ))| ≤
        Real.pi ^ 2 * (Real.sqrt (mean p (fun ℓ => pc j (value dec code ℓ))) / l2t dconst ε +
          1 / (l2t dconst ε : ℝ) ^ 2) := by
      intro j
      by_contra h
      exact hω j ⟨μ j, hmed j, not_le.1 h⟩
    have := l2_error p (value dec code) hPg.2.1 hPg.2.2.1 hv hε hε2 μ hμ
    linarith
  calc Pr.real _ ≤ Pr.real (⋃ j, B j) := measureReal_mono hsub
    _ ≤ ∑ j, Pr.real (B j) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ j : Fin (l2k ε + 1), l2Delta ε j := Finset.sum_le_sum fun j _ => hBj j
    _ = 1 / 5 := sum_l2Delta hε hε2

/-! ## The cost -/

lemma sum_l2Runs (C₀ ε : ℝ) :
    ∑ j : Fin (l2k ε + 1), l2Runs C₀ ε j = runs C₀ (1 / 10) + l2k ε * runs C₀ (1 / (10 * l2k ε)) := by
  rw [Fin.sum_univ_succ]
  simp [l2Runs]

/-- The numbers for `ε ≤ 1/100`, with `Λ = log(1/ε)`. -/
lemma log_facts {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    3 ≤ Real.log (1 / ε) ∧ 1 ≤ Real.log (Real.log (1 / ε)) ∧
      Real.logb 2 (1 / ε) ≤ 2 * Real.log (1 / ε) ∧ Real.log 10 ≤ 3 ∧ Real.log 30 ≤ 4 := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp : ∀ n : ℕ, Real.exp n = Real.exp 1 ^ n := fun n => by
    rw [← Real.exp_nat_mul, mul_one]
  have h100 : (100 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have hΛ : 3 ≤ Real.log (1 / ε) := by
    have h3 : Real.exp 3 ≤ 100 := by
      have := hexp 3
      push_cast at this
      rw [this]
      nlinarith [sq_nonneg (Real.exp 1)]
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith
  have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨hΛ, ?_, ?_, ?_, ?_⟩
  · rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  · rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have := hexp 3
    push_cast at this
    rw [this]
    nlinarith [sq_nonneg (Real.exp 1)]
  · rw [Real.log_le_iff_le_exp (by norm_num)]
    have := hexp 4
    push_cast at this
    rw [this]
    have h2 : 7 < Real.exp 1 ^ 2 := by nlinarith
    have h4 : Real.exp 1 ^ 4 = (Real.exp 1 ^ 2) ^ 2 := by ring
    rw [h4]
    nlinarith

/-- The runs of Algorithm 2: `R₀ + kR₁ ≤ (18C₀ + 4) Λ log Λ` for `ε ≤ 1/100`. -/
lemma l2_runs_le {C₀ ε : ℝ} (hC₀ : 0 < C₀) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    (runs C₀ (1 / 10) + l2k ε * runs C₀ (1 / (10 * l2k ε)) : ℝ) ≤
      (18 * C₀ + 4) * Real.log (1 / ε) * Real.log (Real.log (1 / ε)) := by
  obtain ⟨hΛ, hlam, hlogb, h10, h30⟩ := log_facts hε hε1
  set Λ := Real.log (1 / ε)
  set lam := Real.log Λ
  have hε2 : ε < 1 / 2 := by linarith
  have hk1 : (1 : ℝ) ≤ l2k ε := by exact_mod_cast l2k_pos hε hε2
  have hk : (l2k ε : ℝ) ≤ 3 * Λ := by
    have := Nat.ceil_lt_add_one (by linarith [logb_gt_one hε hε2] : (0 : ℝ) ≤ Real.logb 2 (1 / ε))
    unfold l2k
    linarith
  have hR0 : (runs C₀ (1 / 10) : ℝ) ≤ 3 * C₀ + 1 := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg hC₀.le (Real.log_nonneg (by norm_num)) :
      0 ≤ C₀ * Real.log (1 / (1 / 10)))
    unfold runs
    rw [show (1 : ℝ) / (1 / 10) = 10 by norm_num] at hc ⊢
    nlinarith
  have hlog10k : Real.log (1 / (1 / (10 * l2k ε))) ≤ 4 + lam := by
    rw [one_div_one_div]
    calc Real.log (10 * l2k ε) ≤ Real.log (30 * Λ) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 30 + lam := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 4 + lam := by linarith
  have hR1 : (runs C₀ (1 / (10 * l2k ε)) : ℝ) ≤ (5 * C₀ + 1) * lam := by
    have hpos : 0 ≤ C₀ * Real.log (1 / (1 / (10 * l2k ε))) := by
      rw [one_div_one_div]
      exact mul_nonneg hC₀.le (Real.log_nonneg (by nlinarith))
    have hc := Nat.ceil_lt_add_one hpos
    unfold runs
    nlinarith
  have hΛlam : 1 ≤ Λ * lam := by nlinarith
  calc (runs C₀ (1 / 10) + l2k ε * runs C₀ (1 / (10 * l2k ε)) : ℝ)
      ≤ (3 * C₀ + 1) + 3 * Λ * ((5 * C₀ + 1) * lam) := by
        have := mul_le_mul hk hR1 (Nat.cast_nonneg _) (by linarith)
        linarith
    _ ≤ (18 * C₀ + 4) * Λ * lam := by nlinarith

/-- `t₀ ≤ (2D + 1)√Λ/ε` for `ε ≤ 1/100`. -/
lemma l2t_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    (l2t dconst ε : ℝ) ≤ (2 * dconst + 1) * Real.sqrt (Real.log (1 / ε)) / ε := by
  obtain ⟨hΛ, -, hlogb, -, -⟩ := log_facts hε hε1
  have hD := dconst_pos
  have hsΛ : 1 ≤ Real.sqrt (Real.log (1 / ε)) := Real.one_le_sqrt.2 (by linarith)
  have hs : Real.sqrt (Real.logb 2 (1 / ε)) ≤ 2 * Real.sqrt (Real.log (1 / ε)) := by
    calc Real.sqrt (Real.logb 2 (1 / ε)) ≤ Real.sqrt (4 * Real.log (1 / ε)) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt (Real.log (1 / ε)) := by
          rw [Real.sqrt_mul' _ (by linarith), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ dconst * Real.sqrt (Real.logb 2 (1 / ε)) / ε)
  have h1 : 1 ≤ Real.sqrt (Real.log (1 / ε)) / ε := by
    rw [le_div_iff₀ hε]
    linarith
  calc (l2t dconst ε : ℝ) ≤ dconst * Real.sqrt (Real.logb 2 (1 / ε)) / ε + 1 := by
        unfold l2t
        linarith
    _ ≤ dconst * (2 * Real.sqrt (Real.log (1 / ε))) / ε + Real.sqrt (Real.log (1 / ε)) / ε := by
        gcongr
    _ = (2 * dconst + 1) * Real.sqrt (Real.log (1 / ε)) / ε := by ring

lemma rpow_three_halves {x : ℝ} (hx : 0 ≤ x) : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add' hx (by norm_num), Real.rpow_one,
    Real.sqrt_eq_rpow]

theorem meanL2 : MeanL2 := by
  obtain ⟨C₀, hC₀, hcore⟩ := median_core
  have hD := dconst_pos
  refine ⟨C₀, dconst, 12 * (18 * C₀ + 4) * (2 * dconst + 1), 1 / 100, hC₀, by norm_num, ?_⟩
  intro a g b c dec ε hε hε2
  refine ⟨fun P p Y code hP hY hv Ω _ Pr _ X hXm hXi hXl =>
    l2_fail hcore a g b c dec hε hε2 P p Y code hP hY hv Ω Pr X hXm hXi hXl, fun hε1 => ?_⟩
  obtain ⟨hΛ, hlam, -, -, -⟩ := log_facts hε hε1
  have ht := l2t_pos hε hε2
  have hcost := fun j : Fin (l2k ε + 1) => run_costs (a := a) (g := g) (c := c) (l2Dec dec j) ht
  have hRsum := l2_runs_le hC₀ hε hε1
  have htle := l2t_le hε hε1
  set Λ := Real.log (1 / ε)
  set lam := Real.log Λ
  set R : ℝ := ∑ j : Fin (l2k ε + 1), (l2Runs C₀ ε j : ℝ) with hR
  have hRval : R = (runs C₀ (1 / 10) + l2k ε * runs C₀ (1 / (10 * l2k ε)) : ℝ) := by
    rw [hR]
    exact_mod_cast sum_l2Runs C₀ ε
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hT : (l2t dconst ε : ℝ) * R ≤ (2 * dconst + 1) * (18 * C₀ + 4) * (1 / ε) * (Λ * Real.sqrt Λ) * lam := by
    have hsΛ : 0 ≤ Real.sqrt Λ := Real.sqrt_nonneg _
    calc (l2t dconst ε : ℝ) * R ≤ ((2 * dconst + 1) * Real.sqrt Λ / ε) *
          ((18 * C₀ + 4) * Λ * lam) := by
          rw [hRval] at hR0 ⊢
          exact mul_le_mul htle hRsum hR0 (by positivity)
      _ = (2 * dconst + 1) * (18 * C₀ + 4) * (1 / ε) * (Λ * Real.sqrt Λ) * lam := by ring
  rw [rpow_three_halves (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    simp only [(hcost _).1, Nat.cast_one, mul_one]
    rw [← hR, hRval]
    nlinarith
  · push_cast
    calc ∑ j : Fin (l2k ε + 1), (l2Runs C₀ ε j : ℝ) *
          (usesOf (runProg a g b c (l2Dec dec j) (aeBits (l2t dconst ε))) : ℝ)
        ≤ ∑ j : Fin (l2k ε + 1), (l2Runs C₀ ε j : ℝ) * (2 * l2t dconst ε) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcost j).2.1 (Nat.cast_nonneg _)
      _ = 2 * ((l2t dconst ε : ℝ) * R) := by
          rw [hR, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 12 * (18 * C₀ + 4) * (2 * dconst + 1) * (1 / ε) * (Λ * Real.sqrt Λ) * lam := by
          have : 0 ≤ (2 * dconst + 1) * (18 * C₀ + 4) * (1 / ε) * (Λ * Real.sqrt Λ) * lam := by
            have : 0 ≤ lam := by linarith
            have : 0 ≤ Λ := by linarith
            positivity
          nlinarith
  · push_cast
    calc ∑ j : Fin (l2k ε + 1), (l2Runs C₀ ε j : ℝ) *
          (samples (runProg a g b c (l2Dec dec j) (aeBits (l2t dconst ε))) : ℝ)
        ≤ ∑ j : Fin (l2k ε + 1), (l2Runs C₀ ε j : ℝ) * (12 * l2t dconst ε) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcost j).2.2 (Nat.cast_nonneg _)
      _ = 12 * ((l2t dconst ε : ℝ) * R) := by
          rw [hR, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 12 * (18 * C₀ + 4) * (2 * dconst + 1) * (1 / ε) * (Λ * Real.sqrt Λ) * lam := by
          nlinarith

end

end QCertBench.MEANBOUNDED
