import QCertBench.MEANBOUNDED.Subst
import QCertBench.QETU.Theorem1

/-!
# MEANBOUNDED: Montanaro's Theorem 3 (`Theorem3`, `meanBounded`)

* `aeBits_le`, `aeBits_lt`: `t ≤ 2^{⌈log₂ t⌉} < 2t`.
* `errorBound_le`: BHMT's bound with `M ≥ t` is at most `π²(√μ/t + 1/t²)`.
* `median_core`: with AE's constant `C₀`, any `R ≥ C₀ log(1/δ)` independent runs have every median within
  `π²(√μ/t + 1/t²)` except with probability `δ` (AE's `MedianBoost` through `runProb_eq` and `psiState`).
* `runs_le`: `⌈C₀ log(1/δ)⌉ ≤ (C₀ + 2) log(1/δ)` for `δ ≤ 1/2`.
* `theorem3 : Theorem3`, `meanBounded : MeanBounded`.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

lemma aeBits_le (t : ℕ) : t ≤ 2 ^ aeBits t :=
  Nat.le_pow_clog (by norm_num) t

lemma aeBits_lt {t : ℕ} (ht : 1 ≤ t) : 2 ^ aeBits t < 2 * t := by
  rcases Nat.lt_or_ge 1 t with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 := Nat.clog_pos (b := 2) (by norm_num) h
    unfold aeBits
    have : 2 ^ Nat.clog 2 t = 2 * 2 ^ (Nat.clog 2 t).pred := by
      rw [← pow_succ']
      congr 1
      exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have ht1 : t = 1 := le_antisymm h ht
    subst ht1
    simp [aeBits, Nat.clog_one_right]

/-- BHMT's error bound with `M ≥ t ≥ 1` is at most `π²(√μ/t + 1/t²)`. -/
lemma errorBound_le {M t : ℕ} (ht : 1 ≤ t) (htM : t ≤ M) (μ : ℝ) :
    AE.errorBound M 1 μ ≤ Real.pi ^ 2 * (Real.sqrt μ / t + 1 / (t : ℝ) ^ 2) := by
  unfold AE.errorBound
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have htM' : (t : ℝ) ≤ M := by exact_mod_cast htM
  have hM0 : (0 : ℝ) < M := lt_of_lt_of_le ht0 htM'
  have hs : Real.sqrt (μ * (1 - μ)) ≤ Real.sqrt μ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg μ])
  have hpi : 2 * Real.pi ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h1 : Real.sqrt (μ * (1 - μ)) / M ≤ Real.sqrt μ / t :=
    div_le_div₀ (Real.sqrt_nonneg _) hs ht0 htM'
  have h2 : Real.pi ^ 2 / (M : ℝ) ^ 2 ≤ Real.pi ^ 2 / (t : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ ht0.le htM' 2)
  have h3 : 0 ≤ Real.sqrt μ / t := div_nonneg (Real.sqrt_nonneg _) ht0.le
  push_cast
  calc 2 * Real.pi * 1 * (Real.sqrt (μ * (1 - μ)) / M) + 1 ^ 2 * (Real.pi ^ 2 / (M : ℝ) ^ 2)
      ≤ 2 * Real.pi * (Real.sqrt μ / t) + Real.pi ^ 2 / (t : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        nlinarith
    _ ≤ Real.pi ^ 2 * (Real.sqrt μ / t) + Real.pi ^ 2 / (t : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right hpi h3
        linarith
    _ = Real.pi ^ 2 * (Real.sqrt μ / t + 1 / (t : ℝ) ^ 2) := by ring

lemma boxes_unitary {a g b c : ℕ} {P : Op (a + g)} {Y : Op (a + (b + c))}
    (hP : P ∈ unitaryGroup (Qubits (a + g)) ℂ) (hY : Y ∈ unitaryGroup (Qubits (a + (b + c))) ℂ) :
    ∀ i, boxes a g b c P Y i ∈ unitaryGroup (Qubits (size a g b c i)) ℂ := by
  intro i
  cases i
  · exact hP
  · exact hY

/-- **The median of independent runs** (Theorem 3's accuracy, for any number `R ≥ C₀ log(1/δ)` of
runs): AE's `MedianBoost` for `𝒜′`, whose good probability is `𝔼[v]` (`psiState`). -/
theorem median_core : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ R : ℕ, C₀ * Real.log (1 / δ) ≤ R →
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
            |med - mean p (value dec code)|} ≤ δ := by
  obtain ⟨C, hC⟩ := AE.medianBoost
  refine ⟨max C 1, by positivity, fun δ hδ hδ1 R hR a g b c dec t ht P p Y code hP hY hv Ω _ Pr _ X
    hXm hXi hXl => ?_⟩
  obtain ⟨garb, hPg⟩ := hP
  have hlog : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hδ, hδ1⟩)
  have hRC : C * Real.log (1 / δ) ≤ R :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hlog.le) hR
  set U := (prepProg a g b c dec).eval (boxes a g b c P Y)
  have hU : U ∈ unitaryGroup (Qubits (width a g b c)) ℂ :=
    QETU.program_mem _ (boxes_unitary hPg.1 hY.1) _
  have hμ : AA.goodProb (rotBit a g b c) (act U (ket 0)) = mean p (value dec code) :=
    (psiState a g b c dec P p garb Y code hPg hY hv).2.1
  obtain ⟨-, hreg⟩ := AE.registerProgram
  obtain ⟨-, -, -, hlaw, -⟩ := hreg (aeBits t) (width a g b c) U (rotBit a g b c) hU
  set Z : Fin R → Ω → Fin (2 ^ aeBits t) := fun i ω => QFT.labelEquiv (aeBits t) (X i ω)
  have hZm : ∀ i, Measurable (Z i) := fun i => (measurable_of_countable _).comp (hXm i)
  have hZi : iIndepFun Z Pr :=
    hXi.comp (fun _ y => QFT.labelEquiv (aeBits t) y) fun _ => measurable_of_countable _
  have hZl : ∀ (i : Fin R) (y : Fin (2 ^ aeBits t)), Pr.real {ω | Z i ω = y} =
      AE.estAmpProb (2 ^ aeBits t) U
      (rotBit a g b c) y := by
    intro i y
    have hset : {ω | Z i ω = y} = {ω | X i ω = (QFT.labelEquiv (aeBits t)).symm y} := by
      ext ω
      simp only [Z, Set.mem_ofPred_eq]
      exact (Equiv.eq_symm_apply _).symm
    rw [hset, hXl, runProb_eq, hlaw, Equiv.apply_symm_apply]
  have hbound := (hC δ hδ R hRC).1 (width a g b c) U (rotBit a g b c) hU (2 ^ aeBits t) Ω Pr Z hZm hZi
    hZl
  rw [hμ] at hbound
  refine le_trans (measureReal_mono ?_) hbound
  intro ω hω
  obtain ⟨med, hmed, hfar⟩ := hω
  refine ⟨med, ?_, lt_of_le_of_lt (errorBound_le ht (aeBits_le t) _) hfar⟩
  have : (fun i => AE.estimate (2 ^ aeBits t) (Z i ω)) = fun i => runEst (aeBits t) (X i ω) := by
    funext i
    simp only [Z, runEst, QFT.labelEquiv_apply]
  rw [this]
  exact hmed

/-- `⌈C₀ log(1/δ)⌉ ≤ (C₀ + 2) log(1/δ)` for `δ ≤ 1/2`. -/
lemma runs_le {C₀ δ : ℝ} (hC₀ : 0 < C₀) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (runs C₀ δ : ℝ) ≤ (C₀ + 2) * Real.log (1 / δ) := by
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hL : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
  have hc := Nat.ceil_lt_add_one
    (mul_nonneg hC₀.le (le_trans (Real.log_nonneg (by norm_num)) hL) : 0 ≤ C₀ * Real.log (1 / δ))
  unfold runs
  nlinarith

theorem theorem3 : Theorem3 := by
  obtain ⟨C₀, hC₀, hcore⟩ := median_core
  refine ⟨Real.pi ^ 2, 12 * (C₀ + 2), C₀, hC₀, ?_⟩
  intro a g b c dec t δ ht hδ
  refine ⟨aeBits_le t, aeBits_lt ht, ?_, ?_⟩
  · intro P p Y code hP hY hv Ω _ Pr _ X hXm hXi hXl
    rcases lt_or_ge δ 1 with hδ1 | hδ1
    · exact hcore δ hδ hδ1 (runs C₀ δ) (Nat.le_ceil _) a g b c dec t ht P p Y code hP hY hv Ω Pr X hXm
        hXi hXl
    · exact le_trans measureReal_le_one hδ1
  · intro hδ2
    have hR := runs_le hC₀ hδ hδ2
    have hδ1 : δ < 1 := by linarith
    have hL : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.2 ⟨hδ, hδ1⟩)
    have hcnt := runCounts a g b c dec (aeBits t)
    obtain ⟨h1, h2, -, -, -, h6⟩ := hcnt
    have hM : 2 ^ aeBits t < 2 * t := aeBits_lt ht
    have hM1 : 1 ≤ 2 ^ aeBits t := Nat.one_le_two_pow
    have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hcop : copiesOf (runProg a g b c dec (aeBits t)) = 1 := by
      unfold copiesOf
      rw [h1, h2]
      omega
    have huse : (usesOf (runProg a g b c dec (aeBits t)) : ℝ) ≤ 2 * t := by
      unfold usesOf
      rw [h2]
      have : 2 ^ aeBits t - 1 ≤ 2 * t := by omega
      exact_mod_cast this
    have hsam : (samples (runProg a g b c dec (aeBits t)) : ℝ) ≤ 12 * t := by
      rw [h6]
      have : 6 * 2 ^ aeBits t - 3 ≤ 12 * t := by omega
      exact_mod_cast this
    have hRn : (0 : ℝ) ≤ runs C₀ δ := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_⟩
    · push_cast
      rw [hcop]
      push_cast
      nlinarith
    · push_cast
      calc (runs C₀ δ : ℝ) * (usesOf (runProg a g b c dec (aeBits t)) : ℝ)
          ≤ (C₀ + 2) * Real.log (1 / δ) * (2 * t) :=
            mul_le_mul hR huse (Nat.cast_nonneg _) (by positivity)
        _ ≤ 12 * (C₀ + 2) * t * Real.log (1 / δ) := by
            have : 0 ≤ (C₀ + 2) * Real.log (1 / δ) * t := by positivity
            nlinarith
    · push_cast
      calc (runs C₀ δ : ℝ) * (samples (runProg a g b c dec (aeBits t)) : ℝ)
          ≤ (C₀ + 2) * Real.log (1 / δ) * (12 * t) :=
            mul_le_mul hR hsam (Nat.cast_nonneg _) (by positivity)
        _ = 12 * (C₀ + 2) * t * Real.log (1 / δ) := by ring

theorem meanBounded : MeanBounded :=
  ⟨correspondence, psiState, runCounts, theorem3⟩

end

end QCertBench.MEANBOUNDED
