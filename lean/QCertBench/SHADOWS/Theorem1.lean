import QCertBench.SHADOWS.Basic
import QCertBench.MEDMEANS.Statement

/-!
# SHADOWS: (S1)–(S5), Lemma 1 and Theorem 1 for a general primitive

* `shadowFacts`, `estUnbiased`, `lemma1`: the claims of `Statement.lean` from `Basic.lean`.
* `theorem1_of`: HKP's proof of Theorem 1 (p. 13). For each `i`, the `NK` estimates
  `tr(O_i ρ̂_{(k, j)})` are independent copies of `ô_i` (coordinates of the product law), with mean
  `tr(O_iρ)` (S5) and variance at most `σ_i² = ‖O_i − tr(O_i)/2^n I‖²_shadow` (Lemma 1). The
  median-of-means guarantee, item MEDMEANS's `MedianOfMeansDelta` (the result HKP cite to [41, 55]),
  with `δ/M` bounds each failure probability by `δ/M`, since `2 log(2/(δ/M)) = 2 log(2M/δ) ≤ K`; a
  union bound over the `M` observables gives `1 − δ`. `MedianOfMeansDelta` is a hypothesis here and is
  discharged in `Main.lean` by item MEDMEANS's proof.
-/

namespace QCertBench.SHADOWS

open Matrix MeasureTheory ProbabilityTheory QCertBench.CIRCUIT QCertBench.DENSITY
  QCertBench.MEDIAN QCertBench.MEDMEANS
open scoped ComplexOrder

noncomputable section

/-- **(S1)–(S3).** -/
theorem shadowFacts : ShadowFacts := by
  intro n ι _ _ _ U w hP
  have hb := bijective_of_primitive U w hP
  exact ⟨hb, fun X => ⟨chan_chanInv hb X, chanInv_chan hb X⟩, trace_shadow hb hP.1,
    fun ρ hρ => ⟨shotLaw_isProb hP.1 hρ, shadow_mean hP.1 hb hρ⟩⟩

/-- **(S5).** -/
theorem estUnbiased : EstUnbiased := by
  intro n ι _ _ _ U w ρ O hP hρ
  exact integral_trace_shadow hP.1 (bijective_of_primitive U w hP) hρ O

/-- **HKP Lemma 1.** -/
theorem lemma1 : Lemma1 := by
  intro n ι _ _ _ U w ρ O hP hρ _
  exact lemma1_of hP.1 (bijective_of_primitive U w hP) hρ O

/-- **HKP Theorem 1**, from the median-of-means guarantee. -/
theorem theorem1_of (hMoM : MedianOfMeansDelta.{0}) : Theorem1 := by
  intro n ι _ _ _ U w M O ρ ε δ N K hP hO hρ hε hε1 hδ hδ1 hN hNb hK
  have hE := hP.1
  have hb := bijective_of_primitive U w hP
  have := shotLaw_isProb hE hρ
  set P : Measure (Fin K × Fin N → ι × Qubits n) :=
    Measure.pi fun _ : Fin K × Fin N => shotLaw U w ρ with hP_def
  have : IsProbabilityMeasure P := by rw [hP_def]; infer_instance
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have huniv : {ω : Fin K × Fin N → ι × Qubits n | ∀ (i : Fin 0) m,
        IsMedian (fun k => groupMean (samples U w (O i) k) ω) m →
          |m - (O i * ρ).trace.re| ≤ ε} = Set.univ := by
      ext ω; simp
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hKpos : 0 < K := by
    have h2 : (2 : ℝ) ≤ 2 * M / δ := by
      rw [le_div_iff₀ hδ]; nlinarith
    have hlog : 0 < Real.log (2 * M / δ) := Real.log_pos (by linarith)
    have : (0 : ℝ) < K := by linarith
    exact_mod_cast this
  set k0 : Fin K := ⟨0, hKpos⟩
  set j0 : Fin N := ⟨0, hN⟩
  -- each coordinate's estimate has the law of `ô_i`
  have hident : ∀ (O' : Op n) (p : Fin K × Fin N),
      IdentDistrib (fun ω : Fin K × Fin N → ι × Qubits n => est U w O' (ω p)) (est U w O') P
        (shotLaw U w ρ) := by
    intro O' p
    have he : IdentDistrib (Function.eval p) id P (shotLaw U w ρ) := by
      refine ⟨(measurable_pi_apply p).aemeasurable, aemeasurable_id, ?_⟩
      rw [Measure.map_id, hP_def]
      exact (measurePreserving_eval (fun _ : Fin K × Fin N => shotLaw U w ρ) p).map_eq
    exact he.comp (measurable_of_countable (est U w O'))
  -- the failure probability of each observable
  have hfail : ∀ i, P.real (momFar (samples U w (O i)) ((O i * ρ).trace.re) ε) ≤ δ / M := by
    intro i
    set s := shadowSq U w (traceless (O i)) with hs
    have hs0 : 0 ≤ s := shadowSq_nonneg hE _
    set X : (Fin K × Fin N → ι × Qubits n) → ℝ := fun ω => est U w (O i) (ω (k0, j0)) with hX
    have hmean : ∫ ω, X ω ∂P = (O i * ρ).trace.re := by
      rw [(hident (O i) (k0, j0)).integral_eq, integral_est hE hb hρ]
    have hvar : variance X P ≤ Real.sqrt s ^ 2 := by
      rw [(hident (O i) (k0, j0)).variance_eq, Real.sq_sqrt hs0]
      exact lemma1_of hE hb hρ (O i)
    have h34 : 34 * Real.sqrt s ^ 2 / ε ^ 2 ≤ N := by
      rw [Real.sq_sqrt hs0]
      calc (34 * s / ε ^ 2 : ℝ) = 34 / ε ^ 2 * s := by ring
        _ ≤ (N : ℝ) := hNb i
    have hlog : 2 * Real.log (2 / (δ / M)) ≤ K := by
      rw [show 2 / (δ / M) = 2 * M / δ by field_simp]
      exact hK
    have hindep : iIndepFun (fun p : Fin K × Fin N => samples U w (O i) p.1 p.2) P := by
      have := iIndepFun_pi (μ := fun _ : Fin K × Fin N => shotLaw U w ρ)
        (X := fun _ => est U w (O i)) fun _ => (measurable_of_countable _).aemeasurable
      exact this
    have h := hMoM _ P X (Real.sqrt s) ε (δ / M) N K (samples U w (O i)) hε (div_pos hδ hMpos)
      hN h34 hlog MemLp.of_discrete hvar (fun _ _ => measurable_of_countable _) hindep
      (fun k j => (hident (O i) (k, j)).trans (hident (O i) (k0, j0)).symm)
    rwa [hmean] at h
  -- the union bound
  set F : Fin M → Set (Fin K × Fin N → ι × Qubits n) :=
    fun i => momFar (samples U w (O i)) ((O i * ρ).trace.re) ε with hF
  have hsub : (⋃ i, F i)ᶜ ⊆ {ω | ∀ i m, IsMedian (fun k => groupMean (samples U w (O i) k) ω) m →
      |m - (O i * ρ).trace.re| ≤ ε} := by
    intro ω hω i m hm
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hω
    have h := hω i
    simp only [hF, momFar, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h
    exact (h m hm).le
  have hsum : ∑ i, P.real (F i) ≤ δ := by
    calc ∑ i, P.real (F i) ≤ ∑ _i : Fin M, δ / M := Finset.sum_le_sum fun i _ => hfail i
      _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  calc 1 - δ ≤ 1 - P.real (⋃ i, F i) := by
        linarith [measureReal_iUnion_fintype_le (μ := P) F]
    _ = P.real (⋃ i, F i)ᶜ := by
        have hone : P.real Set.univ = 1 := by rw [measureReal_def, measure_univ, ENNReal.toReal_one]
        rw [measureReal_compl (MeasurableSet.of_discrete), hone]
    _ ≤ _ := measureReal_mono hsub

end

end QCertBench.SHADOWS
