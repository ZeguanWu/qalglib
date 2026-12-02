import QCertBench.AE.Program
import QCertBench.MEDIAN.Main

/-!
# AE: the median of repeated runs

MEDIAN's Lemma 1 (Montanaro Lemma 1) with `γ = 1 − 8/π² < 1/2`, applied to the outputs of independent
runs of `Est_Amp`. One run misses `a` by more than the `k = 1` error with probability at most `γ`, by
Theorem 12 (Montanaro, proof of Theorem 3).
-/

namespace QCertBench.AE

open QCertBench.CIRCUIT QCertBench.Query Matrix MeasureTheory

noncomputable section

lemma gamma_lt : 1 - 8 / Real.pi ^ 2 < 1 / 2 := by
  have h4 := Real.pi_lt_four
  have h0 := Real.pi_pos
  have : 1 / 2 < 8 / Real.pi ^ 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  linarith

/-- One run of `Est_Amp` misses `a` with probability at most `1 − 8/π²`. -/
lemma fail_le {n : ℕ} {U : Op n} {χ : Qubits n → Fin 2} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (M : ℕ) [NeZero M] {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → Fin M) (hY : Measurable Y) (hlaw : ∀ y, P.real {ω | Y ω = y} = estAmpProb M U χ y) :
    P.real {ω | errorBound M 1 (AA.goodProb χ (act U (ket 0))) <
        |estimate M (Y ω) - AA.goodProb χ (act U (ket 0))|} ≤ 1 - 8 / Real.pi ^ 2 := by
  set a := AA.goodProb χ (act U (ket 0)) with ha
  set ε := errorBound M 1 a with hε
  obtain ⟨-, hsum, -, hgood, -, -, -⟩ := theorem12 n U χ hU M
  rw [← ha, ← hε] at hgood
  have hset : {ω | ε < |estimate M (Y ω) - a|} =
      ⋃ y ∈ Finset.univ.filter (fun y : Fin M => ¬ |estimate M y - a| ≤ ε), {ω | Y ω = y} := by
    ext ω
    simp [not_le]
  have hgood' : 8 / Real.pi ^ 2 ≤ ∑ y ∈ Finset.univ.filter
      (fun y : Fin M => |estimate M y - a| ≤ ε), estAmpProb M U χ y := hgood
  rw [hset, measureReal_biUnion_finset (f := fun y => {ω | Y ω = y}) (fun y _ z _ hyz => ?_)
    (fun y _ => hY (measurableSet_singleton y))]
  · simp_rw [hlaw]
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin M => |estimate M y - a| ≤ ε) (estAmpProb M U χ)
    rw [hsum] at hs
    linarith
  · refine Set.disjoint_left.2 fun ω h1 h2 => hyz ?_
    exact h1.symm.trans h2

theorem medianBoost : MedianBoost := by
  obtain ⟨C, hC⟩ := MEDIAN.statement.{0} (1 - 8 / Real.pi ^ 2) gamma_lt
  refine ⟨C, fun δ hδ t ht => ⟨?_, fun m n => ?_⟩⟩
  · intro n U χ hU M _ Ω _ P _ Y hY hind hlaw
    refine hC δ hδ t ht Ω P (fun i ω => estimate M (Y i ω)) (AA.goodProb χ (act U (ket 0)))
      (errorBound M 1 (AA.goodProb χ (act U (ket 0)))) (fun i => ?_) ?_ (fun i => ?_)
    · exact (measurable_from_top (f := fun y : Fin M => estimate M y)).comp (hY i)
    · exact hind.comp (fun _ y => estimate M y) fun _ => measurable_from_top
    · exact fail_le hU M P (Y i) (hY i) (hlaw i)
  · simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
    obtain ⟨h1, h2, h3, -⟩ := countsClaim m n
    rw [h1, h2, h3]
    exact ⟨rfl, rfl, rfl⟩

end

end QCertBench.AE
