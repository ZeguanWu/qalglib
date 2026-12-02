import QCertBench.COUNT.Program

/-!
# COUNT: `Maj(k, Count)` with the median

One run of `Count(F, P)` misses `t` by more than BHMT's `k = 1` bound with probability at most
`1 − 8/π² < 1/2` (`fail_le_count`, from `theorem13_count`). MEDIAN's Lemma 1 (Montanaro Lemma 1,
accepted) then bounds the probability that some median of `k ≥ C log(1/δ)` independent outputs
misses `t` by `δ`. The `k` runs of the program call controlled `S_F` `k(P − 1)` times.
-/

namespace QCertBench.COUNT

open QCertBench.CIRCUIT QCertBench.Query MeasureTheory

noncomputable section

/-- One run of `Count(F, P)` misses `t` by more than `2π√(t(N−t))/P + π²N/P²` with probability at
most `1 − 8/π²`. -/
lemma fail_le_count {n : ℕ} (F : Qubits n → Fin 2) (P : ℕ) [NeZero P] {Ω : Type}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → Fin P)
    (hY : Measurable Y) (hlaw : ∀ y, μ.real {ω | Y ω = y} = countProb P F y) :
    μ.real {ω | bhmtBound (2 ^ n) P 1 (solutions F) <
        |output (2 ^ n) P (Y ω) - solutions F|} ≤ 1 - 8 / Real.pi ^ 2 := by
  set t := solutions F with ht
  set ε := bhmtBound (2 ^ n) P 1 t with hε
  obtain ⟨-, hsum, hgood, -, -, -⟩ := theorem13_count F P
  rw [← ht, ← hε] at hgood
  have hgood' : 8 / Real.pi ^ 2 ≤ ∑ y ∈ Finset.univ.filter
      (fun y : Fin P => |output (2 ^ n) P y - t| ≤ ε), countProb P F y := hgood
  have hset : {ω | ε < |output (2 ^ n) P (Y ω) - t|} =
      ⋃ y ∈ Finset.univ.filter (fun y : Fin P => ¬ |output (2 ^ n) P y - t| ≤ ε),
        {ω | Y ω = y} := by
    ext ω
    simp [not_le]
  rw [hset, measureReal_biUnion_finset (f := fun y => {ω | Y ω = y}) (fun y _ z _ hyz => ?_)
    (fun y _ => hY (measurableSet_singleton y))]
  · simp_rw [hlaw]
    have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun y : Fin P => |output (2 ^ n) P y - t| ≤ ε) (countProb P F)
    rw [hsum] at hs
    linarith
  · refine Set.disjoint_left.2 fun ω h1 h2 => hyz ?_
    exact h1.symm.trans h2

/-- **`MedianBoost`.** -/
theorem medianBoost : MedianBoost := by
  obtain ⟨C, hC⟩ := MEDIAN.statement.{0} (1 - 8 / Real.pi ^ 2) AE.gamma_lt
  refine ⟨C, fun δ hδ k hk => ⟨?_, fun p n => ?_⟩⟩
  · intro n F _ P _ Ω _ μ _ Y hY hind hlaw
    exact hC δ hδ k hk Ω μ (fun i ω => output (2 ^ n) P (Y i ω)) (solutions F)
      (bhmtBound (2 ^ n) P 1 (solutions F))
      (fun i => (measurable_from_top (f := fun y : Fin P => output (2 ^ n) P y)).comp (hY i))
      (hind.comp (fun _ y => output (2 ^ n) P y) fun _ => measurable_from_top)
      (fun i => fail_le_count F P μ (Y i) (hY i) (hlaw i))
  · simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
    rw [(countsClaim p n).1]

end

end QCertBench.COUNT
