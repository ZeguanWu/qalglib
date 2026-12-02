import QCertBench.AGGWTOMO.Prop22b

/-!
# AGGWTOMO: Proposition 22 (assembly)

For `ε ≥ 1` the estimate `0` is within `ε` (no run); otherwise Corollary 9's algorithm with
`ε₉ = min(ε, 1/6)/√d` on the inlined program, `2m + 1` runs with `m = ⌈10 ln(2d/δ)⌉`, and the
output `α̃_j = √d · median(8k_j)`.
-/

namespace QCertBench.AGGWTOMO

open QCertBench.CIRCUIT QCertBench.Query QCertBench.HAMSIM QCertBench.BLOCKENC
open QCertBench.JORDANGRAD QCertBench.KPTOMO Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

lemma norm_amp_le_one' {m : ℕ} {U : Op m} (hU : U ∈ unitaryGroup (Qubits m) ℂ) (i : Qubits m) :
    ‖amp U i‖ ≤ 1 := by
  have hn : ‖act U (ket 0)‖ = 1 := (AA.norm_act_unitary hU _).trans (norm_ket 0)
  rw [amp]
  exact (norm_apply_le_norm _ _).trans hn.le

lemma sampleProb_empty {A : Type*} [Fintype A] (q : A → ℝ) (N : ℕ) :
    sampleProb q N (∅ : Set (Fin N → A)) = 0 := by
  simp [sampleProb]

/-- The algorithm that makes no run. -/
def noRun (m : ℕ) : RunAlg m :=
  ⟨0, 0, []⟩

lemma noRun_queries (m : ℕ) : (noRun m).queries = 0 := by
  simp [noRun, RunAlg.queries]

lemma noRun_calls (m : ℕ) (c : Call) : (noRun m).calls c = 0 := by
  simp [noRun, RunAlg.calls]

/-- Constants: `log(2d/δ) ≥ log 2` and the number of runs. -/
lemma runs_le {d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let M := ⌈10 * Real.log (2 * d / δ)⌉₊
    (2 * (M : ℝ) + 1) ≤ 25 * Real.log (2 * d / δ) ∧ 10 * Real.log (2 * d / δ) ≤ M ∧
      0 ≤ Real.log (2 * d / δ) := by
  intro M
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 2 ≤ 2 * (d : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hl2 : Real.log 2 ≤ Real.log (2 * d / δ) := Real.log_le_log (by norm_num) h2
  have hlog2 := Real.log_two_gt_d9
  have hL : 0 ≤ Real.log (2 * d / δ) := by linarith
  have hM : (M : ℝ) ≤ 10 * Real.log (2 * d / δ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨by linarith, Nat.le_ceil _, hL⟩

lemma log_two_mul_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ) (h2 : 2 ≤ (d : ℝ) / δ) :
    Real.log (2 * d / δ) ≤ 2 * Real.log (d / δ) := by
  have hpos : 0 < (d : ℝ) / δ := by linarith
  rw [show 2 * (d : ℝ) / δ = 2 * (d / δ) by ring, Real.log_mul (by norm_num) hpos.ne']
  have := Real.log_le_log (by norm_num) h2
  linarith

lemma inv_eps9_le {d : ℕ} (hd : 1 ≤ d) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (hcε : c ≤ ε)
    (hc6 : ε / 12 ≤ min c (1 / 6)) :
    1 / (min c (1 / 6) / Real.sqrt d) ≤ 12 * (Real.sqrt d / ε) := by
  have hm : 0 < min c (1 / 6) := lt_min hc (by norm_num)
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  rw [one_div_div, div_le_iff₀ hm]
  have : Real.sqrt d / ε * (ε / 12) ≤ Real.sqrt d / ε * min c (1 / 6) :=
    mul_le_mul_of_nonneg_left hc6 (by positivity)
  have e : Real.sqrt d / ε * (ε / 12) = Real.sqrt d / 12 := by field_simp
  nlinarith

theorem proposition22 : Proposition22 := by
  obtain ⟨C5, hC5, h5⟩ := lemma5
  refine ⟨49200 * C5 + 1, by positivity, fun m d ε δ hd hdm hε hδ hδ1 => ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  obtain ⟨hrun, hM10, hL⟩ := runs_le hd hδ hδ1
  by_cases hε1 : 1 ≤ ε
  · -- no run: the estimate `0`
    refine ⟨noRun m, fun _ _ => 0, ?_, ?_, ?_, ?_, fun _ _ _ => rfl, fun U hU _ => ?_⟩
    · rw [noRun_queries, Nat.cast_zero]
      positivity
    · intro h2
      rw [noRun_queries, Nat.cast_zero]
      have := Real.log_nonneg (show (1 : ℝ) ≤ d / δ by linarith)
      positivity
    · exact noRun_calls m _
    · exact noRun_calls m _
    · have hE : {ω : Fin (noRun m).t → Qubits (noRun m).N |
          ∃ i, ε < |(fun _ _ => (0 : ℝ)) ω i - (amp U i).re|} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
        intro i
        rw [zero_sub, abs_neg]
        exact (Complex.abs_re_le_norm _).trans ((norm_amp_le_one' hU i).trans hε1)
      rw [RunAlg.outProb, hE, sampleProb_empty]
      exact hδ.le
  push Not at hε1
  set ε9 := min ε (1 / 6) / Real.sqrt d with hε9def
  have hε9 : 0 < ε9 := by positivity
  have hε91 : ε9 ≤ 1 / 6 := by
    rw [hε9def, div_le_iff₀ hsd]
    have : Real.sqrt 1 ≤ Real.sqrt d := Real.sqrt_le_sqrt hd'
    rw [Real.sqrt_one] at this
    nlinarith [min_le_right ε (1 / 6)]
  obtain ⟨P, hPq, hPf, hPi, hP⟩ := h5 (1 + (1 + (1 + m))) (d * gradBits ε9) (time9 (gradBits ε9))
    eps5 (by norm_num [eps5]) (by norm_num [eps5])
  obtain ⟨hB1, -⟩ := gradBits_bounds hε9 hε91
  have h1 : ‖(1 : ℂ)‖ = 1 := norm_one
  set M := ⌈10 * Real.log (2 * d / δ)⌉₊ with hM
  obtain ⟨hq2, hf0, hi0⟩ := queries_runProg (m := m) hd ε9 h1 P hPf hPi
  refine ⟨⟨_, 2 * M + 1, runProg m d hd ε9 h1 P⟩,
    fun ω i => if h : toNat i < d then
      Real.sqrt d * medianValue (fun t => readout ⟨toNat i, h⟩ (ω t)) else 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the cost
  · have hq5 : (QAlg.queries P : ℝ) ≤ C5 * (41 * (12 * (Real.sqrt d / ε))) := by
      refine hPq.trans (mul_le_mul_of_nonneg_left ((q5_le hε9 hε91).trans ?_) hC5.le)
      have h12 : 1 / ε9 ≤ 12 * (Real.sqrt d / ε) := by
        rw [hε9def]
        exact inv_eps9_le hd hε (c := ε) hε le_rfl (by rw [le_min_iff]; constructor <;> linarith)
      linarith
    show (((2 * M + 1) * QAlg.queries (runProg m d hd ε9 h1 P) : ℕ) : ℝ) ≤ _
    rw [hq2]
    push_cast
    have hq0 : (0 : ℝ) ≤ QAlg.queries P := Nat.cast_nonneg _
    calc (2 * (M : ℝ) + 1) * (2 * (QAlg.queries P : ℝ))
        ≤ (25 * Real.log (2 * d / δ)) * (2 * (C5 * (41 * (12 * (Real.sqrt d / ε))))) :=
          mul_le_mul hrun (by linarith) (by positivity) (by positivity)
      _ = 24600 * C5 * (Real.sqrt d / ε) * Real.log (2 * d / δ) := by ring
      _ ≤ (49200 * C5 + 1) * (Real.sqrt d / ε) * Real.log (2 * d / δ) := by
          have : 0 ≤ (Real.sqrt d / ε) * Real.log (2 * d / δ) := by positivity
          nlinarith
  · intro h2
    have hq5 : (QAlg.queries P : ℝ) ≤ C5 * (41 * (12 * (Real.sqrt d / ε))) := by
      refine hPq.trans (mul_le_mul_of_nonneg_left ((q5_le hε9 hε91).trans ?_) hC5.le)
      have h12 : 1 / ε9 ≤ 12 * (Real.sqrt d / ε) := by
        rw [hε9def]
        exact inv_eps9_le hd hε (c := ε) hε le_rfl (by rw [le_min_iff]; constructor <;> linarith)
      linarith
    show (((2 * M + 1) * QAlg.queries (runProg m d hd ε9 h1 P) : ℕ) : ℝ) ≤ _
    rw [hq2]
    push_cast
    have hq0 : (0 : ℝ) ≤ QAlg.queries P := Nat.cast_nonneg _
    have hl := log_two_mul_le hδ h2
    have hld : 0 ≤ Real.log (d / δ) := Real.log_nonneg (by linarith)
    calc (2 * (M : ℝ) + 1) * (2 * (QAlg.queries P : ℝ))
        ≤ (25 * (2 * Real.log (d / δ))) * (2 * (C5 * (41 * (12 * (Real.sqrt d / ε))))) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 49200 * C5 * (Real.sqrt d / ε) * Real.log (d / δ) := by ring
      _ ≤ (49200 * C5 + 1) * (Real.sqrt d / ε) * Real.log (d / δ) := by
          have : 0 ≤ (Real.sqrt d / ε) * Real.log (d / δ) := by positivity
          nlinarith
  · show (2 * M + 1) * Prog.calls .fwd (runProg m d hd ε9 h1 P) = 0
    rw [hf0, mul_zero]
  · show (2 * M + 1) * Prog.calls .inv (runProg m d hd ε9 h1 P) = 0
    rw [hi0, mul_zero]
  · intro ω i hi
    simp [not_lt.2 hi]
  · intro U hU hInD
    set A : RunAlg m := ⟨_, 2 * M + 1, runProg m d hd ε9 h1 P⟩ with hA
    have hq := runDist_nonneg A U
    have hsum := runDist_sum A hU
    have hr : 24 / (2 : ℝ) ^ gradBits ε9 ≤ ε9 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε9] at hB1
      linarith
    have hsub : {ω : Fin A.t → Qubits A.N | ∃ i, ε < |(fun ω i => if h : toNat i < d then
          Real.sqrt d * medianValue (fun t => readout ⟨toNat i, h⟩ (ω t)) else 0) ω i -
            (amp U i).re|} ⊆
        {ω | ∃ j : Fin d, 24 / (2 : ℝ) ^ gradBits ε9 <
          |medianValue (fun t => readout j (ω t)) - gZ 1 U d j|} := by
      intro ω hω
      obtain ⟨i, hi⟩ := hω
      simp only at hi
      by_cases h : toNat i < d
      · refine ⟨⟨toNat i, h⟩, ?_⟩
        rw [dif_pos h] at hi
        have hg : gZ 1 U d ⟨toNat i, h⟩ = (amp U i).re / Real.sqrt d := by
          simp [gZ, labelOf_toNat]
        rw [hg]
        have e : Real.sqrt d * medianValue (fun t => readout ⟨toNat i, h⟩ (ω t)) - (amp U i).re =
            Real.sqrt d * (medianValue (fun t => readout ⟨toNat i, h⟩ (ω t)) -
              (amp U i).re / Real.sqrt d) := by
          field_simp
        rw [e, abs_mul, abs_of_pos hsd] at hi
        have h9 : ε9 * Real.sqrt d ≤ ε := by
          rw [hε9def, div_mul_cancel₀ _ hsd.ne']
          exact min_le_left _ _
        by_contra hle
        push Not at hle
        have := mul_le_mul_of_nonneg_left (hle.trans hr) hsd.le
        nlinarith
      · rw [dif_neg h, hInD i (not_lt.1 h), Complex.zero_re, sub_zero, abs_zero] at hi
        exact absurd hi (not_lt.2 hε.le)
    refine (sampleProb_mono hq hsub).trans ?_
    have hbad : ∀ j : Fin d, ∑ z ∈ univ.filter (fun z : Qubits A.N =>
        24 / (2 : ℝ) ^ gradBits ε9 < |readout j z - gZ 1 U d j|), A.dist U z ≤ 1 / 3 := by
      intro j
      have h := runZ_bad_le hd hdm hε9 hε91 h1 P hP hPf hPi hU j
      rw [setProb] at h
      have hset : (univ.filter fun z : Qubits A.N =>
          24 / (2 : ℝ) ^ gradBits ε9 < |readout j z - gZ 1 U d j|) =
          univ.filter fun z => sysPart z ∈
            badSet d (1 + (1 + (1 + m))) (gradBits ε9) (gZ 1 U d) j := by
        refine Finset.filter_congr fun z _ => ?_
        simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, readout]
      rw [hset]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
      rw [runDist_eq]
    refine (median_fail_le hq hsum (fun j z => readout j z) (gZ 1 U d) _ hbad M).trans ?_
    rw [Fintype.card_fin]
    have hexp := eight_ninths_pow_le (m := M) hL hM10
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    have hd0 : (0 : ℝ) < d := by linarith
    calc (d : ℝ) * (2 / 3 * (8 / 9) ^ M) ≤ d * (2 / 3 * (δ / (2 * d))) := by gcongr
      _ = δ / 3 := by field_simp
      _ ≤ δ := by linarith

end

end QCertBench.AGGWTOMO
