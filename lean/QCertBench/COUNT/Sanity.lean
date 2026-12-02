import QCertBench.COUNT.Statement
import QCertBench.AE.Sanity

/-!
# COUNT: sanity checks of the statement

Written before the proof (AGENTS.md §3 step 2). Everything here is proved from accepted items and
local computations, not from COUNT's own proof.

* **The hypotheses can hold together** over the whole range the source covers:
  - for every `n` and every `t ≤ N/2` there is an `F` with `t` solutions (`theorem5_hyps`);
  - `P = c√N` for some `c`, for every `P` (`corollary2_hyps`);
  - `k` independent runs of `Count(F, P)` exist for every `k`, `P` and `F` (`median_hyps`).
* **The definitions mean what the headers say:**
  - `W` is unitary;
  - `Count(F, P)` is a distribution on its outcomes (`countProb_nonneg`, `countProb_sum`);
  - the access grants controlled `S_F` only (`access_flags`).
* **`t = 0`, where the count is exact.** For `F = 0`, `Count(F, P)` ends in `|0⟩ ⊗ W|0⟩`. It
  measures `0` with certainty and outputs `t̃ = 0` (`countState_zero`, `count_exact_zero`).
* **A small instance where the bound can be checked**, `N = 4`, `t = 1`:
  - at `P = 4`, the smallest `P` of Theorem 5, the bound `π + π²/4` exceeds every possible error,
    so Theorem 5's conclusion holds there outright (`theorem5_small`);
  - at `P = 8` the outcome `4` (`t̃ = 4`) misses the bound `π/2 + π²/16`, so the success condition
    is not trivial (`success_not_trivial`).
* **The printed count** "`P` evaluations of `F`" fails for the program: for `P = 4` it makes
  three (issue CNT-4, `printed_count_false`).
* **The median bound.** BHMT's `k = 1` bound is at most BHT's (`bound_le`), as `MedianBoost`'s
  docstring says.
* **The excluded corollaries fail at `t = 0`** (added after the freeze, 2026-11-09):
  - Corollary 3's success event is empty there (`cor3_event_empty_at_zero`);
  - `CountRel`'s stopping test never passes there (`countRel_test_fails_at_zero`).
-/

namespace QCertBench.COUNT.Sanity

open QCertBench.CIRCUIT QCertBench.Query Matrix MeasureTheory
open scoped InnerProductSpace Kronecker

noncomputable section

/-! ## The hypotheses can hold together -/

/-- For every `n` and every `t ≤ 2^n` there is an `F` with exactly `t` solutions. -/
theorem solutions_exists (n t : ℕ) (ht : t ≤ 2 ^ n) :
    ∃ F : Qubits n → Fin 2, solutions F = t := by
  refine ⟨fun x => if ((QFT.labelEquiv n x : Fin (2 ^ n)) : ℕ) < t then 1 else 0, ?_⟩
  have hset : (Finset.univ.filter fun x : Qubits n =>
      (if ((QFT.labelEquiv n x : Fin (2 ^ n)) : ℕ) < t then (1 : Fin 2) else 0) = 1) =
      Finset.univ.filter fun x : Qubits n => ((QFT.labelEquiv n x : Fin (2 ^ n)) : ℕ) < t := by
    refine Finset.filter_congr fun x _ => ?_
    split_ifs with h <;> simp [h]
  rw [solutions, hset, ← Fintype.card_subtype,
    Fintype.card_congr ((QFT.labelEquiv n).subtypeEquiv
      (q := fun i : Fin (2 ^ n) => (i : ℕ) < t) fun _ => Iff.rfl),
    Fintype.card_fin_lt_of_le ht]

/-- **Theorem 5's hypotheses** hold for every `n` and every `t ≤ N/2`. -/
theorem theorem5_hyps (n t : ℕ) (ht : (t : ℝ) ≤ 2 ^ n / 2) :
    ∃ F : Qubits n → Fin 2, solutions F = t ∧ (solutions F : ℝ) ≤ 2 ^ n / 2 := by
  have hle : t ≤ 2 ^ n := by
    have h0 : (0 : ℝ) ≤ 2 ^ n := by positivity
    have : (t : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨F, hF⟩ := solutions_exists n t hle
  exact ⟨F, hF, by rw [hF]; exact ht⟩

/-- **Corollary 2's hypothesis** `P = c√N` holds for some `c`, for every `P` and `n`. -/
theorem corollary2_hyps (n P : ℕ) : ∃ c : ℝ, (P : ℝ) = c * Real.sqrt (2 ^ n) := by
  have h : Real.sqrt (2 ^ n) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  exact ⟨P / Real.sqrt (2 ^ n), (div_mul_cancel₀ _ h).symm⟩

/-! ## The definitions -/

/-- Unitary matrices keep norms. -/
lemma norm_clm_unitary {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A ∈ unitaryGroup ι ℂ) (φ : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (𝕜 := ℂ) A φ‖ = ‖φ‖ := by
  have hAA : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.1 hA
  have h : ⟪toEuclideanCLM (𝕜 := ℂ) A φ, toEuclideanCLM (𝕜 := ℂ) A φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, ← ContinuousLinearMap.mul_apply, ← map_mul, hAA, map_one,
      ContinuousLinearMap.one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

/-- `W` is unitary. -/
theorem walsh_unitary (n : ℕ) : walsh n ∈ unitaryGroup (Qubits n) ℂ :=
  Circuit.eval_mem_unitaryGroup _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) _

/-- `(F_P ⊗ I) Λ_P(V) (F_P ⊗ I)` is unitary. -/
theorem countOp_unitary {P n : ℕ} {V : Op n} (hV : V ∈ unitaryGroup (Qubits n) ℂ) :
    countOp P V ∈ unitaryGroup (Fin P × Qubits n) ℂ := by
  have hF : DFT.dft P ⊗ₖ (1 : Op n) ∈ unitaryGroup (Fin P × Qubits n) ℂ :=
    kronecker_mem_unitary (DFT.dft_mem_unitaryGroup P) (one_mem _)
  exact mul_mem (mul_mem hF (AE.Sanity.lambdaOp_unitary hV)) hF

theorem countProb_nonneg {n P : ℕ} [NeZero P] (F : Qubits n → Fin 2) (y : Fin P) :
    0 ≤ countProb P F y := by
  unfold countProb prob
  positivity

/-- `Count(F, P)` is a distribution on its outcomes. -/
theorem countProb_sum {n P : ℕ} [NeZero P] (F : Qubits n → Fin 2) :
    ∑ y, countProb P F y = 1 := by
  have hW := walsh_unitary n
  have hG : grover F ∈ unitaryGroup (Qubits n) ℂ := AE.iterOp_mem_unitaryGroup hW F
  have hnorm : ‖countState P F‖ = 1 := by
    rw [countState, AE.jointAct, norm_clm_unitary (countOp_unitary hG), EuclideanSpace.norm_eq]
    have : ∀ p : Fin P × Qubits n,
        ‖AE.pair (EuclideanSpace.single 0 1) (act (walsh n) (ket 0)) p‖ ^ 2 =
          ‖(EuclideanSpace.single (0 : Fin P) (1 : ℂ)) p.1‖ ^ 2 *
            ‖act (walsh n) (ket 0) p.2‖ ^ 2 := by
      intro p
      rw [AE.pair_apply, norm_mul, mul_pow]
    simp_rw [this]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have h1 : ∑ x : Qubits n, ‖act (walsh n) (ket 0) x‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, AA.norm_act_ket_zero hW, one_pow]
    have h2 : ∑ j : Fin P, ‖(EuclideanSpace.single (0 : Fin P) (1 : ℂ)) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [AE.single_apply', if_pos rfl, norm_one, one_pow]
      · intro b _ hb
        rw [AE.single_apply', if_neg hb, norm_zero]
        norm_num
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h1, h2, mul_one, Real.sqrt_one]
  have h := congrArg (· ^ 2) hnorm
  simp only [one_pow] at h
  rw [← h, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [countProb, AE.prob_firstMeas]

/-- `F` has controlled access and no inverse access. -/
theorem access_flags : cAccess CBox.F = ⟨false, true⟩ :=
  rfl

/-- `k` independent runs of `Count(F, P)` exist: the coordinates of the product of the law of one
run. -/
theorem median_hyps {n : ℕ} (F : Qubits n → Fin 2) (P : ℕ) [NeZero P] (k : ℕ) :
    ∃ (μ : Measure (Fin k → Fin P)) (_ : IsProbabilityMeasure μ)
      (Y : Fin k → (Fin k → Fin P) → Fin P),
      (∀ i, Measurable (Y i)) ∧ ProbabilityTheory.iIndepFun Y μ ∧
      ∀ (i : Fin k) (y : Fin P), μ.real {ω | Y i ω = y} = countProb P F y := by
  have hnn := countProb_nonneg (P := P) F
  have := AE.Sanity.runLaw_isProb hnn (countProb_sum F)
  refine ⟨Measure.pi fun _ => AE.Sanity.runLaw (countProb P F), inferInstance, fun i ω => ω i,
    fun i => measurable_pi_apply i, ?_, fun i y => ?_⟩
  · exact ProbabilityTheory.iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  · have hpre : {ω : Fin k → Fin P | ω i = y} =
        (Function.eval i : (Fin k → Fin P) → Fin P) ⁻¹' ({y} : Set (Fin P)) := rfl
    rw [hpre, measureReal_def,
      (measurePreserving_eval (fun _ : Fin k => AE.Sanity.runLaw (countProb P F)) i).measure_preimage
        (measurableSet_singleton y).nullMeasurableSet]
    exact AE.Sanity.runLaw_singleton hnn y

/-! ## `t = 0`: the count is exact -/

/-- `F_P` maps the uniform superposition `F_P|0⟩` to `|0⟩`. -/
lemma dft_dft_single_zero (P : ℕ) [NeZero P] :
    toEuclideanCLM (𝕜 := ℂ) (DFT.dft P)
        (WithLp.toLp 2 fun j : Fin P =>
          toEuclideanCLM (𝕜 := ℂ) (DFT.dft P) (EuclideanSpace.single 0 1) j * 1 ^ (j : ℕ)) =
      EuclideanSpace.single 0 1 := by
  ext y
  rw [AE.clm_apply', AE.single_apply']
  have hcol : ∀ j : Fin P,
      toEuclideanCLM (𝕜 := ℂ) (DFT.dft P) (EuclideanSpace.single 0 1) j = DFT.dft P j 0 := by
    intro j
    rw [AE.clm_apply', Finset.sum_eq_single 0]
    · rw [AE.single_apply', if_pos rfl, mul_one]
    · intro b _ hb
      rw [AE.single_apply', if_neg hb, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hsum := DFT.sum_star_dft_mul_dft P 0 y
  have hterm : ∀ j : Fin P, star (DFT.dft P j 0) * DFT.dft P j y =
      DFT.dft P y j * (DFT.dft P j 0 * 1 ^ (j : ℕ)) := by
    intro j
    rw [one_pow, mul_one, DFT.dft_apply, DFT.dft_apply, DFT.dft_apply, star_mul', DFT.star_scale]
    simp only [Fin.val_zero, mul_zero, pow_zero, star_one, mul_one]
    rw [mul_comm ((j : ℕ)) (y : ℕ), mul_comm]
  simp_rw [hcol]
  rw [← Finset.sum_congr rfl fun j _ => hterm j, hsum]
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy, Ne.symm hy]

/-- **`t = 0`.** For `F = 0`, `Count(F, P)` ends in `|0⟩ ⊗ W|0⟩`. -/
theorem countState_zero (n P : ℕ) [NeZero P] :
    countState P (fun _ : Qubits n => (0 : Fin 2)) =
      AE.pair (EuclideanSpace.single 0 1) (act (walsh n) (ket 0)) := by
  have hW := walsh_unitary n
  have ha : AA.goodProb (fun _ : Qubits n => (0 : Fin 2)) (act (walsh n) (ket 0)) = 0 := by
    simp [AA.goodProb]
  have hfix : act (grover (fun _ : Qubits n => (0 : Fin 2))) (act (walsh n) (ket 0)) =
      (1 : ℂ) • act (walsh n) (ket 0) := by
    rw [one_smul]
    exact AE.iter_eq_of_goodProb_zero hW ha
  rw [countState, countOp, AE.jointAct_mul, AE.jointAct_mul, AE.jointAct_kron_pair,
    AE.lambda_pair_eigen hfix, AE.jointAct_kron_pair, dft_dft_single_zero]

/-- **`t = 0`: the count is exact.** `F = 0` has no solution, and `Count(F, P)` outputs `t̃ = 0`
with certainty. -/
theorem count_exact_zero (n P : ℕ) [NeZero P] :
    solutions (fun _ : Qubits n => (0 : Fin 2)) = 0 ∧
    (∀ y : Fin P, countProb P (fun _ : Qubits n => (0 : Fin 2)) y = if y = 0 then 1 else 0) ∧
    ∑ y ∈ Finset.univ.filter (fun y : Fin P => output (2 ^ n) P y = 0),
      countProb P (fun _ : Qubits n => (0 : Fin 2)) y = 1 := by
  have hW := walsh_unitary n
  have hprob : ∀ y : Fin P, countProb P (fun _ : Qubits n => (0 : Fin 2)) y =
      if y = 0 then 1 else 0 := by
    intro y
    rw [countProb, countState_zero, AE.prob_firstMeas_one _ (AA.norm_act_ket_zero hW),
      AE.single_apply']
    split_ifs <;> simp
  refine ⟨by simp [solutions], hprob, ?_⟩
  have h0 : output (2 ^ n) P ((0 : Fin P) : ℕ) = 0 := by
    simp [output, AE.estimate]
  rw [Finset.sum_eq_single (0 : Fin P)]
  · rw [hprob, if_pos rfl]
  · intro b _ hb
    rw [hprob, if_neg hb]
  · intro h
    exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)).elim

/-! ## A small instance: `N = 4`, `t = 1` -/

/-- `F` on two qubits with the one solution `x = 00`. -/
def F₁ : Qubits 2 → Fin 2 :=
  fun x => if x = 0 then 1 else 0

theorem solutions_F₁ : solutions F₁ = 1 := by
  decide

/-- `F₁` satisfies Theorem 5's hypothesis `t ≤ N/2`. -/
theorem F₁_hyp : (solutions F₁ : ℝ) ≤ 2 ^ 2 / 2 := by
  rw [solutions_F₁]
  norm_num

/-- At `N = 4`, `t = 1`, `P = 4`, Theorem 5's bound is `π + π²/4`. -/
lemma bhtBound_small : bhtBound (2 ^ 2) 4 1 = Real.pi + Real.pi ^ 2 / 4 := by
  have h : Real.sqrt ((1 : ℕ) * ((2 ^ 2 : ℕ) : ℝ)) = 2 := by
    rw [show ((1 : ℕ) : ℝ) * ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by norm_num)
  rw [bhtBound, h]
  push_cast
  ring

/-- **Theorem 5 checked at `N = 4`, `t = 1`, `P = 4`.** Every outcome is within the bound
`π + π²/4 > 3`, so the conclusion holds outright. -/
theorem theorem5_small :
    Theorem5Conclusion (2 ^ 2) 4 (solutions F₁) (fun y : Fin 4 => (y : ℕ)) (countProb 4 F₁) := by
  refine ⟨countProb_nonneg F₁, countProb_sum F₁, ?_⟩
  have hev : ∀ y : Fin 4,
      |((solutions F₁ : ℕ) : ℝ) - output (2 ^ 2) 4 y| < bhtBound (2 ^ 2) 4 (solutions F₁) := by
    intro y
    rw [solutions_F₁, bhtBound_small, output]
    have hs0 : 0 ≤ AE.estimate 4 y := by unfold AE.estimate; positivity
    have hs1 : AE.estimate 4 y ≤ 1 := by
      unfold AE.estimate
      rw [sq_le_one_iff_abs_le_one]
      exact Real.abs_sin_le_one _
    have hpi := Real.pi_gt_three
    have hpi2 : 0 ≤ Real.pi ^ 2 / 4 := by positivity
    push_cast
    rw [abs_lt]
    constructor <;> nlinarith
  have hfilt : Finset.univ.filter (fun y : Fin 4 =>
      |((solutions F₁ : ℕ) : ℝ) - output (2 ^ 2) 4 y| < bhtBound (2 ^ 2) 4 (solutions F₁)) =
      Finset.univ := Finset.filter_true_of_mem fun y _ => hev y
  rw [hfilt, countProb_sum F₁]
  have hpi := Real.pi_gt_three
  rw [div_le_one (by positivity)]
  nlinarith

/-- **The success condition is not trivial.** At `N = 4`, `t = 1`, `P = 8`, the outcome `4` gives
`t̃ = 4`, and `|1 − 4| = 3` is not below the bound `π/2 + π²/16 < 2.2`. -/
theorem success_not_trivial :
    ¬ (|((solutions F₁ : ℕ) : ℝ) - output (2 ^ 2) 8 ((4 : Fin 8) : ℕ)| <
      bhtBound (2 ^ 2) 8 (solutions F₁)) := by
  have hsq : Real.sqrt ((1 : ℕ) * ((2 ^ 2 : ℕ) : ℝ)) = 2 := by
    rw [show ((1 : ℕ) : ℝ) * ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by push_cast; ring]
    exact Real.sqrt_sq (by norm_num)
  have hout : output (2 ^ 2) 8 ((4 : Fin 8) : ℕ) = 4 := by
    have h4 : ((4 : Fin 8) : ℕ) = 4 := rfl
    rw [output, AE.estimate, h4]
    have : Real.pi * (((4 : ℕ) : ℝ) / ((8 : ℕ) : ℝ)) = Real.pi / 2 := by
      push_cast
      ring
    rw [this, Real.sin_pi_div_two]
    norm_num
  rw [solutions_F₁, hout, bhtBound, hsq]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  push_cast
  rw [not_lt]
  have : |(1 : ℝ) - 4| = 3 := by norm_num [abs_of_neg]
  rw [this]
  nlinarith

/-! ## The printed count (issue CNT-4) -/

/-- BHT p. 8: "`C_F` performs exactly `P` Grover's iterations so that `P` evaluations of `F` are
required". For `P = 4` (`p = 2`, one qubit) the program calls controlled `S_F` three times, not
four: `C_F` applies `G_F` at most `P − 1` times. -/
theorem printed_count_false :
    (countProgram 2 1).calls CBox.F Call.ctrl = 3 ∧
      (countProgram 2 1).calls CBox.F Call.ctrl ≠ 2 ^ 2 := by
  refine ⟨by decide, by decide⟩

/-! ## The excluded corollaries at `t = 0` (issues CNT-5, CNT-6) -/

/-- **Corollary 3 is false at `t = 0`.** Its success event `|t − t̃| < t/c` is empty when `t = 0`,
for every output `t̃` and every `c`, so no algorithm meets it with probability `3/4`. -/
theorem cor3_event_empty_at_zero (c t' : ℝ) : ¬ |(0 : ℝ) - t'| < 0 / c := by
  rw [zero_div, not_lt]
  exact abs_nonneg _

/-- **`CountRel` never stops at `t = 0`.** For `F = 0`, every outcome of `Count(F, P)` with positive
probability is `f̃ = 0`, for every `P`. So the test "until `f̃ > 1`" never passes, and a majority or
median of such outcomes is `0` as well. -/
theorem countRel_test_fails_at_zero (n P : ℕ) [NeZero P] (y : Fin P)
    (hy : 0 < countProb P (fun _ : Qubits n => (0 : Fin 2)) y) : ¬ 1 < (y : ℕ) := by
  rw [(count_exact_zero n P).2.1 y] at hy
  split_ifs at hy with h
  · rw [h]
    simp
  · exact absurd hy (lt_irrefl 0)

/-! ## The median bound -/

/-- BHMT's `k = 1` bound is at most BHT's: `√(t(N−t)) ≤ √(tN)`. -/
theorem bound_le (N P t : ℕ) : bhmtBound N P 1 t ≤ bhtBound N P t := by
  have hs : Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) ≤ Real.sqrt ((t : ℝ) * N) := by
    apply Real.sqrt_le_sqrt
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hpi := Real.pi_pos
  rw [bhmtBound, bhtBound]
  push_cast
  have h1 : 2 * Real.pi * 1 * (Real.sqrt ((t : ℝ) * ((N : ℝ) - t)) / P) ≤
      2 * Real.pi / P * Real.sqrt ((t : ℝ) * N) := by
    rw [mul_one, mul_div_assoc', div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
      (Nat.cast_nonneg P)
  have h2 : Real.pi ^ 2 * 1 ^ 2 * ((N : ℝ) / (P : ℝ) ^ 2) = Real.pi ^ 2 / (P : ℝ) ^ 2 * N := by
    ring
  linarith

end

end QCertBench.COUNT.Sanity
