import QCertBench.MEANBOUNDED.T5Prob

/-!
# MEANBOUNDED: Montanaro's Theorem 5 (`meanVar : MeanVar`)

* `sample_counts`: the sample is one copy (one `P`, one `Y`) and no use of `U`.
* `var_logs`: for `ε ≤ σ/3200`, with `x = σ/ε` and `ε′ = ε/(32σ)`: `log(1/ε′) ≤ 2 log x`,
  `log log(1/ε′) ≤ 2 log log x`, `1/ε′ = 32x`, `log x ≥ 3`, `log log x ≥ 1`.
* `var_cost`: the cost bounds, from Lemma 4's counts (`l2_runs_le`, `l2t_le`, `run_costs`).
* `meanVar : MeanVar`.
-/

namespace QCertBench.MEANBOUNDED

open QCertBench.CIRCUIT QCertBench.Query QCertBench.CODEACCESS Matrix MeasureTheory ProbabilityTheory

noncomputable section

lemma sample_counts (a g b c : ℕ) :
    copiesOf (sampleProg a g b c) = 1 ∧ usesOf (sampleProg a g b c) = 0 ∧
      samples (sampleProg a g b c) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [copiesOf, usesOf, samples, sampleProg, Program.calls, Program.queries, Circuit.count, callP,
      callY, BoxSym.call, List.countP_cons]

/-- The logarithms for `ε ≤ σ/3200`. -/
lemma var_logs {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) (hε0 : ε ≤ 1 / 3200 * σ) :
    Real.log (1 / (ε / (32 * σ))) ≤ 2 * Real.log (σ / ε) ∧
      Real.log (Real.log (1 / (ε / (32 * σ)))) ≤ 2 * Real.log (Real.log (σ / ε)) ∧
      1 / (ε / (32 * σ)) = 32 * (σ / ε) ∧ 3 ≤ Real.log (σ / ε) ∧ 1 ≤ Real.log (Real.log (σ / ε)) ∧
      ε / (32 * σ) ≤ 1 / 100 := by
  have hx : 3200 ≤ σ / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he2 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hinv : 1 / (ε / (32 * σ)) = 32 * (σ / ε) := by field_simp
  have hL3 : 3 ≤ Real.log (σ / ε) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [sq_nonneg (Real.exp 1)]
  have hLL1 : 1 ≤ Real.log (Real.log (σ / ε)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have hΛ : Real.log (1 / (ε / (32 * σ))) ≤ 2 * Real.log (σ / ε) := by
    rw [hinv, Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 32 ≤ Real.log (σ / ε) := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hΛpos : 0 < Real.log (1 / (ε / (32 * σ))) := by
    rw [hinv]
    exact Real.log_pos (by linarith)
  refine ⟨hΛ, ?_, hinv, hL3, hLL1, ?_⟩
  · calc Real.log (Real.log (1 / (ε / (32 * σ)))) ≤ Real.log (2 * Real.log (σ / ε)) :=
          Real.log_le_log hΛpos hΛ
      _ = Real.log 2 + Real.log (Real.log (σ / ε)) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log (Real.log (σ / ε)) := by linarith [Real.log_two_lt_d9]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- The arithmetic of Theorem 5's cost. -/
lemma var_arith {R' Rs T x Lx LLx Λ lam C₀ D : ℝ} (hR' : 0 ≤ R') (hC₀ : 0 < C₀) (hD : 0 < D)
    (hRs0 : 0 ≤ Rs) (hT0 : 0 ≤ T) (hRs : Rs ≤ (18 * C₀ + 4) * Λ * lam) (hΛ : Λ ≤ 2 * Lx)
    (hlam : lam ≤ 2 * LLx) (hΛ0 : 0 ≤ Λ) (hlam0 : 0 ≤ lam)
    (hT : T ≤ (2 * D + 1) * Real.sqrt Λ * (32 * x)) (hx : 1 ≤ x) (hL3 : 3 ≤ Lx) (hLL1 : 1 ≤ LLx) :
    1 + (R' * Rs + R' * Rs) ≤ (2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * D + 1)) * Lx * LLx ∧
      R' * (Rs * (2 * T)) + R' * (Rs * (2 * T)) ≤
        (2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * D + 1)) * x * (Lx * Real.sqrt Lx) * LLx ∧
      2 + (R' * (Rs * (12 * T)) + R' * (Rs * (12 * T))) ≤
        (2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * D + 1)) * x * (Lx * Real.sqrt Lx) * LLx := by
  have hc : 0 < 18 * C₀ + 4 := by linarith
  have hd : 0 < 2 * D + 1 := by linarith
  have hLx0 : 0 ≤ Lx := by linarith
  have hLLx0 : 0 ≤ LLx := by linarith
  have hsL : 1 ≤ Real.sqrt Lx := Real.one_le_sqrt.2 (by linarith)
  set A := 4 * (18 * C₀ + 4) * Lx * LLx with hA
  have hRsA : Rs ≤ A := by
    calc Rs ≤ (18 * C₀ + 4) * Λ * lam := hRs
      _ ≤ (18 * C₀ + 4) * (2 * Lx) * (2 * LLx) := by
          apply mul_le_mul _ hlam hlam0 (mul_nonneg hc.le (by linarith))
          exact mul_le_mul_of_nonneg_left hΛ hc.le
      _ = A := by rw [hA]; ring
  have hsqrt : Real.sqrt Λ ≤ 2 * Real.sqrt Lx := by
    calc Real.sqrt Λ ≤ Real.sqrt (4 * Lx) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt Lx := by
          rw [Real.sqrt_mul' _ hLx0, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set B := 64 * (2 * D + 1) * x * Real.sqrt Lx with hB
  have hTB : T ≤ B := by
    calc T ≤ (2 * D + 1) * Real.sqrt Λ * (32 * x) := hT
      _ ≤ (2 * D + 1) * (2 * Real.sqrt Lx) * (32 * x) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact mul_le_mul_of_nonneg_left hsqrt hd.le
      _ = B := by rw [hB]; ring
  set M := x * (Lx * Real.sqrt Lx) * LLx with hM
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ Lx * Real.sqrt Lx := by nlinarith
    have h2 : 1 ≤ x * (Lx * Real.sqrt Lx) := by nlinarith
    rw [hM]
    nlinarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hRT : Rs * T ≤ 256 * ((18 * C₀ + 4) * (2 * D + 1)) * M := by
    calc Rs * T ≤ A * B := mul_le_mul hRsA hTB hT0 hA0
      _ = 256 * ((18 * C₀ + 4) * (2 * D + 1)) * M := by rw [hA, hB, hM]; ring
  set Q := (18 * C₀ + 4) * (2 * D + 1) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hQ1 : 18 * C₀ + 4 ≤ Q := by
    rw [hQ]
    nlinarith
  have hLL : 1 ≤ Lx * LLx := by nlinarith
  have hK : (2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * D + 1)) = 2 + 6144 * (R' + 1) * Q := by
    rw [hQ]; ring
  rw [hK]
  have hRQM : 0 ≤ R' * (Q * M) := mul_nonneg hR' (mul_nonneg hQ0 (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · have h1 : R' * Rs ≤ R' * A := mul_le_mul_of_nonneg_left hRsA hR'
    have h2 : R' * A = 4 * (R' * (18 * C₀ + 4)) * (Lx * LLx) := by rw [hA]; ring
    have h3 : 0 ≤ R' * (18 * C₀ + 4) := mul_nonneg hR' hc.le
    have h4 : R' * (18 * C₀ + 4) ≤ R' * Q := mul_le_mul_of_nonneg_left hQ1 hR'
    have h5 : (2 + 6144 * (R' + 1) * Q) * Lx * LLx = (2 + 6144 * (R' + 1) * Q) * (Lx * LLx) := by ring
    rw [h5]
    nlinarith
  · have h1 : R' * (Rs * (2 * T)) = 2 * (R' * (Rs * T)) := by ring
    have h2 : R' * (Rs * T) ≤ R' * (256 * Q * M) := mul_le_mul_of_nonneg_left hRT hR'
    have h3 : (2 + 6144 * (R' + 1) * Q) * x * (Lx * Real.sqrt Lx) * LLx =
        (2 + 6144 * (R' + 1) * Q) * M := by rw [hM]; ring
    rw [h1, h3]
    nlinarith
  · have h1 : R' * (Rs * (12 * T)) = 12 * (R' * (Rs * T)) := by ring
    have h2 : R' * (Rs * T) ≤ R' * (256 * Q * M) := mul_le_mul_of_nonneg_left hRT hR'
    have h3 : (2 + 6144 * (R' + 1) * Q) * x * (Lx * Real.sqrt Lx) * LLx =
        (2 + 6144 * (R' + 1) * Q) * M := by rw [hM]; ring
    rw [h1, h3]
    nlinarith

/-- **Theorem 5's cost** for `ε ≤ σ/3200`, for every sample. -/
theorem var_cost {C₀ : ℝ} (hC₀ : 0 < C₀) (R' : ℕ) (a g b c : ℕ) (dec : Qubits b → ℝ) {σ ε : ℝ}
    (hσ : 0 < σ) (hε : 0 < ε) (hε0 : ε ≤ 1 / 3200 * σ) (y₀ : Qubits b) :
    ((copiesOf (sampleProg a g b c) + ∑ s : Bool, R' * ∑ j : Fin (l2k (ε / (32 * σ)) + 1),
        l2Runs C₀ (ε / (32 * σ)) j * copiesOf (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
          (aeBits (l2t dconst (ε / (32 * σ))))) : ℕ) : ℝ) ≤
        (2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * dconst + 1)) * Real.log (σ / ε) *
          Real.log (Real.log (σ / ε)) ∧
      ((usesOf (sampleProg a g b c) + ∑ s : Bool, R' * ∑ j : Fin (l2k (ε / (32 * σ)) + 1),
        l2Runs C₀ (ε / (32 * σ)) j * usesOf (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
          (aeBits (l2t dconst (ε / (32 * σ))))) : ℕ) : ℝ) ≤
        (2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * dconst + 1)) * (σ / ε) *
          Real.log (σ / ε) ^ ((3 : ℝ) / 2) * Real.log (Real.log (σ / ε)) ∧
      ((samples (sampleProg a g b c) + ∑ s : Bool, R' * ∑ j : Fin (l2k (ε / (32 * σ)) + 1),
        l2Runs C₀ (ε / (32 * σ)) j * samples (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
          (aeBits (l2t dconst (ε / (32 * σ))))) : ℕ) : ℝ) ≤
        (2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * dconst + 1)) * (σ / ε) *
          Real.log (σ / ε) ^ ((3 : ℝ) / 2) * Real.log (Real.log (σ / ε)) := by
  obtain ⟨hΛ, hlam', hinv, hL3, hLL1, hε'1⟩ := var_logs hσ hε hε0
  have hε'0 : 0 < ε / (32 * σ) := by positivity
  have hε'2 : ε / (32 * σ) < 1 / 2 := by linarith
  obtain ⟨hΛ3, hlam1, -, -, -⟩ := log_facts hε'0 hε'1
  obtain ⟨scop, suse, ssam⟩ := sample_counts a g b c
  have ht := l2t_pos hε'0 hε'2
  have hRs := l2_runs_le hC₀ hε'0 hε'1
  have htle := l2t_le hε'0 hε'1
  have hx3200 : 3200 ≤ σ / ε := by rw [le_div_iff₀ hε]; linarith
  have hRsval : (∑ j : Fin (l2k (ε / (32 * σ)) + 1), (l2Runs C₀ (ε / (32 * σ)) j : ℝ)) =
      (runs C₀ (1 / 10) + l2k (ε / (32 * σ)) * runs C₀ (1 / (10 * l2k (ε / (32 * σ)))) : ℝ) := by
    exact_mod_cast sum_l2Runs C₀ (ε / (32 * σ))
  have hT : (l2t dconst (ε / (32 * σ)) : ℝ) ≤
      (2 * dconst + 1) * Real.sqrt (Real.log (1 / (ε / (32 * σ)))) * (32 * (σ / ε)) := by
    rw [← hinv]
    calc (l2t dconst (ε / (32 * σ)) : ℝ)
        ≤ (2 * dconst + 1) * Real.sqrt (Real.log (1 / (ε / (32 * σ)))) / (ε / (32 * σ)) := htle
      _ = _ := by ring
  have key := var_arith (R' := (R' : ℝ)) (Nat.cast_nonneg _) hC₀ dconst_pos
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _) (hRsval ▸ hRs) hΛ hlam'
    (by linarith) (by linarith) hT (by linarith) hL3 hLL1
  have hcost := fun (s : Bool) (j : Fin (l2k (ε / (32 * σ)) + 1)) =>
    run_costs (a := a) (g := g) (c := c) (l2Dec (varDec dec σ y₀ s) j) ht
  have hcop : ∀ s : Bool,
      ∑ j : Fin (l2k (ε / (32 * σ)) + 1), (l2Runs C₀ (ε / (32 * σ)) j : ℝ) *
          (copiesOf (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
            (aeBits (l2t dconst (ε / (32 * σ))))) : ℝ) =
        ∑ j : Fin (l2k (ε / (32 * σ)) + 1), (l2Runs C₀ (ε / (32 * σ)) j : ℝ) := fun s =>
    Finset.sum_congr rfl fun j _ => by rw [(hcost s j).1, Nat.cast_one, mul_one]
  have huse : ∀ s : Bool,
      ∑ j : Fin (l2k (ε / (32 * σ)) + 1), (l2Runs C₀ (ε / (32 * σ)) j : ℝ) *
          (usesOf (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
            (aeBits (l2t dconst (ε / (32 * σ))))) : ℝ) ≤
        (∑ j : Fin (l2k (ε / (32 * σ)) + 1), (l2Runs C₀ (ε / (32 * σ)) j : ℝ)) *
          (2 * l2t dconst (ε / (32 * σ))) := fun s => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcost s j).2.1 (Nat.cast_nonneg _)
  have hsam : ∀ s : Bool,
      ∑ j : Fin (l2k (ε / (32 * σ)) + 1), (l2Runs C₀ (ε / (32 * σ)) j : ℝ) *
          (samples (runProg a g b c (l2Dec (varDec dec σ y₀ s) j)
            (aeBits (l2t dconst (ε / (32 * σ))))) : ℝ) ≤
        (∑ j : Fin (l2k (ε / (32 * σ)) + 1), (l2Runs C₀ (ε / (32 * σ)) j : ℝ)) *
          (12 * l2t dconst (ε / (32 * σ))) := fun s => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcost s j).2.2 (Nat.cast_nonneg _)
  have hR'0 : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
  rw [rpow_three_halves (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · push_cast
    rw [Fintype.sum_bool, hcop true, hcop false, scop, Nat.cast_one]
    exact key.1
  · push_cast
    rw [Fintype.sum_bool, suse, Nat.cast_zero, zero_add]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (huse true) hR'0)
      (mul_le_mul_of_nonneg_left (huse false) hR'0)) ?_
    exact key.2.1
  · push_cast
    rw [Fintype.sum_bool, ssam]
    push_cast
    refine le_trans (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (hsam true) hR'0)
      (mul_le_mul_of_nonneg_left (hsam false) hR'0))) ?_
    exact key.2.2

theorem meanVar : MeanVar := by
  obtain ⟨C₀, hC₀, hcore⟩ := median_core
  obtain ⟨Cm, hCm⟩ := MEDIAN.statement.{0} (1 / 5) (by norm_num)
  set R' : ℕ := ⌈Cm * Real.log (1 / (1 / 9))⌉₊ with hR'
  refine ⟨C₀, dconst, 2 + 6144 * (R' + 1) * (18 * C₀ + 4) * (2 * dconst + 1), 1 / 3200, R', hC₀,
    by norm_num, ?_⟩
  intro a g b c dec σ ε hσ hε hε4
  refine ⟨fun P p Y code hP hY hvar Ω _ Pr _ V E hVm hEm hVE hEi hEw hVl hEl => ?_,
    fun hε0 y₀ => var_cost hC₀ R' a g b c dec hσ hε hε0 y₀⟩
  exact var_fail hcore (fun δ hδ t ht Ω _ P _ X μ ε' hX hXi hXb => hCm δ hδ t ht Ω P X μ ε' hX hXi hXb)
    (Nat.le_ceil _) hσ hε hε4 hP hY hvar hVm hEm hVE hEi hEw hVl hEl

end

end QCertBench.MEANBOUNDED
