import QAlgLib.LIUQDRIFT.Bias
import QAlgLib.LIUQDRIFT.Freedman

/-!
# LIUQDRIFT: Lemma 4 (Liu et al., App. A1)

`Liu26` (arXiv:2610.18589v1) proves Lemma 4 on p. 13 from Chen–Huang–Kueng–Tropp (`CHKT20`,
arXiv:2008.11751) Propositions 3.2 and 3.3:

* the bias `‖E V − e^{iA}‖ ≤ λ²/N_q ≤ ε/2` by the second condition of (A1) (`Bias.lean`);
* the fluctuation `Pr(‖V − E V‖ ≥ ε/2) ≤ 2d e^{−N_q ε²/(44λ²)} ≤ δ` by the first condition of (A1).
  `CHKT20` (App. B.1.c) apply the matrix Freedman inequality (`Freedman.lean`) to the martingale
  `Y_k = E^{N−k}(V_k ⋯ V_1 − E^k)` (`mart`), whose differences
  `E^{N−k−1}(V_{k+1} − E)V_k ⋯ V_1` have conditional mean zero and norm at most `R = 2λ/N_q`, with
  variance parameter `v = N_q R²`. With `t = ε/2 ≤ 2λ` the exponent is
  `t²/(2(v + Rt/3)) = N_q ε²/(32λ² + 8λε/3) ≥ N_q ε²/(44λ²)` (`CHKT20` do not write out this step;
  `32 + 32/3 = 128/3 ≤ 44` uses `ε ≤ 4λ`).
* On the complement of `{‖V − EV‖ ≥ ε/2}`, `‖V − e^{iA}‖ < ε`.

The `O`-bound: the least positive integer with (A1) satisfies (A1), and it is at most
`68((λ²/ε²) log(2d/δ) + λ²/ε)`, since the first term of (A1) is at least `(11/4) log 2` (the remark of
p. 13: `ε ≤ 4λ`, `d ≥ 1`, `δ < 1`).
-/

namespace QAlgLib.LIUQDRIFT

open Matrix Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] {A : ι → Matrix n n ℂ}

/-! ## The martingale of `CHKT20` Proposition 3.3 -/

/-- `Y_k = E^{N−k}(V_k ⋯ V_1 − E^k)`, a function of the first `k` draws. -/
def mart (A : ι → Matrix n n ℂ) (N k : ℕ) (ω : Fin k → ι) : Matrix n n ℂ :=
  meanSeg A N ^ (N - k) * (orderedProd (segment A N) ω - meanSeg A N ^ k)

lemma mart_zero (N : ℕ) (ω : Fin 0 → ι) : mart A N 0 ω = 0 := by
  simp [mart, orderedProd]

lemma mart_self (N : ℕ) (ω : Fin N → ι) :
    mart A N N ω = orderedProd (segment A N) ω - meanSeg A N ^ N := by
  simp [mart]

lemma mart_succ_sub {N k : ℕ} (hk : k < N) (ω : Fin k → ι) (i : ι) :
    mart A N (k + 1) (Fin.snoc ω i) - mart A N k ω =
      meanSeg A N ^ (N - (k + 1)) *
        ((segment A N i - meanSeg A N) * orderedProd (segment A N) ω) := by
  have hpow : meanSeg A N ^ (N - k) = meanSeg A N ^ (N - (k + 1)) * meanSeg A N := by
    rw [← pow_succ]
    congr 1
    omega
  have hprod : orderedProd (segment A N) (Fin.snoc ω i) =
      segment A N i * orderedProd (segment A N) ω := by
    simp [orderedProd, Fin.init_snoc, Fin.snoc_last]
  simp only [mart]
  rw [hpow, hprod, pow_succ']
  noncomm_ring

/-- The differences have conditional mean zero. -/
lemma mart_mean (h : 0 < lam A) {N k : ℕ} (hk : k < N) (ω : Fin k → ι) :
    ∑ i, prob A i • (mart A N (k + 1) (Fin.snoc ω i) - mart A N k ω) = 0 := by
  have h0 : ∑ i, prob A i • (segment A N i - meanSeg A N) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sum_prob h, one_smul, meanSeg,
      sub_self]
  calc ∑ i, prob A i • (mart A N (k + 1) (Fin.snoc ω i) - mart A N k ω)
      = ∑ i, meanSeg A N ^ (N - (k + 1)) *
          ((prob A i • (segment A N i - meanSeg A N)) * orderedProd (segment A N) ω) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mart_succ_sub hk, ← mul_smul_comm, ← smul_mul_assoc]
    _ = meanSeg A N ^ (N - (k + 1)) *
          ((∑ i, prob A i • (segment A N i - meanSeg A N)) * orderedProd (segment A N) ω) := by
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = 0 := by rw [h0, Matrix.zero_mul, Matrix.mul_zero]

/-- The differences have norm at most `R = 2λ/N`. -/
lemma norm_mart_succ_sub_le [Nonempty n] (hH : ∀ k, (A k).IsHermitian) (hA : ∀ k, A k ≠ 0)
    (h : 0 < lam A) {N k : ℕ} (hN : 0 < N) (hk : k < N) (ω : Fin k → ι) (i : ι) :
    ‖mart A N (k + 1) (Fin.snoc ω i) - mart A N k ω‖ ≤ 2 * lam A / N := by
  rw [mart_succ_sub hk]
  have h1 := norm_meanSeg_pow_le hH h N (N - (k + 1))
  have h2 := norm_segment_sub_meanSeg_le hH hA h hN i
  have h3 := norm_orderedProd_le (norm_segment_le hH N) ω
  have hR : 0 ≤ 2 * lam A / N := by positivity
  calc ‖meanSeg A N ^ (N - (k + 1)) *
        ((segment A N i - meanSeg A N) * orderedProd (segment A N) ω)‖
      ≤ ‖meanSeg A N ^ (N - (k + 1))‖ *
          (‖segment A N i - meanSeg A N‖ * ‖orderedProd (segment A N) ω‖) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * (2 * lam A / N * 1) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) hR)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
    _ = 2 * lam A / N := by ring

/-! ## The probability bound -/

/-- **Lemma 4, the probability bound** (`Liu26` App. A1): for every positive integer `N` with (A1),
`‖V − e^{iA}‖ ≤ ε` with probability at least `1 − δ`. -/
theorem lemma4_prob (hH : ∀ k, (A k).IsHermitian) (hA : ∀ k, A k ≠ 0) {ε δ : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 4 * lam A) (hδ : 0 < δ) (hδ1 : δ < 1) {N : ℕ} (hN : 0 < N)
    (hA1 : MeetsA1 (lam A) (Fintype.card n) ε δ N) :
    1 - δ ≤ KPTOMO.sampleProb (prob A) N (Accurate A ε N) := by
  classical
  have hlam : 0 < lam A := by linarith
  have : Nonempty n := nonempty_of_lam_pos hlam
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hd : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  set R : ℝ := 2 * lam A / N with hRdef
  have hR : 0 < R := by positivity
  have htail := sampleProb_le_norm_le (q := prob A) (fun k => prob_nonneg k) (sum_prob hlam)
    (mart A N) hN (mart_zero N) (fun k hk ω => mart_mean hlam hk ω) hR
    (fun k hk ω i => norm_mart_succ_sub_le hH hA hlam hN hk ω i) (t := ε / 2) (by positivity)
  set L : ℝ := Real.log (2 * Fintype.card n / δ) with hL
  have hL0 : 0 ≤ L := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.2 Fintype.card_pos
    linarith
  have h1' : 44 * lam A ^ 2 * L ≤ N * ε ^ 2 := by
    have h1 := hA1.1
    calc 44 * lam A ^ 2 * L = 44 * lam A ^ 2 / ε ^ 2 * L * ε ^ 2 := by field_simp
      _ ≤ N * ε ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hkey : L ≤ (ε / 2) ^ 2 / (2 * (N * R ^ 2 + R * (ε / 2) / 3)) := by
    have e : (ε / 2) ^ 2 / (2 * (N * R ^ 2 + R * (ε / 2) / 3)) =
        N * ε ^ 2 / (32 * lam A ^ 2 + 8 * lam A * ε / 3) := by
      rw [hRdef]
      field_simp
      ring
    rw [e]
    have hden : 0 < 32 * lam A ^ 2 + 8 * lam A * ε / 3 := by positivity
    rw [le_div_iff₀ hden]
    have hden' : 32 * lam A ^ 2 + 8 * lam A * ε / 3 ≤ 44 * lam A ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hε4 hlam.le]
    calc L * (32 * lam A ^ 2 + 8 * lam A * ε / 3) ≤ L * (44 * lam A ^ 2) :=
          mul_le_mul_of_nonneg_left hden' hL0
      _ = 44 * lam A ^ 2 * L := by ring
      _ ≤ N * ε ^ 2 := h1'
  have hexp : 2 * (Fintype.card n : ℝ) *
      Real.exp (-((ε / 2) ^ 2 / (2 * (N * R ^ 2 + R * (ε / 2) / 3)))) ≤ δ := by
    have hpos : 0 < 2 * (Fintype.card n : ℝ) / δ := by positivity
    have h1 : Real.exp (-((ε / 2) ^ 2 / (2 * (N * R ^ 2 + R * (ε / 2) / 3)))) ≤ Real.exp (-L) :=
      Real.exp_le_exp.2 (neg_le_neg hkey)
    have hRe : Real.exp (-L) = δ / (2 * Fintype.card n) := by
      rw [Real.exp_neg, hL, Real.exp_log hpos, inv_div]
    rw [hRe] at h1
    calc 2 * (Fintype.card n : ℝ) *
          Real.exp (-((ε / 2) ^ 2 / (2 * (N * R ^ 2 + R * (ε / 2) / 3))))
        ≤ 2 * (Fintype.card n : ℝ) * (δ / (2 * Fintype.card n)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ := by field_simp
  have hbias := norm_mean_pow_sub_le hH hA hlam hN
  have hb2 : lam A ^ 2 / N ≤ ε / 2 := by
    have h2 := hA1.2
    rw [div_le_iff₀ hε] at h2
    rw [div_le_iff₀ hN']
    linarith
  have hsub : (Accurate A ε N)ᶜ ⊆ {ω | ε / 2 ≤ ‖mart A N N ω‖} := by
    intro ω hω
    simp only [Accurate, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_ofPred_eq, mart_self]
    have := norm_sub_le_norm_sub_add_norm_sub (orderedProd (segment A N) ω) (meanSeg A N ^ N)
      (QDRIFT.expI (∑ k, A k) 1)
    linarith
  have hcompl := KPTOMO.sampleProb_add_compl (N := N) (sum_prob hlam) (Accurate A ε N)
  have hmono := KPTOMO.sampleProb_mono (N := N) (fun k => prob_nonneg (A := A) k) hsub
  linarith

/-! ## The `O`-bound -/

/-- The least positive integer with (A1) satisfies (A1). -/
lemma meetsA1_leastNq (lam : ℝ) (d : ℕ) (ε δ : ℝ) : MeetsA1 lam d ε δ (leastNq lam d ε δ) := by
  have h : max (44 * lam ^ 2 / ε ^ 2 * Real.log (2 * d / δ)) (2 * lam ^ 2 / ε) ≤
      (leastNq lam d ε δ : ℝ) := by
    unfold leastNq
    rw [Nat.cast_max]
    exact (Nat.le_ceil _).trans (le_max_right _ _)
  exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩

/-- **The `O`-bound**: `N_q^⋆ ≤ 68((λ²/ε²) log(2d/δ) + λ²/ε)` when `0 < ε ≤ 4λ`, `d ≥ 1` and
`0 < δ < 1`. -/
lemma leastNq_le {lam : ℝ} {d : ℕ} {ε δ : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hε4 : ε ≤ 4 * lam)
    (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (leastNq lam d ε δ : ℝ) ≤ 68 * (lam ^ 2 / ε ^ 2 * Real.log (2 * d / δ) + lam ^ 2 / ε) := by
  set L : ℝ := Real.log (2 * d / δ) with hL
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have h2 : (2 : ℝ) ≤ 2 * d / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2
  have hlog2 := Real.log_two_gt_d9
  have hL0 : 0 ≤ L := by linarith
  have hr : 1 / 16 ≤ lam ^ 2 / ε ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  set X : ℝ := lam ^ 2 / ε ^ 2 * L + lam ^ 2 / ε with hX
  have hb0 : 0 ≤ lam ^ 2 / ε := by positivity
  have ha0 : 0 ≤ lam ^ 2 / ε ^ 2 * L := by positivity
  have hX1 : 1 ≤ 24 * X := by
    have : 1 / 16 * Real.log 2 ≤ lam ^ 2 / ε ^ 2 * L :=
      mul_le_mul hr hL2 (by linarith) (by positivity)
    nlinarith
  have hmax : max (44 * lam ^ 2 / ε ^ 2 * L) (2 * lam ^ 2 / ε) ≤ 44 * X := by
    refine max_le ?_ ?_
    · have : 44 * lam ^ 2 / ε ^ 2 * L = 44 * (lam ^ 2 / ε ^ 2 * L) := by ring
      rw [this, hX]
      nlinarith
    · have : 2 * lam ^ 2 / ε = 2 * (lam ^ 2 / ε) := by ring
      rw [this, hX]
      nlinarith
  have hmax0 : 0 ≤ max (44 * lam ^ 2 / ε ^ 2 * L) (2 * lam ^ 2 / ε) :=
    le_max_of_le_right (by positivity)
  have hceil := Nat.ceil_lt_add_one hmax0
  unfold leastNq
  rw [Nat.cast_max, Nat.cast_one, ← hL]
  refine max_le (by linarith) ?_
  linarith

/-- **Lemma 4** (`Liu26` p. 4; proof App. A1, p. 13), with the constant `C = 68`. -/
theorem lemma4 : Lemma4 := by
  refine ⟨68, fun n _ _ ι _ A hH hA ε δ hε hε4 hδ hδ1 => ⟨⟨meetsA1_leastNq _ _ _ _, ?_⟩,
    fun Nq hN hA1 => lemma4_prob hH hA hε hε4 hδ hδ1 hN hA1⟩⟩
  have hlam : 0 < lam A := by linarith
  have : Nonempty n := nonempty_of_lam_pos hlam
  exact leastNq_le hlam hε hε4 Fintype.card_pos hδ hδ1

end

end QAlgLib.LIUQDRIFT
