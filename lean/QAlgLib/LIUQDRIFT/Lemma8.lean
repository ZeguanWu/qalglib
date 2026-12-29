import QAlgLib.LIUQDRIFT.Lemma4

/-!
# LIUQDRIFT: Lemma 8, first clause (Liu et al., App. D)

`Liu26` (arXiv:2610.18589v1), proof of Lemma 8 on p. 19:

* (D2) `E 𝒯 = ∑_j E[α_{K_j} τ_{K_j}] = N_q ∑_k (‖A_k‖/λ) α_k λ/(N_q‖A_k‖) = ∑_k α_k`
  (`sum_weight_mul_weightedTime`), for every `N_q ≥ 1`;
* Markov's inequality: `Pr(𝒯 > (2/p)∑_k α_k) ≤ p/2` (`sampleProb_weightedTime_gt_le`);
* Lemma 4 at failure probability `p/2`: `Pr(‖V − e^{iA}‖ > ε) ≤ p/2`;
* the union bound gives both with probability at least `1 − p`.
-/

namespace QAlgLib.LIUQDRIFT

open Matrix Finset QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {ι : Type*} [Fintype ι] {A : ι → Matrix n n ℂ}

/-- **(D2)**: `E 𝒯 = ∑_k α_k`. -/
lemma sum_weight_mul_weightedTime (hA : ∀ k, A k ≠ 0) (h : 0 < lam A) (α : ι → ℝ) {N : ℕ}
    (hN : 0 < N) :
    ∑ K : Fin N → ι, (∏ j, prob A (K j)) * weightedTime α A N K = ∑ k, α k := by
  classical
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hg : ∀ k, prob A k * (α k * time A N k) = α k / N := by
    intro k
    have hk : 0 < ‖A k‖ := norm_pos_iff.2 (hA k)
    unfold prob time
    field_simp
  calc ∑ K : Fin N → ι, (∏ j, prob A (K j)) * weightedTime α A N K
      = ∑ j : Fin N, ∑ K : Fin N → ι, (∏ i, prob A (K i)) * (α (K j) * time A N (K j)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [weightedTime, Finset.mul_sum]
    _ = ∑ j : Fin N, ∑ k, prob A k * (α k * time A N k) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        exact KPTOMO.sum_weight_mul_apply (sum_prob h) j (fun k => α k * time A N k)
    _ = ∑ j : Fin N, ∑ k, α k / N := by simp only [hg]
    _ = ∑ k, α k := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div]
        field_simp

/-- **Markov's inequality** for `𝒯`: `Pr(𝒯 > (2/p)∑_k α_k) ≤ p/2`. -/
lemma sampleProb_weightedTime_gt_le (hA : ∀ k, A k ≠ 0) (h : 0 < lam A) {α : ι → ℝ}
    (hα : ∀ k, 0 < α k) {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : 0 < N) :
    KPTOMO.sampleProb (prob A) N {K | 2 / p * ∑ k, α k < weightedTime α A N K} ≤ p / 2 := by
  have hne : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    simp [lam] at h
  have hS : 0 < ∑ k, α k := Finset.sum_pos (fun k _ => hα k) Finset.univ_nonempty
  set c : ℝ := 2 / p * ∑ k, α k with hc
  have hc0 : 0 < c := by positivity
  have hT : ∀ K : Fin N → ι, 0 ≤ weightedTime α A N K := fun K =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hα _).le (by unfold time; positivity)
  have hw : ∀ K : Fin N → ι, 0 ≤ ∏ j, prob A (K j) :=
    fun K => KPTOMO.weight_nonneg (fun k => prob_nonneg k) K
  have hpt : ∀ K : Fin N → ι, {K | c < weightedTime α A N K}.indicator (fun K => ∏ j, prob A (K j)) K ≤
      (∏ j, prob A (K j)) * weightedTime α A N K / c := by
    intro K
    by_cases hK : K ∈ {K | c < weightedTime α A N K}
    · rw [Set.indicator_of_mem hK, le_div_iff₀ hc0]
      exact mul_le_mul_of_nonneg_left (le_of_lt hK) (hw K)
    · rw [Set.indicator_of_notMem hK]
      exact div_nonneg (mul_nonneg (hw K) (hT K)) hc0.le
  calc KPTOMO.sampleProb (prob A) N {K | c < weightedTime α A N K}
      ≤ ∑ K : Fin N → ι, (∏ j, prob A (K j)) * weightedTime α A N K / c :=
        Finset.sum_le_sum fun K _ => hpt K
    _ = (∑ k, α k) / c := by rw [← Finset.sum_div, sum_weight_mul_weightedTime hA h α hN]
    _ = p / 2 := by rw [hc]; field_simp

/-- **Lemma 8, first clause** (`Liu26` p. 9; proof p. 19). -/
theorem lemma8Sampling : Lemma8Sampling := by
  intro n ι _ A hH hA α a U hU ε p hε hε4 hp hp1 Nq hN hA1
  classical
  have hlam : 0 < lam A := by linarith
  have hα : ∀ k, 0 < α k := fun k => (hU k).2.1
  have hcard : Fintype.card (Qubits n) = 2 ^ n := by simp [Qubits]
  have h4 := lemma4_prob hH hA hε hε4 (by positivity : 0 < p / 2) (by linarith : p / 2 < 1) hN
    (by rw [hcard]; exact hA1)
  have hm := sampleProb_weightedTime_gt_le hA hlam hα hp hN
  set E := Accurate A ε Nq ∩ {K | weightedTime α A Nq K ≤ 2 / p * ∑ k, α k} with hE
  have hsub : Eᶜ ⊆ (Accurate A ε Nq)ᶜ ∪ {K | 2 / p * ∑ k, α k < weightedTime α A Nq K} := by
    intro K hK
    simp only [hE, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hK
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact hK
  have hq : ∀ k, 0 ≤ prob A k := fun k => prob_nonneg k
  have h1 := KPTOMO.sampleProb_add_compl (N := Nq) (sum_prob hlam) E
  have h2 := KPTOMO.sampleProb_add_compl (N := Nq) (sum_prob hlam) (Accurate A ε Nq)
  have h3 := KPTOMO.sampleProb_mono (N := Nq) hq hsub
  have h5 := KPTOMO.sampleProb_union_le (N := Nq) hq (Accurate A ε Nq)ᶜ
    {K | 2 / p * ∑ k, α k < weightedTime α A Nq K}
  linarith

end

end QAlgLib.LIUQDRIFT
