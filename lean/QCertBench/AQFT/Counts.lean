import QCertBench.AQFT.Basic

/-!
# AQFT: the gates and their counts (`Counts`)

Barenco et al. (arXiv:quant-ph/9601018v1, p. 4): "we need `L` operations `A`, and
`(2L − m)(m − 1)/2` operations `B`"; Coppersmith (p. 4): "about `Lm` two-bit operations". Wire
`t`'s pass keeps `min(n - 1 - t, m - 1)` controlled phases, so there are
`∑_{u<n} min(u, m - 1)` in all, which is `(2n − m)(m − 1)/2` for `1 ≤ m ≤ n` and at most `n(m - 1)`.
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

variable {n : ℕ}

lemma length_filter_eq_sum {α : Type*} (L : List α) (p : α → Bool) :
    (L.filter p).length = (L.map fun a => if p a then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons a L ih => by_cases h : p a <;> simp [h, ih, add_comm]

/-- Wire `t`'s pass keeps `min(n - 1 - t, m - 1)` of its controlled phases. -/
lemma length_filter_finRange (N m : ℕ) :
    ((List.finRange N).filter (fun j : Fin N => decide ((j : ℕ) + 1 < m))).length =
      min N (m - 1) := by
  rw [length_filter_eq_sum, ← Fin.sum_univ_def]
  simp only [decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j + 1 < m then 1 else 0) N]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs <;> omega

/-- The number of controlled phases kept: `∑_t min(n - 1 - t, m - 1)`. -/
def keptPhases (n m : ℕ) : ℕ :=
  ∑ u ∈ Finset.range n, min u (m - 1)

lemma sum_finRange_min (m : ℕ) :
    ((List.finRange n).map fun t : Fin n => min (n - 1 - (t : ℕ)) (m - 1)).sum =
      keptPhases n m := by
  rw [← Fin.sum_univ_def, Fin.sum_univ_eq_sum_range (fun t => min (n - 1 - t) (m - 1)) n,
    Finset.sum_range_reflect (fun u => min u (m - 1)) n, keptPhases]

lemma count_ctrl_aqft (m : ℕ) :
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (aqftCircuit n m) = keptPhases n m := by
  rw [aqftCircuit_eq, ← sum_finRange_min]
  simp [Circuit.count, apass, reversal, List.countP_append, List.countP_flatMap,
    List.countP_map, Function.comp_def, hInstr, crInstr, swapInstr, ctrlPhaseAngle, phaseAngle,
    Gate.R, length_filter_finRange]

lemma count_H_aqft (m : ℕ) : Circuit.count (fun _ g => isH g) (aqftCircuit n m) = n := by
  rw [aqftCircuit_eq]
  simp [Circuit.count, apass, reversal, List.countP_append, List.countP_flatMap,
    List.countP_map, Function.comp_def, hInstr, crInstr, swapInstr, isH]

lemma count_SWAP_aqft (m : ℕ) : Circuit.count (fun _ g => isSWAP g) (aqftCircuit n m) = n / 2 := by
  rw [aqftCircuit_eq]
  simp [Circuit.count, apass, reversal, List.countP_append, List.countP_flatMap,
    List.countP_map, Function.comp_def, hInstr, crInstr, swapInstr, isSWAP]

lemma size_aqft (m : ℕ) : Circuit.size (aqftCircuit n m) = n + keptPhases n m + n / 2 := by
  rw [aqftCircuit_eq]
  simp only [Circuit.size, apass, reversal, List.length_append, List.length_flatMap,
    List.length_cons, List.length_map, List.length_finRange, length_filter_finRange]
  rw [← sum_finRange_min, add_comm n]
  congr 1
  rw [List.sum_map_add]
  simp

lemma keptPhases_le (n m : ℕ) : keptPhases n m ≤ n * (m - 1) := by
  unfold keptPhases
  calc ∑ u ∈ Finset.range n, min u (m - 1) ≤ ∑ _u ∈ Finset.range n, (m - 1) :=
        Finset.sum_le_sum fun u _ => min_le_right _ _
    _ = n * (m - 1) := by simp

/-- `2 ∑_{u<n} min(u, m - 1) = (2n − m)(m − 1)` for `n ≥ m - 1`. -/
lemma two_mul_keptPhases {m : ℕ} (hm : 1 ≤ m) :
    ∀ n, m - 1 ≤ n → 2 * keptPhases n m = (2 * n - m) * (m - 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    unfold keptPhases
    rw [Finset.sum_congr rfl fun u hu => min_eq_left (Finset.mem_range.1 hu).le, mul_comm,
      Finset.sum_range_id_mul_two, show 2 * (m - 1) - m = m - 1 - 1 by omega, mul_comm]
  | succ n hn ih =>
    unfold keptPhases at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih, min_eq_right hn]
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
    · simp
    · rw [show 2 * (n + 1) - m = (2 * n - m) + 2 by omega]
      ring

/-- **BEST p. 4; Cop p. 4.** -/
theorem counts : Counts := by
  intro n m
  refine ⟨?_, count_H_aqft m, count_SWAP_aqft m, ?_, fun hm hmn => ?_⟩
  · intro i hi
    rw [aqftCircuit, List.mem_filter] at hi
    obtain ⟨hi, hk⟩ := hi
    rcases mem_qftCircuit hi with ⟨t, rfl⟩ | ⟨t, j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl rfl
    · rw [keep_crInstr, decide_eq_true_eq] at hk
      have := j.isLt
      exact Or.inr (Or.inr ⟨j + 1, by omega, hk, by omega, ctrlPhaseAngle_crInstr t j⟩)
    · exact Or.inr (Or.inl rfl)
  · rw [count_ctrl_aqft]
    exact (keptPhases_le n m).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · have h2 := two_mul_keptPhases hm n (by omega)
    have hc : keptPhases n m = (2 * n - m) * (m - 1) / 2 := by omega
    refine ⟨by rw [count_ctrl_aqft, hc], by rw [size_aqft, hc]⟩

end

end QCertBench.AQFT
