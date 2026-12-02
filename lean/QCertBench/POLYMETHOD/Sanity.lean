import QCertBench.POLYMETHOD.Statement
import QCertBench.QUERYPOLY.Sanity

/-!
# POLYMETHOD: sanity checks

The definitions are the printed ones and the hypotheses can hold, on the cases the brief names:
* OR and PARITY on `N = 2, 3` (`orFun_values`, `parityFun_values`); both are symmetric
  (`orFun_symmetric`, `parityFun_symmetric`), and OR is non-constant for `N ≥ 1`
  (`orFun_not_constant`);
* item `QUERYPOLY`'s one-query network `oneQuery` (`N = 1`, it queries `x₀` into the answer bit)
  computes OR (and PARITY) exactly, with zero error and with bounded error (`oneQuery_exact`,
  `oneQuery_zeroError`, `oneQuery_bounded`), with `T = 1`, consistent with `T ≥ N`, `T ≥ N/2` and
  `T ≥ (N + 1)/4`;
* `deg` and `degApprox` of a constant `0` are `0` (`deg_zero_fun`, `degApprox_zero_fun`).
-/

namespace QCertBench.POLYMETHOD

open MvPolynomial QCertBench.ADVPOS QCertBench.QUERYPOLY QCertBench.SYMMPOLY

noncomputable section

theorem orFun_values :
    orFun 2 ![0, 0] = 0 ∧ orFun 2 ![1, 0] = 1 ∧ orFun 2 ![0, 1] = 1 ∧ orFun 2 ![1, 1] = 1 := by
  decide

theorem parityFun_values :
    parityFun 3 ![0, 0, 0] = 0 ∧ parityFun 3 ![1, 0, 0] = 1 ∧ parityFun 3 ![1, 1, 0] = 0 ∧
      parityFun 3 ![1, 1, 1] = 1 := by
  decide

lemma exists_one_iff_weight_pos {N : ℕ} (x : Fin N → Fin 2) : (∃ i, x i = 1) ↔ 0 < SYMMPOLY.weight x := by
  rw [SYMMPOLY.weight, Finset.card_pos, Finset.filter_nonempty_iff]
  simp

theorem orFun_symmetric (N : ℕ) : IsSymmetricFn (orFun N) := by
  intro x y h
  simp only [orFun, exists_one_iff_weight_pos, h]

theorem parityFun_symmetric (N : ℕ) : IsSymmetricFn (parityFun N) := by
  intro x y h
  simp only [parityFun, h]

theorem orFun_not_constant (N : ℕ) (hN : 1 ≤ N) : ¬ IsConstantFn (orFun N) := by
  intro h
  have e0 : orFun N (fun _ => 0) = 0 := by
    unfold orFun
    exact if_neg (by simp)
  have e1 : orFun N (fun _ => 1) = 1 := by
    unfold orFun
    exact if_pos ⟨⟨0, hN⟩, rfl⟩
  have := h (fun _ => 0) (fun _ => 1)
  rw [e0, e1] at this
  exact absurd this (by decide)

/-! ## A network that computes OR on one bit -/

lemma accProb_oneQuery (x : Fin 1 → Fin 2) (b : Fin 2) :
    accProb oneQuery {(0, b, ())} x = if b = x 0 then 1 else 0 := by
  rw [accProb, probIn, Finset.sum_singleton, oneQuery_final]
  split_ifs <;> simp

lemma orFun_one (x : Fin 1 → Fin 2) : orFun 1 x = x 0 := by
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h
  · have : ¬ ∃ i, x i = 1 := by
      rintro ⟨i, hi⟩
      rw [Subsingleton.elim i 0, h] at hi
      exact absurd hi (by decide)
    rw [orFun, if_neg this, h]
  · rw [orFun, if_pos ⟨0, h⟩, h]

theorem oneQuery_exact : ComputesExactly oneQuery {(0, 1, ())} (orFun 1) := by
  intro x
  rw [accProb_oneQuery, orFun_one, bitR]
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;> simp [h]

theorem oneQuery_zeroError :
    ComputesZeroError oneQuery {(0, 0, ())} {(0, 1, ())} (orFun 1) := by
  refine ⟨by simp, fun x => ?_⟩
  rw [orFun_one, accProb_oneQuery, accProb_oneQuery]
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;> simp [h, accProb_oneQuery] <;> norm_num

theorem oneQuery_bounded : ComputesBoundedError oneQuery {(0, 1, ())} (orFun 1) := by
  intro x
  rw [accProb_oneQuery, orFun_one]
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;> simp [h] <;> norm_num

theorem parityFun_one (x : Fin 1 → Fin 2) : parityFun 1 x = orFun 1 x := by
  rw [orFun_one]
  rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h
  · have hw : SYMMPOLY.weight x = 0 := by
      rw [SYMMPOLY.weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      rw [Subsingleton.elim i 0, h]
      decide
    rw [parityFun, hw, h]
    decide
  · have hw : SYMMPOLY.weight x = 1 := by
      rw [SYMMPOLY.weight, Finset.card_eq_one]
      refine ⟨0, ?_⟩
      ext i
      simp [Subsingleton.elim i 0, h]
    rw [parityFun, hw, h]
    decide

theorem oneQuery_queries' : oneQuery.queries = 1 := oneQuery_queries

/-! ## `deg` of a constant -/

theorem deg_zero_fun (N : ℕ) : deg (fun _ : Fin N → Fin 2 => (0 : Fin 2)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨0, fun m hm => by simp at hm, by simp, fun x => by simp [bitR]⟩

theorem degApprox_zero_fun (N : ℕ) : degApprox (fun _ : Fin N → Fin 2 => (0 : Fin 2)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  refine ⟨0, fun m hm => by simp at hm, by simp, fun x => by simp [bitR]⟩

end

end QCertBench.POLYMETHOD
