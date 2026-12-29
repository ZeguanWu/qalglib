import QAlgLib.LIUQDRIFT.Statement3
import QAlgLib.LIUQDRIFT.Sanity
import QAlgLib.LIUQDRIFT.Lemma8

/-!
# LIUQDRIFT, part 3: the hypotheses of the QSVT clause of Lemma 8 can hold together

The setting of `Sanity.lemma8_hyps` (part 1): `A_0 = 1` on one qubit with its trivial exact block
encoding (`α_0 = 1`, no ancilla), `ε = 1`, `p = 1/2` and `N_q = 700`, which satisfies (A1).
* `exists_good_sample`: some sample satisfies both inequalities of Lemma 8. By the first clause of
  Lemma 8 (`lemma8Sampling`, proved in part 1) they hold with probability at least `1/2`, so the event
  is not empty.
* `lemma8QSVT_hyps`: all hypotheses of `Lemma8QSVT` hold together, with `ξ = 1/4` and the norms
  `ν_k = ‖A_k‖`, and the block encodings over which the conclusion quantifies exist.
-/

namespace QAlgLib.LIUQDRIFT.Sanity3

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- Some sample satisfies both inequalities of Lemma 8 in the setting of `Sanity.lemma8_hyps`. -/
theorem exists_good_sample :
    ∃ K : Fin 700 → Fin 1, K ∈ Accurate (fun _ : Fin 1 => (1 : Op 1)) 1 700 ∧
      weightedTime (fun _ => (1 : ℝ)) (fun _ : Fin 1 => (1 : Op 1)) 700 K ≤
        2 / (1 / 2) * ∑ _k : Fin 1, (1 : ℝ) := by
  obtain ⟨hH, hA, hBE, hε, hε4, hp, hp1, hN, hA1⟩ := Sanity.lemma8_hyps
  have h := lemma8Sampling 1 (Fin 1) (fun _ => 1) hH hA (fun _ => 1) (fun _ => 0)
    (fun _ => BLOCKENC.trivialEnc 1) hBE 1 (1 / 2) hε hε4 hp hp1 700 hN hA1
  by_contra hne
  push Not at hne
  have h0 : ∀ E : Set (Fin 700 → Fin 1), (∀ K, K ∉ E) →
      KPTOMO.sampleProb (prob (fun _ : Fin 1 => (1 : Op 1))) 700 E = 0 := by
    intro E hE
    unfold KPTOMO.sampleProb
    exact Finset.sum_eq_zero fun K _ => Set.indicator_of_notMem (hE K) _
  rw [h0 _ fun K hK => absurd hK.2 (not_le.2 (hne K hK.1))] at h
  norm_num at h

/-- All hypotheses of `Lemma8QSVT` hold together: on the public data, positive factors `α_k`, `ε = 1`,
`p = 1/2`, `N_q = 700` and `ξ = 1/4`; on the `A_k`, the setting of `Sanity.lemma8_hyps` with the norms
`ν_k = ‖A_k‖`, and a sample with both inequalities; and block encodings of the `A_k` with the factors
`α_k` exist. -/
theorem lemma8QSVT_hyps :
    let A : Fin 1 → Op 1 := fun _ => 1
    let ν : Fin 1 → ℝ := fun k => ‖A k‖
    (∀ _k : Fin 1, (0 : ℝ) < 1) ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ 0 < 700 ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 ∧
      (∀ k, (A k).IsHermitian) ∧ (∀ k, A k ≠ 0) ∧ (∀ k, ‖A k‖ = ν k) ∧ (1 : ℝ) ≤ 4 * lam A ∧
      MeetsA1 (lam A) (2 ^ 1) 1 (1 / 2 / 2) 700 ∧
      (∃ K : Fin 700 → Fin 1, K ∈ Accurate A 1 700 ∧
        weightedTime (fun _ => (1 : ℝ)) A 700 K ≤ 2 / (1 / 2) * ∑ _k : Fin 1, (1 : ℝ)) ∧
      ∃ U : Fin 1 → Op (0 + 1), ∀ k, BLOCKENC.IsBlockEncoding 1 0 0 (A k) (U k) := by
  intro A ν
  obtain ⟨hH, hA, hBE, hε, hε4, hp, hp1, hN, hA1⟩ := Sanity.lemma8_hyps
  exact ⟨fun _ => one_pos, hε, hp, hp1, hN, by norm_num, by norm_num, hH, hA, fun _ => rfl, hε4,
    hA1, exists_good_sample, ⟨fun _ => BLOCKENC.trivialEnc 1, hBE⟩⟩

end

end QAlgLib.LIUQDRIFT.Sanity3
