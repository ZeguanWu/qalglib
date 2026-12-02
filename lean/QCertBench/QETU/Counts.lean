import QCertBench.QETU.Circuit

/-!
# QETU: the query counts of Figs. 1(c) and 7

`count_shape`: a count that ignores elementary gates is the sum over the `d` calls. Fig. 1(c) calls
the box `d` times, `⌊d/2⌋` as controlled `U` (even `j`) and `⌈d/2⌉` as controlled `U†` (odd `j`); Fig. 7
the same with `V` and `V†`. Each figure has `7d + 6` instructions.
-/

namespace QCertBench.QETU

open QCertBench.CIRCUIT QCertBench.Query

noncomputable section

variable {n : ℕ}

lemma countP_rotX {ι : Type} {size : ι → ℕ} {acc : ι → Access} (p : ∀ k, QSym ι size acc k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) (φ : ℝ) :
    List.countP (fun i => p i.arity i.gate) (rotX (ι := ι) (size := size) (acc := acc) n φ) = 0 := by
  simp [rotX, Program.ofCircuit, hp]

lemma count_shape {ι : Type} {size : ι → ℕ} {acc : ι → Access} (p : ∀ k, QSym ι size acc k → Bool)
    (hp : ∀ k (g : Gate k), p k (Sum.inl g) = false) (call : ℕ → Instr (QSym ι size acc) (1 + n))
    {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    Circuit.count p (shape call Φ) =
      ∑ j : Fin d, (if p (call (j.val + 1)).arity (call (j.val + 1)).gate then 1 else 0) := by
  unfold Circuit.count shape
  rw [List.countP_append, List.countP_flatMap, countP_rotX p hp, zero_add, List.map_reverse,
    List.sum_reverse, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, List.countP_cons, countP_rotX p hp, zero_add]

lemma sum_odd (d : ℕ) : ∑ j : Fin d, (if Odd (j.val + 1) then 1 else 0) = (d + 1) / 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    split_ifs with h
    · rw [Nat.odd_iff] at h
      omega
    · rw [Nat.odd_iff] at h
      omega

lemma sum_even (d : ℕ) : ∑ j : Fin d, (if Odd (j.val + 1) then 0 else 1) = d / 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih]
    split_ifs with h
    · rw [Nat.odd_iff] at h
      omega
    · rw [Nat.odd_iff] at h
      omega

lemma size_shape {ι : Type} {size : ι → ℕ} {acc : ι → Access}
    (call : ℕ → Instr (QSym ι size acc) (1 + n)) {d : ℕ} (Φ : Fin (d + 1) → ℝ) :
    Circuit.size (shape call Φ) = 7 * d + 6 := by
  simp [Circuit.size, shape, rotX, Program.ofCircuit, List.length_flatMap, Function.comp_def]
  ring

lemma callU_of_odd {j : ℕ} (h : Odd j) :
    callU n j = ⟨Sum.inr ⟨(), BoxSym.ctrlInv rfl rfl⟩, Function.Embedding.refl _⟩ := by
  rw [callU, if_pos h]

lemma callU_of_not_odd {j : ℕ} (h : ¬ Odd j) :
    callU n j = ⟨Sum.inr ⟨(), BoxSym.ctrl rfl⟩, Function.Embedding.refl _⟩ := by
  rw [callU, if_neg h]

lemma callV_of_odd {j : ℕ} (h : Odd j) :
    callV n j = ⟨Sum.inr ⟨(), BoxSym.inv rfl⟩, Function.Embedding.refl _⟩ := by
  rw [callV, if_pos h]

lemma callV_of_not_odd {j : ℕ} (h : ¬ Odd j) :
    callV n j = ⟨Sum.inr ⟨(), BoxSym.fwd⟩, Function.Embedding.refl _⟩ := by
  rw [callV, if_neg h]

theorem queries_proof : Queries := by
  intro n d Φ
  have hU : ∀ c : Call, Program.calls () c (qetu n Φ) =
      ∑ j : Fin d, (if Odd (j.val + 1) then (if c = Call.ctrlInv then 1 else 0)
        else (if c = Call.ctrl then 1 else 0)) := fun c => by
    rw [Program.calls, qetu, count_shape _ (fun _ _ => rfl)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Odd (j.val + 1)
    · rw [callU_of_odd h, if_pos h]
      cases c <;> rfl
    · rw [callU_of_not_odd h, if_neg h]
      cases c <;> rfl
  have hV : ∀ c : Call, Program.calls () c (qetuV n Φ) =
      ∑ j : Fin d, (if Odd (j.val + 1) then (if c = Call.inv then 1 else 0)
        else (if c = Call.fwd then 1 else 0)) := fun c => by
    rw [Program.calls, qetuV, count_shape _ (fun _ _ => rfl)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : Odd (j.val + 1)
    · rw [callV_of_odd h, if_pos h]
      cases c <;> rfl
    · rw [callV_of_not_odd h, if_neg h]
      cases c <;> rfl
  refine ⟨?_, ?_, ?_, size_shape _ Φ, ?_, ?_, ?_, size_shape _ Φ⟩
  · rw [Program.queries, qetu, count_shape _ (fun _ _ => rfl)]
    have h1 : ∀ j : Fin d, (if ((callU n (j.val + 1)).gate).isRight then 1 else 0) = 1 := fun j => by
      by_cases h : Odd (j.val + 1)
      · rw [callU_of_odd h]; rfl
      · rw [callU_of_not_odd h]; rfl
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · rw [hU]
    simpa using sum_even d
  · rw [hU]
    simpa using sum_odd d
  · rw [Program.queries, qetuV, count_shape _ (fun _ _ => rfl)]
    have h1 : ∀ j : Fin d, (if ((callV n (j.val + 1)).gate).isRight then 1 else 0) = 1 := fun j => by
      by_cases h : Odd (j.val + 1)
      · rw [callV_of_odd h]; rfl
      · rw [callV_of_not_odd h]; rfl
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · rw [hV]
    simpa using sum_even d
  · rw [hV]
    simpa using sum_odd d

end

end QCertBench.QETU
