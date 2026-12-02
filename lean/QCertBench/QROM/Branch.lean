import QCertBench.QROM.Basic

/-!
# QROM: one branching level on amplitudes

The steps of `branch` as maps of amplitudes, from `ψ` (the state before the level, ancilla at `|0⟩`)
to the state after the last leaf. The states after the steps are `ψ₁` (the AND with the off value of
the index bit), `ψ₂` (the left leaves), `ψ₃` (the merge of Fig. 6) and `ψ₄` (the right leaves). The
result: `ψ₄` has the ancilla holding `p ∧ b` (`psi4_andHolds`), and its image under the ideal AND is the
state with the leaf operation of the label's index applied (`andOp_psi4`).
-/

namespace QCertBench.QROM

open QCertBench.CIRCUIT QCertBench.AA QCertBench.ARITH QCertBench.MBU Matrix

noncomputable section

variable {n w : ℕ} {s : Fin w ↪ Fin n} {V : ℕ → Op w}

/-- The first gates of `branch`: AND with an off control on the index wire. -/
lemma act_computeOff (A : AndWires n) {ψ : State n} (hA : AncillaZero A.a ψ) (z : Qubits n) :
    act (gateOp (oneC Gate.X A.y ++ andCompute A ++ oneC Gate.X A.y)) ψ z =
      ψ (Function.update z A.a (z A.a + z A.x * (z A.y + 1))) := by
  have hχ : AncillaZero A.a (act (gateOp (oneC Gate.X A.y)) ψ) := by
    intro y hy
    rw [act_X]
    refine hA _ ?_
    rwa [Function.update_of_ne A.hya.symm]
  rw [act_app, act_app, act_X, act_andCompute A hχ, act_andOp_apply, act_X]
  have hsa : sig A (Function.update z A.y (z A.y + 1)) A.a = z A.a + z A.x * (z A.y + 1) := by
    rw [sig, Function.update_self, Function.update_of_ne A.hya.symm, Function.update_of_ne A.hxy,
      Function.update_self]
  have hsy : sig A (Function.update z A.y (z A.y + 1)) A.y = z A.y + 1 := by
    rw [sig, Function.update_of_ne A.hya, Function.update_self]
  have hlab : Function.update (sig A (Function.update z A.y (z A.y + 1))) A.y
      (sig A (Function.update z A.y (z A.y + 1)) A.y + 1) =
      Function.update z A.a (z A.a + z A.x * (z A.y + 1)) := by
    rw [hsy, add_add_cancel]
    funext t
    by_cases hta : t = A.a
    · subst hta
      rw [Function.update_of_ne A.hya.symm, hsa, Function.update_self]
    · by_cases hty : t = A.y
      · subst hty
        rw [Function.update_self, Function.update_of_ne hta]
      · rw [Function.update_of_ne hty, Function.update_of_ne hta, sig, Function.update_of_ne hta,
          Function.update_of_ne hty]
  rw [hlab]

section Steps

variable {p b a : Fin n} (hpb : p ≠ b) (hpa : p ≠ a) (hba : b ≠ a)
  (hOp : OffS s p) (hOb : OffS s b) (hOa : OffS s a)
  {ψ ψ₁ ψ₂ ψ₃ ψ₄ : State n} (hA : ∀ z, z a ≠ 0 → ψ z = 0)
  {ℓL ℓR : Qubits n → ℕ}
  (h₁ : ∀ z, ψ₁ z = ψ (Function.update z a (z a + z p * (z b + 1))))
  (h₂ : ∀ z, ψ₂ z = if z a = 1 then act (embed s (V (ℓL z))) ψ₁ z else ψ₁ z)
  (h₃ : ∀ z, ψ₃ z = ψ₂ (Function.update z a (z a + z p)))
  (h₄ : ∀ z, ψ₄ z = if z a = 1 then act (embed s (V (ℓR z))) ψ₃ z else ψ₃ z)
  (hℓL : ∀ z c, ℓL (Function.update z a c) = ℓL z)
  (hℓR : ∀ z c, ℓR (Function.update z a c) = ℓR z)

include hpb hpa hba hOp hOb hOa hA h₁

/-- An operator on the system register, on `ψ₁`, at a label with the ancilla at `1`. -/
lemma act_psi1 (M : Op w) {y : Qubits n} (hy : y a = 1) :
    act (embed s M) ψ₁ y =
      if y p = 1 ∧ y b = 0 then act (embed s M) ψ (Function.update y a 0) else 0 := by
  have hbit : ∀ c e : Fin 2, ¬ (c = 1 ∧ e = 0) → 1 + c * (e + 1) = 1 := by decide
  have hbit' : (1 : Fin 2) + 1 * (0 + 1) = 0 := by decide
  by_cases hc : y p = 1 ∧ y b = 0
  · rw [ite_eq_left hc]
    refine act_embed_congr M (comp_update hOa y 0).symm fun v => ?_
    rw [h₁, fill_off hOa, fill_off hOp, fill_off hOb, hy, hc.1, hc.2, hbit', fill_update hOa]
  · rw [ite_eq_right hc]
    refine act_embed_zero M fun v => ?_
    rw [h₁, fill_off hOa, fill_off hOp, fill_off hOb, hy, hbit _ _ hc]
    refine hA _ ?_
    rw [Function.update_self]
    decide

include h₂ h₃

/-- `ψ₃` at a label with the ancilla at `1`: the amplitude of `ψ` if `p` and `b` are on, else `0`. -/
lemma psi3_one {u : Qubits n} (hu : u a = 1) :
    ψ₃ u = if u p = 1 ∧ u b = 1 then ψ (Function.update u a 0) else 0 := by
  rw [h₃, hu]
  rcases bit_cases (u p) with hc | hc
  · have hupd : Function.update u a (1 + u p) = u := by
      rw [hc, add_zero, ← hu, Function.update_eq_self]
    have h0 : ¬ (u p = 1 ∧ u b = 0) := by simp [hc]
    have h1 : ¬ (u p = 1 ∧ u b = 1) := by simp [hc]
    rw [hupd, h₂, ite_eq_left hu, act_psi1 hpb hpa hba hOp hOb hOa hA h₁ _ hu, ite_eq_right h0, ite_eq_right h1]
  · have hya : Function.update u a (1 + u p) a = 0 := by
      rw [Function.update_self, hc]
      rfl
    have hyp : Function.update u a (1 + u p) p = 1 := by
      rw [Function.update_of_ne hpa, hc]
    have hyb : Function.update u a (1 + u p) b = u b := Function.update_of_ne hba _ _
    rw [h₂, ite_eq_right (by rw [hya]; decide), h₁, hya, hyp, hyb, Function.update_idem, zero_add, one_mul]
    rcases bit_cases (u b) with he | he
    · have h1 : ¬ (u p = 1 ∧ u b = 1) := by simp [he]
      rw [he, ite_eq_right (by simp)]
      exact hA _ (by simp)
    · rw [he, ite_eq_left ⟨hc, rfl⟩]
      rfl

include hℓL

/-- `ψ₃` at a label with the ancilla at `0`. -/
lemma psi3_zero {y : Qubits n} (hy : y a = 0) :
    ψ₃ y = if y p = 1 then
      (if y b = 0 then act (embed s (V (ℓL y))) ψ y else 0) else ψ y := by
  rw [h₃, hy]
  rcases bit_cases (y p) with hc | hc
  · rw [hc, add_zero, ← hy, Function.update_eq_self, h₂, hy, ite_eq_right (by decide), h₁, hy, hc,
      ite_eq_right (by decide)]
    simp only [zero_mul, add_zero]
    rw [← hy, Function.update_eq_self]
  · have hu : Function.update y a (0 + y p) a = 1 := by
      rw [Function.update_self, hc]
      rfl
    have hup : Function.update y a (0 + y p) p = 1 := by
      rw [Function.update_of_ne hpa, hc]
    have hub : Function.update y a (0 + y p) b = y b := Function.update_of_ne hba _ _
    rw [h₂, ite_eq_left hu, act_psi1 hpb hpa hba hOp hOb hOa hA h₁ _ hu, hup, hub, hℓL,
      Function.update_idem, hc, ite_eq_left rfl]
    have hupd : Function.update y a 0 = y := by
      rw [← hy, Function.update_eq_self]
    simp only [true_and, hupd]

/-- An operator on the system register, on `ψ₃`, at a label with the ancilla at `1`. -/
lemma act_psi3 (M : Op w) {y : Qubits n} (hy : y a = 1) :
    act (embed s M) ψ₃ y =
      if y p = 1 ∧ y b = 1 then act (embed s M) ψ (Function.update y a 0) else 0 := by
  have hf : ∀ v, ψ₃ (fill s v y) =
      if y p = 1 ∧ y b = 1 then ψ (fill s v (Function.update y a 0)) else 0 := by
    intro v
    rw [psi3_one hpb hpa hba hOp hOb hOa hA h₁ h₂ h₃ (by rw [fill_off hOa, hy]), fill_off hOp,
      fill_off hOb, fill_update hOa]
  by_cases hc : y p = 1 ∧ y b = 1
  · rw [ite_eq_left hc]
    refine act_embed_congr M (comp_update hOa y 0).symm fun v => ?_
    rw [hf, ite_eq_left hc]
  · rw [ite_eq_right hc]
    refine act_embed_zero M fun v => ?_
    rw [hf, ite_eq_right hc]

include h₄

/-- `ψ₄` has the ancilla holding `p ∧ b`. -/
lemma psi4_andHolds (y : Qubits n) (hne : y a ≠ y p * y b) : ψ₄ y = 0 := by
  rcases bit_cases (y a) with hy | hy
  · have hpb1 : y p = 1 ∧ y b = 1 := by
      rcases bit_cases (y p) with h | h <;> rcases bit_cases (y b) with h' | h' <;>
        simp_all
    rw [h₄, ite_eq_right (by rw [hy]; decide), psi3_zero hpb hpa hba hOp hOb hOa hA h₁ h₂ h₃ hℓL hy,
      hpb1.1, hpb1.2, ite_eq_left rfl, ite_eq_right (by decide)]
  · have hn : ¬ (y p = 1 ∧ y b = 1) := by
      rintro ⟨h, h'⟩
      apply hne
      rw [hy, h, h']
      rfl
    rw [h₄, ite_eq_left hy, act_psi3 hpb hpa hba hOp hOb hOa hA h₁ h₂ h₃ hℓL _ hy, ite_eq_right hn]

include hℓR

/-- The image of `ψ₄` under the ideal AND: the operation of the label's index, or the identity. -/
lemma andOp_psi4 (z : Qubits n) :
    ψ₄ (Function.update z a (z a + z p * z b)) =
      if z p = 1 then
        act (embed s (V (if z b = 1 then ℓR z else ℓL z))) ψ z
      else ψ z := by
  rcases bit_cases (z a) with ha | ha
  · rcases bit_cases (z p) with hc | hc
    · have hupd : Function.update z a (z a + z p * z b) = z := by
        rw [hc, zero_mul, add_zero, Function.update_eq_self]
      rw [hupd, h₄, ha, ite_eq_right (by decide), psi3_zero hpb hpa hba hOp hOb hOa hA h₁ h₂ h₃ hℓL ha, hc,
        ite_eq_right (by decide), ite_eq_right (by decide)]
    · rcases bit_cases (z b) with he | he
      · have hupd : Function.update z a (z a + z p * z b) = z := by
          rw [he, mul_zero, add_zero, Function.update_eq_self]
        rw [hupd, h₄, ha, ite_eq_right (by decide), psi3_zero hpb hpa hba hOp hOb hOa hA h₁ h₂ h₃ hℓL ha, hc,
          he, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (by decide)]
      · have hy : Function.update z a (z a + z p * z b) a = 1 := by
          rw [Function.update_self, ha, hc, he]
          rfl
        have hzz : Function.update (Function.update z a (z a + z p * z b)) a 0 = z := by
          rw [Function.update_idem, ← ha, Function.update_eq_self]
        have hp' : Function.update z a (z a + z p * z b) p = 1 := by
          rw [Function.update_of_ne hpa, hc]
        have hb' : Function.update z a (z a + z p * z b) b = 1 := by
          rw [Function.update_of_ne hba, he]
        rw [h₄, ite_eq_left hy, act_psi3 hpb hpa hba hOp hOb hOa hA h₁ h₂ h₃ hℓL _ hy, ite_eq_left ⟨hp', hb'⟩,
          hzz, hℓR, ite_eq_left hc, ite_eq_left he]
  · have hzero : ∀ ℓ, act (embed s (V ℓ)) ψ z = 0 := fun ℓ =>
      act_embed_zero _ fun v => hA _ (by rw [fill_off hOa, ha]; decide)
    have hψ : ψ z = 0 := hA z (by rw [ha]; decide)
    have hR : (if z p = 1 then
        act (embed s (V (if z b = 1 then ℓR z else ℓL z))) ψ z else ψ z) = 0 := by
      split
      · exact hzero _
      · exact hψ
    rw [hR]
    apply psi4_andHolds hpb hpa hba hOp hOb hOa hA h₁ h₂ h₃ h₄ hℓL
    rw [Function.update_self, Function.update_of_ne hpa, Function.update_of_ne hba, ha]
    generalize z p * z b = c
    revert c
    decide

end Steps

end

end QCertBench.QROM
