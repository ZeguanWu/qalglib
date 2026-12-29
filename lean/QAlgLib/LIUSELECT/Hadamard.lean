import QAlgLib.LIUSELECT.Regs
import QAlgLib.LIUSELECT.Realize

/-!
# LIUSELECT, part 2: the Hadamard layer `F_S` (proof)

`F_S = H^{⊗ log₂ m}` (Liu26 p. 8, Fig. 6) as a program: one Hadamard gate on each wire of the slot
register, no T gate. `progOp_hadProg`: on `σ` wires the program's operator is `hadLayer σ`;
`progOp_layerProg`: on a query it is `layerS`, which is therefore unitary.
-/

namespace QAlgLib.LIUSELECT

open Matrix QAlgLib.CIRCUIT QAlgLib.CTMODEL

noncomputable section

/-- A Hadamard gate on each of `σ` wires, wire `0` first. -/
def hadProg : (σ : ℕ) → Program σ
  | 0 => []
  | σ + 1 => Circuit.mapWires Fin.castSuccEmb (hadProg σ) ++ ct1 .H (Fin.last σ)

lemma tCount_hadProg : ∀ σ : ℕ, tCount (hadProg σ) = 0
  | 0 => tCount_nil
  | σ + 1 => by
    rw [hadProg, tCount_append, tCount_mapWires, tCount_hadProg σ, tCount_ct1]
    simp [isT]

lemma hadamardMat_apply (a b : Fin 2) :
    hadamardMat a b = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (-1) ^ ((a : ℕ) * (b : ℕ)) := by
  fin_cases a <;> fin_cases b <;> simp [hadamardMat]

lemma hadLayer_succ (σ : ℕ) (x y : Qubits (σ + 1)) :
    hadLayer (σ + 1) x y =
      hadLayer σ (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) * hadamardMat (x (Fin.last σ)) (y (Fin.last σ)) := by
  rw [hadamardMat_apply]
  simp only [hadLayer, of_apply, Fin.sum_univ_castSucc, pow_add, pow_succ, Function.comp_apply]
  ring

lemma embed_castSuccEmb_apply {σ : ℕ} (U : Op σ) (x y : Qubits (σ + 1)) :
    embed Fin.castSuccEmb U x y =
      if x (Fin.last σ) = y (Fin.last σ) then U (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) else 0 := by
  rw [embed_apply]
  have h : Agree Fin.castSuccEmb x y ↔ x (Fin.last σ) = y (Fin.last σ) := by
    constructor
    · intro h
      exact h _ fun i => Fin.castSucc_ne_last i
    · intro h j hj
      rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
      · exact absurd rfl (hj i)
      · exact h
  simp only [h]
  rfl

lemma progOp_hadProg : ∀ σ : ℕ, progOp (hadProg σ) = hadLayer σ
  | 0 => by
    rw [hadProg, progOp_nil]
    ext u u'
    have : u = u' := Subsingleton.elim _ _
    subst this
    simp [hadLayer]
  | σ + 1 => by
    rw [hadProg, progOp_append, progOp_mapWires, progOp_hadProg σ, progOp_H, embed_wire_op1]
    ext x y
    rw [mul_apply]
    rw [Finset.sum_eq_single (Function.update x (Fin.last σ) (y (Fin.last σ)))]
    · rw [TANPROD.mcOne, of_apply, embed_castSuccEmb_apply, hadLayer_succ]
      have h1 : ∀ j, j ≠ Fin.last σ → x j = Function.update x (Fin.last σ) (y (Fin.last σ)) j :=
        fun j hj => by rw [Function.update_of_ne hj]
      have h2 : Function.update x (Fin.last σ) (y (Fin.last σ)) ∘ Fin.castSucc = x ∘ Fin.castSucc := by
        funext i
        simp
      rw [ite_eq_left h1]
      simp only [Function.update_self, h2, ↓reduceIte]
      ring
    · intro w _ hw
      rw [TANPROD.mcOne, of_apply, embed_castSuccEmb_apply]
      by_cases ha : ∀ j, j ≠ Fin.last σ → x j = w j
      · by_cases hb : w (Fin.last σ) = y (Fin.last σ)
        · exfalso
          apply hw
          funext j
          by_cases hj : j = Fin.last σ
          · subst hj
            rw [Function.update_self, hb]
          · rw [Function.update_of_ne hj, ha j hj]
        · simp [hb]
      · simp [ha]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-! ## The layer on a query -/

/-- The wires of the slot register `S` in a query. -/
def sEmb (σ β τ : ℕ) : Fin σ ↪ Fin ((σ + 1) + (β + τ)) :=
  ⟨fun i => Fin.castAdd (β + τ) (Fin.castAdd 1 i), fun i i' h => by simpa using h⟩

lemma sEmb_apply {σ β τ : ℕ} (i : Fin σ) : sEmb σ β τ i = Fin.castAdd (β + τ) (Fin.castAdd 1 i) :=
  rfl

/-- **`F_S` as a program on a query.** -/
def layerProg (σ β τ : ℕ) : Program ((σ + 1) + (β + τ)) :=
  Circuit.mapWires (sEmb σ β τ) (hadProg σ)

lemma tCount_layerProg (σ β τ : ℕ) : tCount (layerProg σ β τ) = 0 := by
  rw [layerProg, tCount_mapWires, tCount_hadProg]

lemma agree_sEmb_iff {σ β τ : ℕ} (z z' : Qubits ((σ + 1) + (β + τ))) :
    Agree (sEmb σ β τ) z z' ↔ fReg z = fReg z' ∧ bReg z = bReg z' ∧ tReg z = tReg z' := by
  constructor
  · intro h
    refine ⟨h _ fun i => ?_, funext fun j => h _ fun i => ?_, funext fun j => h _ fun i => ?_⟩
    · intro e
      have := congrArg Fin.val e
      rw [sEmb_apply] at this
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · intro e
      have := congrArg Fin.val e
      rw [sEmb_apply] at this
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · intro e
      have := congrArg Fin.val e
      rw [sEmb_apply] at this
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
  · rintro ⟨h1, h2, h3⟩ j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) j₁
      · intro hj
        exact absurd rfl (hj a)
      · intro _
        rw [Fin.fin_one_eq_zero b]
        exact h1
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) j₂
      · intro _
        exact congrFun h2 a
      · intro _
        exact congrFun h3 b

lemma progOp_layerProg (σ β τ : ℕ) : progOp (layerProg σ β τ) = layerS σ β τ := by
  rw [layerProg, progOp_mapWires, progOp_hadProg]
  ext z z'
  rw [embed_apply, layerS, of_apply]
  have hs : ∀ y : Qubits ((σ + 1) + (β + τ)), y ∘ sEmb σ β τ = sReg y := fun y => rfl
  simp only [hs, agree_sEmb_iff]

lemma layerS_mem (σ β τ : ℕ) : layerS σ β τ ∈ unitaryGroup (Qubits ((σ + 1) + (β + τ))) ℂ := by
  rw [← progOp_layerProg]
  exact progOp_mem_unitaryGroup _

end

end QAlgLib.LIUSELECT
