import QCertBench.SSOORACLE.Ux

/-!
# SSOORACLE: block forms on control and labels

On the data register `D = 1 + (5 + sys n)` of the controlled select, an operator has **block form**
`f` when it keeps the control `q` and the label `l` and acts as `f q l` on the system (`Blk`). Products
compose block forms (`Blk.mul`), equal block forms give equal operators (`Blk.eq`), and
`controlled (selV …)` has the block form `if q = 1 then unassoc (Vterm … l) else 1` (`blk_controlled_selV`).
-/

namespace QCertBench.SSOORACLE

open Matrix QCertBench.CIRCUIT
open QCertBench.DENSITY (kron)

noncomputable section

variable {n : ℕ}

/-- The data register of the controlled select. -/
abbrev Dr (n : ℕ) : ℕ := 1 + (5 + sys n)

/-- **Block form** `f` on control and labels. -/
def Blk (F : Op (Dr n)) (f : Fin 2 → Qubits 5 → Op (sys n)) : Prop :=
  ∀ (q : Fin 2) (l : Qubits 5) (φ : State (sys n)),
    act F (tensor (ket ![q]) (tensor (ket l) φ)) = tensor (ket ![q]) (tensor (ket l) (act (f q l) φ))

lemma Blk.mul {F G : Op (Dr n)} {f g : Fin 2 → Qubits 5 → Op (sys n)} (hF : Blk F f) (hG : Blk G g) :
    Blk (G * F) (fun q l => g q l * f q l) := by
  intro q l φ
  rw [AA.act_mul_apply, hF, hG, AA.act_mul_apply]

lemma ket_split (y : Qubits (Dr n)) :
    ket y = tensor (ket ![y (Fin.castAdd _ 0)])
      (tensor (ket (fun i : Fin 5 => y (Fin.natAdd 1 (Fin.castAdd _ i))))
        (ket (fun i : Fin (sys n) => y (Fin.natAdd 1 (Fin.natAdd 5 i))))) := by
  rw [tensor_ket, tensor_ket]
  congr 1
  funext k
  induction k using Fin.addCases with
  | left k =>
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rw [Fin.append_left]
    rfl
  | right k =>
    rw [Fin.append_right]
    induction k using Fin.addCases with
    | left k => rw [Fin.append_left]
    | right k => rw [Fin.append_right]

lemma Blk.eq {F G : Op (Dr n)} {f : Fin 2 → Qubits 5 → Op (sys n)} (hF : Blk F f) (hG : Blk G f) :
    F = G := by
  apply AA.op_ext
  intro y
  rw [ket_split y, hF, hG]

lemma Blk.congr {F : Op (Dr n)} {f g : Fin 2 → Qubits 5 → Op (sys n)} (hF : Blk F f)
    (h : ∀ q l, f q l = g q l) : Blk F g := by
  intro q l φ
  rw [hF, h]

/-- **`controlled (∑_l |l⟩⟨l| ⊗ V_l)`** in block form. -/
lemma blk_controlled_sel (V : Qubits 5 → Op (sys n)) :
    Blk (controlled (∑ l : Qubits 5, kron (proj l) (V l)))
      (fun q l => if q = 1 then V l else 1) := by
  intro q l φ
  rw [act_controlled_tensor]
  congr 1
  rcases EXACTUNIV.fin2_cases q with rfl | rfl
  · dsimp only
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl, pow_zero, act_one_apply,
      ite_eq_right (show ¬((0 : Fin 2) = 1) by decide), act_one_apply]
  · dsimp only
    rw [show ((1 : Fin 2) : ℕ) = 1 from rfl, pow_one, ite_eq_left (rfl : (1 : Fin 2) = 1), act_sum,
      _root_.sum_apply, Finset.sum_eq_single l]
    · rw [LTQLSP.act_kron, act_proj_ket, ite_eq_left rfl]
    · intro l' _ hl'
      rw [LTQLSP.act_kron, act_proj_ket, ite_eq_right (Ne.symm hl'), tensor_zero_left]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- An operator on the system only, in block form. -/
lemma blk_sys (X : Op (sys n)) : Blk (kron (1 : Op 1) (kron (1 : Op 5) X)) (fun _ _ => X) := by
  intro q l φ
  rw [LTQLSP.act_kron, LTQLSP.act_kron, act_one_apply, act_one_apply]


/-- A block form from the action on basis states. -/
lemma Blk.of_ket {F : Op (Dr n)} {f : Fin 2 → Qubits 5 → Op (sys n)}
    (h : ∀ (q : Fin 2) (l : Qubits 5) (z : Qubits (sys n)),
      act F (tensor (ket ![q]) (tensor (ket l) (ket z))) =
        tensor (ket ![q]) (tensor (ket l) (act (f q l) (ket z)))) : Blk F f := by
  intro q l φ
  have hφ : φ = ∑ z, φ z • ket z := by
    rw [← state_eq_sum]
  rw [hφ]
  simp only [tensor_sum_right', tensor_smul_right, map_sum, map_smul, h]


end

end QCertBench.SSOORACLE
