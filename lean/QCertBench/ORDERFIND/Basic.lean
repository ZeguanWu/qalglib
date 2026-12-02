import QCertBench.ORDERFIND.Statement
import QCertBench.QPE.Run
import QCertBench.AE.Program
import QCertBench.MODEXP.Main

/-!
# ORDERFIND: registers, labels and measurement on basis states

* MODEXP's `label` read on the measured wires (`label_comp_outW`) and on the first register
  (`label_comp_firstW`); overwriting the first register of a label (`fill_firstW_label`).
* A computational-basis measurement on a basis state (`measProj_ket`).
* `bits` is injective below `2^ℓ` (`bits_toNat`, `bits_inj`).
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

variable {L ℓ : ℕ}

theorem outW_apply (i : Fin (L + ℓ)) :
    outW L ℓ i = Fin.castAdd ℓ (Fin.castAdd 1 (Fin.castAdd ℓ (Fin.castAdd ℓ
      (Fin.castAdd (ℓ + 1) i)))) := rfl

theorem firstW_apply (i : Fin L) : firstW L ℓ i = outW L ℓ (Fin.castAdd ℓ i) := rfl

theorem label_comp_outW (x : Qubits L) (r : Qubits ℓ) (s : Qubits (ℓ + 1)) (T W : Qubits ℓ)
    (t : Qubits 1) (c : Qubits ℓ) : label x r s T W t c ∘ outW L ℓ = Fin.append x r := by
  funext i
  simp [label, outW_apply, Fin.append_left]

theorem label_comp_firstW (x : Qubits L) (r : Qubits ℓ) (s : Qubits (ℓ + 1)) (T W : Qubits ℓ)
    (t : Qubits 1) (c : Qubits ℓ) : label x r s T W t c ∘ firstW L ℓ = x := by
  funext i
  simp [label, firstW_apply, outW_apply, Fin.append_left]

/-- Two labels that differ only in the first register agree off it. -/
theorem agree_label (x v : Qubits L) (r : Qubits ℓ) (s : Qubits (ℓ + 1)) (T W : Qubits ℓ)
    (t : Qubits 1) (c : Qubits ℓ) : Agree (firstW L ℓ) (label x r s T W t c) (label v r s T W t c) := by
  intro j
  refine Fin.addCases (fun j1 => ?_) (fun k => ?_) j
  · refine Fin.addCases (fun j2 => ?_) (fun k => ?_) j1
    · refine Fin.addCases (fun j3 => ?_) (fun k => ?_) j2
      · refine Fin.addCases (fun j4 => ?_) (fun k => ?_) j3
        · refine Fin.addCases (fun j5 => ?_) (fun k => ?_) j4
          · refine Fin.addCases (fun i => ?_) (fun k => ?_) j5
            · exact fun hj => (hj i rfl).elim
            · simp [label, Fin.append_left, Fin.append_right]
          · simp [label, Fin.append_left, Fin.append_right]
        · simp [label, Fin.append_left, Fin.append_right]
      · simp [label, Fin.append_left, Fin.append_right]
    · simp [label, Fin.append_left, Fin.append_right]
  · simp [label, Fin.append_right]

theorem fill_firstW_label (x v : Qubits L) (r : Qubits ℓ) (s : Qubits (ℓ + 1)) (T W : Qubits ℓ)
    (t : Qubits 1) (c : Qubits ℓ) :
    fill (firstW L ℓ) v (label x r s T W t c) = label v r s T W t c := by
  apply eq_of_agree_of_comp_eq
  · exact (agree_fill _ _ _).symm.trans (agree_label x v r s T W t c)
  · rw [fill_comp, label_comp_firstW]

/-- A computational-basis measurement on a basis state. -/
theorem measProj_ket {m n : ℕ} (w : Fin m ↪ Fin n) (a : Qubits m) (z : Qubits n) :
    measProj w a (ket z) = if z ∘ w = a then ket z else 0 := by
  rw [measProj, QPE.act_embed_ket]
  by_cases h : z ∘ w = a
  · rw [ite_eq_left h, Finset.sum_eq_single a]
    · rw [proj, Matrix.single_apply, ite_eq_left ⟨rfl, h.symm⟩, one_smul, ← h,
        fill_of_agree (Agree.refl w z)]
    · intro v _ hv
      rw [proj, Matrix.single_apply, ite_eq_right (fun h' => hv h'.1.symm), zero_smul]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [proj, Matrix.single_apply, ite_eq_right (fun h' => h h'.2.symm), zero_smul]

theorem bits_toNat (z : Qubits ℓ) : bits ℓ (toNat z) = z := by
  apply (QFT.labelEquiv ℓ).injective
  rw [bits, Equiv.apply_symm_apply]
  ext
  simp [QFT.labelEquiv_apply, Nat.mod_eq_of_lt (toNat_lt z)]

theorem toNat_bits' (v : ℕ) : toNat (bits ℓ v) = v % 2 ^ ℓ := by
  rw [← QFT.labelEquiv_apply, bits, Equiv.apply_symm_apply]

theorem bits_inj {u v : ℕ} (hu : u < 2 ^ ℓ) (hv : v < 2 ^ ℓ) : bits ℓ u = bits ℓ v ↔ u = v := by
  constructor
  · intro h
    have := congrArg toNat h
    rwa [toNat_bits', toNat_bits', Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at this
  · rintro rfl; rfl

theorem zero_eq_label : (0 : Qubits (Wires L ℓ)) = label 0 0 0 0 0 0 0 := by
  funext j
  refine Fin.addCases (fun j1 => ?_) (fun k => ?_) j
  · refine Fin.addCases (fun j2 => ?_) (fun k => ?_) j1
    · refine Fin.addCases (fun j3 => ?_) (fun k => ?_) j2
      · refine Fin.addCases (fun j4 => ?_) (fun k => ?_) j3
        · refine Fin.addCases (fun j5 => ?_) (fun k => ?_) j4
          · refine Fin.addCases (fun i => ?_) (fun k => ?_) j5 <;>
              simp [label, Fin.append_left, Fin.append_right]
          · simp [label, Fin.append_left, Fin.append_right]
        · simp [label, Fin.append_left, Fin.append_right]
      · simp [label, Fin.append_left, Fin.append_right]
    · simp [label, Fin.append_left, Fin.append_right]
  · simp [label, Fin.append_right]

end

end QCertBench.ORDERFIND
