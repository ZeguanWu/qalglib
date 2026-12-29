import QAlgLib.CTMODEL.Main
import QAlgLib.MCGATE.Sanity

/-!
# CTMODEL: sanity checks

The hypotheses of the claims in `QAlgLib.CTMODEL.Statement` can hold together, and the
definitions are not trivial:

* The error predicate rejects a wrong operator: the identity does not implement `X` to error `0`
  (`implementsWithin_not_trivial`), and the empty program does not implement `X` exactly
  (`exactImpl_not_trivial`).
* The hypotheses of the composition claims hold for any number of factors: the identity is
  unitary and implements the identity to error `0` with any ancilla count (`composition_hyps`).
* `EpsApprox`, `TanApprox` and `HasExactImpl` hold for the identity with T-count `0`
  (`epsApprox_one`, `tanApprox_one`, `hasExactImpl_one`), so both sides of `AncillaCount` and the
  hypotheses of `ProgramComposition` and `Relabel` can hold.
* The T-count is not trivial: one `T` letter counts `1`, one `H` letter counts `0`
  (`tCount_T`, `tCount_H`).
* Three distinct wires exist (`distinct_wires`), for `ToffoliExact`, `ControlledH` and
  `CliffordWords`; and a swap of two wires is not the identity (`permOp_swap_ne_one`).
-/

namespace QAlgLib.CTMODEL

open Matrix QAlgLib.CIRCUIT

noncomputable section

lemma X_ne_one : (Gate.X.mat : Op 1) ≠ 1 := by
  intro h
  have h0 := congrFun (congrFun h ![0]) ![0]
  rw [one_apply_eq] at h0
  exact absurd h0 (by simp [Gate.mat, op1, pauliXMat])

/-- The empty program does not implement `X` exactly. -/
theorem exactImpl_not_trivial : ¬ ExactImpl ([] : Program (1 + 0)) Gate.X.mat := by
  rw [ExactImpl, MCGATE.cleanImpl_nil_iff]
  exact X_ne_one

/-- The identity does not implement `X` to error `0`. -/
theorem implementsWithin_not_trivial : ¬ ImplementsWithin (1 : Op (1 + 0)) Gate.X.mat 0 := by
  intro h
  exact exactImpl_not_trivial ((exactIsZeroError_claim 1 0 [] _).2 h)

/-- The hypotheses of `Composition` and `TanLemma21` hold together, for every `L` and `m`. -/
theorem composition_hyps (n L : ℕ) (m : Fin L → ℕ) :
    (∀ i, (1 : Op (n + m i)) ∈ unitaryGroup (Qubits (n + m i)) ℂ) ∧
      (∀ _ : Fin L, (1 : Op n) ∈ unitaryGroup (Qubits n) ℂ) ∧
      ∀ i, ImplementsWithin (1 : Op (n + m i)) (1 : Op n) 0 :=
  ⟨fun _ => one_mem _, fun _ => one_mem _, fun i => implementsWithin_one n (m i)⟩

theorem epsApprox_one (n m : ℕ) : EpsApprox (1 : Op n) 0 0 m :=
  ⟨[], rfl, implementsWithin_one n m⟩

theorem hasExactImpl_one (n m : ℕ) : HasExactImpl (1 : Op n) 0 m :=
  ⟨[], rfl, MCGATE.cleanImpl_nil' ctMat⟩

theorem tanApprox_one (n m₁ m₂ : ℕ) : TanApprox (1 : Op n) 0 0 m₁ m₂ :=
  ⟨1, one_mem _, implementsWithin_one n m₁, hasExactImpl_one (n + m₁) m₂⟩

theorem tCount_T : tCount (ct1 .T (0 : Fin 1)) = 1 := by
  simp [tCount_ct1, isT]

theorem tCount_H : tCount (ct1 .H (0 : Fin 1)) = 0 := by
  simp [tCount_ct1, isT]

theorem distinct_wires : ∃ a b t : Fin 3, a ≠ b ∧ a ≠ t ∧ b ≠ t :=
  ⟨0, 1, 2, by decide, by decide, by decide⟩

theorem permOp_swap_ne_one : permOp (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by
  intro h
  have h0 := congrFun (congrFun h ![0, 1]) ![0, 1]
  rw [one_apply_eq] at h0
  simp only [permOp, of_apply] at h0
  split_ifs at h0 with hc
  · have := congrFun hc 0
    simp [Equiv.swap_apply_left] at this
  · exact zero_ne_one h0

end

end QAlgLib.CTMODEL
