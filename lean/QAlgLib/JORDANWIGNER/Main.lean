import QAlgLib.JORDANWIGNER.Chains

/-!
# JORDANWIGNER (with PAULIROT): the statement, proved

`statement : Statement` for the combined item `JORDANWIGNER` (`items/JORDANWIGNER/ITEM.md`), with
one theorem per block: `jordanWigner` (block `jordanwigner`) and `pauliRotations` (block `paulirot`).
-/

namespace QAlgLib.JORDANWIGNER

/-- **Block `jordanwigner`.** -/
theorem jordanWigner : JordanWigner :=
  ⟨jwOperators, qubitHamiltonians, trotterFactors⟩

/-- **Block `paulirot`.** -/
theorem pauliRotations : PauliRotations :=
  ⟨pauliRotClosedForm, pauliRotBasics, byproductPropagation, oneQubitRotations, eulerReduction,
    rxxIdentity, hubbardBasisChange, eulerMerges⟩

/-- **The statement of the combined item `JORDANWIGNER`.** -/
theorem statement : Statement :=
  ⟨jordanWigner, pauliRotations⟩

end QAlgLib.JORDANWIGNER
