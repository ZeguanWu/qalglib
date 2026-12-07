import QAlgLib.FIDELITY.Pure

/-!
# FIDELITY: main theorem

`statement : Statement`: the root fidelity, after Watrous (`TQI`) Definition 3.11, Propositions 3.12
and 3.13 and (3.79), and Nielsen–Chuang (`NC`, 10th Anniversary Edition) (9.53), (9.60), (9.61). The
claims `Forms`, `Symmetric`, `Bounds` and `Invariance` are proved in `QAlgLib.FIDELITY.Basic`, and
`PureStates` in `QAlgLib.FIDELITY.Pure`.
-/

namespace QAlgLib.FIDELITY

/-- The statement of item `FIDELITY`. -/
theorem statement : Statement :=
  ⟨forms_claim, symmetric_claim, bounds_claim, pureStates_claim, invariance_claim⟩

end QAlgLib.FIDELITY
