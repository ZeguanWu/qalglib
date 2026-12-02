import QCertBench.CLUSTERGATES.CNOT
import QCertBench.CLUSTERGATES.Rotation
import QCertBench.CLUSTERGATES.Outcomes

/-!
# CLUSTERGATES: the statement

`statement : Statement`: the CNOT gadget (`cnotGadget`, Theorem 1 with the correlations of RBB03
Eq. (135)), the general rotation gadget (`rotationGadget`, the direct derivation of `ITEM.md` R12), the
Hadamard gadget (`hadamardGadget`) and the `π/2`-phase gadget (`phaseGadget`), each for every outcome
string.

Helpers for later items: `corr_eigen` and `stab_graphState` (correlations of measured graph states),
`measProj_graphState_ne_zero` (every outcome of Pauli measurements occurs), `corr_of_labels` and
`gadget_of_theorem1` (Theorem 1 from label checks), `chain_identity` and `rot_formula` (the rotation
chain); `norm_measProj_graphState_eq` and `norm_sq_measProj_graphState` (all outcomes equally likely,
`‖P|φ⟩‖² = 2^{−|C_M|}`; added after the review, not claims).
-/

namespace QCertBench.CLUSTERGATES

/-- **The statement of item `CLUSTERGATES`.** -/
theorem statement : Statement :=
  ⟨cnotGadget, rotationGadget, hadamardGadget, phaseGadget⟩

end QCertBench.CLUSTERGATES
