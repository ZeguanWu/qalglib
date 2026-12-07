import QAlgLib.MCGATE.Main
import QAlgLib.MCGATE.Sanity

/-!
# MCGATE: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.MCGATE.statement
#print axioms QAlgLib.MCGATE.toffoli_claim
#print axioms QAlgLib.MCGATE.multiControlled_claim
#print axioms QAlgLib.MCGATE.reflection_claim
#print axioms QAlgLib.MCGATE.controlledCircuit_claim
#print axioms QAlgLib.MCGATE.cleanCompose_claim
#print axioms QAlgLib.MCGATE.cleanImpl_nil_iff
#print axioms QAlgLib.MCGATE.mctrl_one
#print axioms QAlgLib.MCGATE.toffoli_hyps
#print axioms QAlgLib.MCGATE.inverse_hyps
