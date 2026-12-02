import QCertBench.MCGATE.Main
import QCertBench.MCGATE.Sanity

/-!
# MCGATE: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.MCGATE.statement
#print axioms QCertBench.MCGATE.toffoli_claim
#print axioms QCertBench.MCGATE.multiControlled_claim
#print axioms QCertBench.MCGATE.reflection_claim
#print axioms QCertBench.MCGATE.controlledCircuit_claim
#print axioms QCertBench.MCGATE.cleanCompose_claim
#print axioms QCertBench.MCGATE.cleanImpl_nil_iff
#print axioms QCertBench.MCGATE.mctrl_one
#print axioms QCertBench.MCGATE.toffoli_hyps
#print axioms QCertBench.MCGATE.inverse_hyps
