import QAlgLib.QUBSIM.Main
import QAlgLib.QUBSIM.Sanity

/-!
# QUBSIM: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.QUBSIM.statement
#print axioms QAlgLib.QUBSIM.qSpec
#print axioms QAlgLib.QUBSIM.qBound
#print axioms QAlgLib.QUBSIM.truncation
#print axioms QAlgLib.QUBSIM.theorem1
#print axioms QAlgLib.QUBSIM.corollary16
#print axioms QAlgLib.QUBSIM.simulates
#print axioms QAlgLib.QUBSIM.sig_vIdeal
#print axioms QAlgLib.QUBSIM.controlled_embed
#print axioms QAlgLib.QUBSIM.controlled_conj
#print axioms QAlgLib.QUBSIM.eval_coreProg
#print axioms QAlgLib.QUBSIM.calls_simProg
#print axioms QAlgLib.QUBSIM.queries_simProg
#print axioms QAlgLib.QUBSIM.Sanity.hyps_hold
#print axioms QAlgLib.QUBSIM.Sanity.hyps_eigenvalue
#print axioms QAlgLib.QUBSIM.Sanity.hyps_corollary16
#print axioms QAlgLib.QUBSIM.Sanity.hyps_corollary16_norm
#print axioms QAlgLib.QUBSIM.Sanity.not_simulates_one
#print axioms QAlgLib.QUBSIM.Sanity.degreeQ_zero
#print axioms QAlgLib.QUBSIM.Sanity.degreeQ_example
#print axioms QAlgLib.QUBSIM.Sanity.printed_sign_false
#print axioms QAlgLib.QUBSIM.Sanity.additive_one_needed
#print axioms QAlgLib.QUBSIM.Sanity.eval_cA_cR
