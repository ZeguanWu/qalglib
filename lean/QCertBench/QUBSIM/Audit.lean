import QCertBench.QUBSIM.Main
import QCertBench.QUBSIM.Sanity

/-!
# QUBSIM: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.QUBSIM.statement
#print axioms QCertBench.QUBSIM.qSpec
#print axioms QCertBench.QUBSIM.qBound
#print axioms QCertBench.QUBSIM.truncation
#print axioms QCertBench.QUBSIM.theorem1
#print axioms QCertBench.QUBSIM.corollary16
#print axioms QCertBench.QUBSIM.simulates
#print axioms QCertBench.QUBSIM.sig_vIdeal
#print axioms QCertBench.QUBSIM.controlled_embed
#print axioms QCertBench.QUBSIM.controlled_conj
#print axioms QCertBench.QUBSIM.eval_coreProg
#print axioms QCertBench.QUBSIM.calls_simProg
#print axioms QCertBench.QUBSIM.queries_simProg
#print axioms QCertBench.QUBSIM.Sanity.hyps_hold
#print axioms QCertBench.QUBSIM.Sanity.hyps_eigenvalue
#print axioms QCertBench.QUBSIM.Sanity.hyps_corollary16
#print axioms QCertBench.QUBSIM.Sanity.hyps_corollary16_norm
#print axioms QCertBench.QUBSIM.Sanity.not_simulates_one
#print axioms QCertBench.QUBSIM.Sanity.degreeQ_zero
#print axioms QCertBench.QUBSIM.Sanity.degreeQ_example
#print axioms QCertBench.QUBSIM.Sanity.printed_sign_false
#print axioms QCertBench.QUBSIM.Sanity.additive_one_needed
#print axioms QCertBench.QUBSIM.Sanity.eval_cA_cR
