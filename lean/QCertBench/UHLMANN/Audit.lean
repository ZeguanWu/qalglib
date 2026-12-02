import QCertBench.UHLMANN.Main
import QCertBench.UHLMANN.Sanity

/-!
# UHLMANN: axiom audit

Prints the axioms of the main theorem, of its three parts, of the route lemmas and of the checks
in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.UHLMANN.statement
#print axioms QCertBench.UHLMANN.uhlmann_claim
#print axioms QCertBench.UHLMANN.purifications_claim
#print axioms QCertBench.UHLMANN.copyReference_claim
#print axioms QCertBench.UHLMANN.exists_unit_purifications
#print axioms QCertBench.UHLMANN.norm_inner_le_fidelity
#print axioms QCertBench.UHLMANN.exists_inner_eq_fidelity
#print axioms QCertBench.UHLMANN.traceNorm_congr_gram
#print axioms QCertBench.UHLMANN.traceNorm_conjTranspose'
#print axioms QCertBench.UHLMANN.l2_opNorm_one_le
#print axioms QCertBench.UHLMANN.norm_trace_le_traceNorm
#print axioms QCertBench.UHLMANN.fidelity_mul_conjTranspose
#print axioms QCertBench.UHLMANN.inner_vec
#print axioms QCertBench.UHLMANN.unvec_mul_conjTranspose
#print axioms QCertBench.UHLMANN.hyps_uhlmann
#print axioms QCertBench.UHLMANN.hyps_pure
#print axioms QCertBench.UHLMANN.hyps_maxMixed
#print axioms QCertBench.UHLMANN.hyps_copy
#print axioms QCertBench.UHLMANN.hyps_states
#print axioms QCertBench.UHLMANN.rank_P_of_purification
#print axioms QCertBench.UHLMANN.rank_Q_needed
#print axioms QCertBench.UHLMANN.rank_Q_needed_fixed
#print axioms QCertBench.UHLMANN.isGreatest_iff
#print axioms QCertBench.UHLMANN.inner_tensor
#print axioms QCertBench.UHLMANN.isPurification_tensor
#print axioms QCertBench.UHLMANN.pure_pair
#print axioms QCertBench.UHLMANN.inner_ket_ket
#print axioms QCertBench.UHLMANN.zero_ne_one_qubits
#print axioms QCertBench.UHLMANN.strict_pair
#print axioms QCertBench.UHLMANN.equal_states
