import QCertBench.FVDG.Main
import QCertBench.FVDG.Sanity

/-!
# FVDG: axiom audit

Prints the axioms of the main theorem, of its three parts, of the route lemmas and of the checks
in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.FVDG.statement
#print axioms QCertBench.FVDG.traceNormForm_claim
#print axioms QCertBench.FVDG.block_claim
#print axioms QCertBench.FVDG.pureStates_claim
#print axioms QCertBench.FVDG.two_sub_two_fidelity_le
#print axioms QCertBench.FVDG.traceNorm_le_of_copyReference
#print axioms QCertBench.FVDG.traceNorm_le
#print axioms QCertBench.FVDG.l2_opNorm_le_one_of_mem
#print axioms QCertBench.FVDG.exists_unitary_trace_eq
#print axioms QCertBench.FVDG.norm_trace_mul_le
#print axioms QCertBench.FVDG.trB_sub
#print axioms QCertBench.FVDG.kron_one_mem
#print axioms QCertBench.FVDG.traceNorm_trB_le
#print axioms QCertBench.FVDG.traceNorm_ge_trace_sq
#print axioms QCertBench.FVDG.exists_isometry_qubits
#print axioms QCertBench.FVDG.isDensity_isometry_conj
#print axioms QCertBench.FVDG.hyps_density
#print axioms QCertBench.FVDG.hyps_pure
#print axioms QCertBench.FVDG.one_sub_fidelity_sq_nonneg
#print axioms QCertBench.FVDG.traceDist_eq
#print axioms QCertBench.FVDG.equal_states
#print axioms QCertBench.FVDG.orthogonal_states
#print axioms QCertBench.FVDG.ketbra_e0_sub_maxMixed
#print axioms QCertBench.FVDG.mixed_example
