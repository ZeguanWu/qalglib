import QAlgLib.FVDG.Main
import QAlgLib.FVDG.Sanity

/-!
# FVDG: axiom audit

Prints the axioms of the main theorem, of its three parts, of the route lemmas and of the checks
in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.FVDG.statement
#print axioms QAlgLib.FVDG.traceNormForm_claim
#print axioms QAlgLib.FVDG.block_claim
#print axioms QAlgLib.FVDG.pureStates_claim
#print axioms QAlgLib.FVDG.two_sub_two_fidelity_le
#print axioms QAlgLib.FVDG.traceNorm_le_of_copyReference
#print axioms QAlgLib.FVDG.traceNorm_le
#print axioms QAlgLib.FVDG.l2_opNorm_le_one_of_mem
#print axioms QAlgLib.FVDG.exists_unitary_trace_eq
#print axioms QAlgLib.FVDG.norm_trace_mul_le
#print axioms QAlgLib.FVDG.trB_sub
#print axioms QAlgLib.FVDG.kron_one_mem
#print axioms QAlgLib.FVDG.traceNorm_trB_le
#print axioms QAlgLib.FVDG.traceNorm_ge_trace_sq
#print axioms QAlgLib.FVDG.exists_isometry_qubits
#print axioms QAlgLib.FVDG.isDensity_isometry_conj
#print axioms QAlgLib.FVDG.hyps_density
#print axioms QAlgLib.FVDG.hyps_pure
#print axioms QAlgLib.FVDG.one_sub_fidelity_sq_nonneg
#print axioms QAlgLib.FVDG.traceDist_eq
#print axioms QAlgLib.FVDG.equal_states
#print axioms QAlgLib.FVDG.orthogonal_states
#print axioms QAlgLib.FVDG.ketbra_e0_sub_maxMixed
#print axioms QAlgLib.FVDG.mixed_example
