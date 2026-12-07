import QAlgLib.UHLMANN.Main
import QAlgLib.UHLMANN.Sanity

/-!
# UHLMANN: axiom audit

Prints the axioms of the main theorem, of its three parts, of the route lemmas and of the checks
in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.UHLMANN.statement
#print axioms QAlgLib.UHLMANN.uhlmann_claim
#print axioms QAlgLib.UHLMANN.purifications_claim
#print axioms QAlgLib.UHLMANN.copyReference_claim
#print axioms QAlgLib.UHLMANN.exists_unit_purifications
#print axioms QAlgLib.UHLMANN.norm_inner_le_fidelity
#print axioms QAlgLib.UHLMANN.exists_inner_eq_fidelity
#print axioms QAlgLib.UHLMANN.traceNorm_congr_gram
#print axioms QAlgLib.UHLMANN.traceNorm_conjTranspose'
#print axioms QAlgLib.UHLMANN.l2_opNorm_one_le
#print axioms QAlgLib.UHLMANN.norm_trace_le_traceNorm
#print axioms QAlgLib.UHLMANN.fidelity_mul_conjTranspose
#print axioms QAlgLib.UHLMANN.inner_vec
#print axioms QAlgLib.UHLMANN.unvec_mul_conjTranspose
#print axioms QAlgLib.UHLMANN.hyps_uhlmann
#print axioms QAlgLib.UHLMANN.hyps_pure
#print axioms QAlgLib.UHLMANN.hyps_maxMixed
#print axioms QAlgLib.UHLMANN.hyps_copy
#print axioms QAlgLib.UHLMANN.hyps_states
#print axioms QAlgLib.UHLMANN.rank_P_of_purification
#print axioms QAlgLib.UHLMANN.rank_Q_needed
#print axioms QAlgLib.UHLMANN.rank_Q_needed_fixed
#print axioms QAlgLib.UHLMANN.isGreatest_iff
#print axioms QAlgLib.UHLMANN.inner_tensor
#print axioms QAlgLib.UHLMANN.isPurification_tensor
#print axioms QAlgLib.UHLMANN.pure_pair
#print axioms QAlgLib.UHLMANN.inner_ket_ket
#print axioms QAlgLib.UHLMANN.zero_ne_one_qubits
#print axioms QAlgLib.UHLMANN.strict_pair
#print axioms QAlgLib.UHLMANN.equal_states
