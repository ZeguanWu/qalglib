import QCertBench.ROAA.Main
import QCertBench.ROAA.Sanity

/-!
# ROAA: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.ROAA.statement

#print axioms QCertBench.ROAA.setupIff
#print axioms QCertBench.ROAA.eq11
#print axioms QCertBench.ROAA.eq12
#print axioms QCertBench.ROAA.eq13
#print axioms QCertBench.ROAA.eq14
#print axioms QCertBench.ROAA.oaaBridge
#print axioms QCertBench.ROAA.unitarity_error
#print axioms QCertBench.ROAA.eq15
#print axioms QCertBench.ROAA.lemma14
#print axioms QCertBench.ROAA.eq16
#print axioms QCertBench.ROAA.bigO
#print axioms QCertBench.ROAA.block_ampA
#print axioms QCertBench.ROAA.ampA_mem
#print axioms QCertBench.ROAA.setup_oaa
#print axioms QCertBench.ROAA.polyM_sub_le
#print axioms QCertBench.ROAA.polyM_sub_le_fourteen
#print axioms QCertBench.ROAA.eq16_aux
#print axioms QCertBench.ROAA.trA_ketbra_tensor
#print axioms QCertBench.ROAA.trA_ketbra_split
#print axioms QCertBench.ROAA.traceNorm_add_le
#print axioms QCertBench.ROAA.traceNorm_of_posSemidef
#print axioms QCertBench.ROAA.traceNorm_ketbra_sub

#print axioms QCertBench.ROAA.setup_of_unitary
#print axioms QCertBench.ROAA.setup_scalar
#print axioms QCertBench.ROAA.hyps_hold
#print axioms QCertBench.ROAA.setup_lcu
#print axioms QCertBench.ROAA.polyM_two
#print axioms QCertBench.ROAA.polyM_sin_three
#print axioms QCertBench.ROAA.unitarity_not_linear
#print axioms QCertBench.ROAA.reflP_eq_neg_reflection
#print axioms QCertBench.ROAA.zeroProj_zero
#print axioms QCertBench.ROAA.ampA_zero
#print axioms QCertBench.ROAA.delta_ge_half_of_zero
#print axioms QCertBench.ROAA.norm_le_traceNorm
