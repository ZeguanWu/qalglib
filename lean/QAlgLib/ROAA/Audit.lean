import QAlgLib.ROAA.Main
import QAlgLib.ROAA.Sanity

/-!
# ROAA: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.ROAA.statement

#print axioms QAlgLib.ROAA.setupIff
#print axioms QAlgLib.ROAA.eq11
#print axioms QAlgLib.ROAA.eq12
#print axioms QAlgLib.ROAA.eq13
#print axioms QAlgLib.ROAA.eq14
#print axioms QAlgLib.ROAA.oaaBridge
#print axioms QAlgLib.ROAA.unitarity_error
#print axioms QAlgLib.ROAA.eq15
#print axioms QAlgLib.ROAA.lemma14
#print axioms QAlgLib.ROAA.eq16
#print axioms QAlgLib.ROAA.bigO
#print axioms QAlgLib.ROAA.block_ampA
#print axioms QAlgLib.ROAA.ampA_mem
#print axioms QAlgLib.ROAA.setup_oaa
#print axioms QAlgLib.ROAA.polyM_sub_le
#print axioms QAlgLib.ROAA.polyM_sub_le_fourteen
#print axioms QAlgLib.ROAA.eq16_aux
#print axioms QAlgLib.ROAA.trA_ketbra_tensor
#print axioms QAlgLib.ROAA.trA_ketbra_split
#print axioms QAlgLib.ROAA.traceNorm_add_le
#print axioms QAlgLib.ROAA.traceNorm_of_posSemidef
#print axioms QAlgLib.ROAA.traceNorm_ketbra_sub

#print axioms QAlgLib.ROAA.setup_of_unitary
#print axioms QAlgLib.ROAA.setup_scalar
#print axioms QAlgLib.ROAA.hyps_hold
#print axioms QAlgLib.ROAA.setup_lcu
#print axioms QAlgLib.ROAA.polyM_two
#print axioms QAlgLib.ROAA.polyM_sin_three
#print axioms QAlgLib.ROAA.unitarity_not_linear
#print axioms QAlgLib.ROAA.reflP_eq_neg_reflection
#print axioms QAlgLib.ROAA.zeroProj_zero
#print axioms QAlgLib.ROAA.ampA_zero
#print axioms QAlgLib.ROAA.delta_ge_half_of_zero
#print axioms QAlgLib.ROAA.norm_le_traceNorm
