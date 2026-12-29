import QAlgLib.HALMOSDIL.Main
import QAlgLib.HALMOSDIL.Sanity

/-!
# HALMOSDIL: axiom audit

Prints the axioms of the main theorem, of its seven parts and of the route lemmas, and of the
checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

/-! ## The main theorem and its seven parts -/

#print axioms QAlgLib.HALMOSDIL.statement
#print axioms QAlgLib.HALMOSDIL.unitarity_claim
#print axioms QAlgLib.HALMOSDIL.corner_claim
#print axioms QAlgLib.HALMOSDIL.intertwining_claim
#print axioms QAlgLib.HALMOSDIL.qubitBlockEncoding_claim
#print axioms QAlgLib.HALMOSDIL.scaledBlockEncoding_claim
#print axioms QAlgLib.HALMOSDIL.flagZeroAction_claim
#print axioms QAlgLib.HALMOSDIL.padding_claim

/-! ## Route lemmas (`Basic.lean`, `Qubit.lean`) -/

#print axioms QAlgLib.HALMOSDIL.intertwining_of_decomposition
#print axioms QAlgLib.HALMOSDIL.hal_conjTranspose
#print axioms QAlgLib.HALMOSDIL.sqrt_diagonal
#print axioms QAlgLib.HALMOSDIL.flagEquiv
#print axioms QAlgLib.HALMOSDIL.halOp_mem_unitaryGroup
#print axioms QAlgLib.HALMOSDIL.block_halOp

/-! ## Sanity checks (`Sanity.lean`, not part of the proof) -/

#print axioms QAlgLib.HALMOSDIL.scalar_hyps
#print axioms QAlgLib.HALMOSDIL.norm_smul_one
#print axioms QAlgLib.HALMOSDIL.scaled_hyps
#print axioms QAlgLib.HALMOSDIL.decomposition_exists
#print axioms QAlgLib.HALMOSDIL.C0_hyps
#print axioms QAlgLib.HALMOSDIL.C0_decomposition
#print axioms QAlgLib.HALMOSDIL.C1_norm
#print axioms QAlgLib.HALMOSDIL.posSemidef_one_sub_mul_conjTranspose
#print axioms QAlgLib.HALMOSDIL.posSemidef_one_sub_conjTranspose_mul
#print axioms QAlgLib.HALMOSDIL.sqrt_meaning
#print axioms QAlgLib.HALMOSDIL.sqrt_C0_left
#print axioms QAlgLib.HALMOSDIL.sqrt_C0_right
#print axioms QAlgLib.HALMOSDIL.hal_smul_one
#print axioms QAlgLib.HALMOSDIL.hal_C0_unitary
#print axioms QAlgLib.HALMOSDIL.zeroTensorId_conjTranspose_mul_self
#print axioms QAlgLib.HALMOSDIL.flagSplit_append_zero
#print axioms QAlgLib.HALMOSDIL.flagSplit_append_one
#print axioms QAlgLib.HALMOSDIL.flagSplit_cases
#print axioms QAlgLib.HALMOSDIL.flagSplitEquiv
#print axioms QAlgLib.HALMOSDIL.flagSplit_bijective
#print axioms QAlgLib.HALMOSDIL.unitarity_rejects
#print axioms QAlgLib.HALMOSDIL.swapped_not_unitary
#print axioms QAlgLib.HALMOSDIL.negC_not_unitary
#print axioms QAlgLib.HALMOSDIL.corner_rejects
#print axioms QAlgLib.HALMOSDIL.intertwining_rejects_left
#print axioms QAlgLib.HALMOSDIL.intertwining_rejects_right
#print axioms QAlgLib.HALMOSDIL.intertwining_exchanged_rejects
#print axioms QAlgLib.HALMOSDIL.intertwining_C0
#print axioms QAlgLib.HALMOSDIL.blockEncoding_rejects
#print axioms QAlgLib.HALMOSDIL.flagZeroAction_rejects
#print axioms QAlgLib.HALMOSDIL.padding_rejects
