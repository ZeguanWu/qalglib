import QAlgLib.CTMODEL.Main
import QAlgLib.CTMODEL.Sanity

/-!
# CTMODEL: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.CTMODEL.statement
#print axioms QAlgLib.CTMODEL.programUnitary_claim
#print axioms QAlgLib.CTMODEL.pointwiseForm_claim
#print axioms QAlgLib.CTMODEL.exactIsZeroError_claim
#print axioms QAlgLib.CTMODEL.ancillaCount_claim
#print axioms QAlgLib.CTMODEL.padTensor_claim
#print axioms QAlgLib.CTMODEL.composition_claim
#print axioms QAlgLib.CTMODEL.tanLemma21_claim
#print axioms QAlgLib.CTMODEL.liuComposition_claim
#print axioms QAlgLib.CTMODEL.programComposition_claim
#print axioms QAlgLib.CTMODEL.cliffordWords_claim
#print axioms QAlgLib.CTMODEL.permutations_claim
#print axioms QAlgLib.CTMODEL.toffoliExact_claim
#print axioms QAlgLib.CTMODEL.controlledH_claim
#print axioms QAlgLib.CTMODEL.controlledT_claim
#print axioms QAlgLib.CTMODEL.relabel_claim
#print axioms QAlgLib.CTMODEL.implementsWithin_not_trivial
#print axioms QAlgLib.CTMODEL.exactImpl_not_trivial
#print axioms QAlgLib.CTMODEL.composition_hyps
#print axioms QAlgLib.CTMODEL.tanApprox_one
#print axioms QAlgLib.CTMODEL.permOp_swap_ne_one
