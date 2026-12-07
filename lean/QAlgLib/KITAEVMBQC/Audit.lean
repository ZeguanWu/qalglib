import QAlgLib.KITAEVMBQC.Main
import QAlgLib.KITAEVMBQC.Sanity

/-!
# KITAEVMBQC: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.KITAEVMBQC.statement
#print axioms QAlgLib.KITAEVMBQC.trotterProduct
#print axioms QAlgLib.KITAEVMBQC.mbqcForm
#print axioms QAlgLib.KITAEVMBQC.step
#print axioms QAlgLib.KITAEVMBQC.ladderThm
#print axioms QAlgLib.KITAEVMBQC.adaptive
#print axioms QAlgLib.KITAEVMBQC.counts
#print axioms QAlgLib.KITAEVMBQC.core_gen
#print axioms QAlgLib.KITAEVMBQC.step_generic
#print axioms QAlgLib.KITAEVMBQC.ladder_generic
#print axioms QAlgLib.KITAEVMBQC.step_realizes
#print axioms QAlgLib.KITAEVMBQC.ladder_realizes
#print axioms QAlgLib.KITAEVMBQC.gadgetOut_ne_zero
