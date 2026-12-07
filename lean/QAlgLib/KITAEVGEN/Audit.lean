import QAlgLib.KITAEVGEN.Main
import QAlgLib.KITAEVGEN.Sanity

/-!
# KITAEVGEN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.KITAEVGEN.statement
#print axioms QAlgLib.KITAEVGEN.chain
#print axioms QAlgLib.KITAEVGEN.adaptive
#print axioms QAlgLib.KITAEVGEN.counts
#print axioms QAlgLib.KITAEVGEN.panel_realizes
#print axioms QAlgLib.KITAEVGEN.core_realizes
#print axioms QAlgLib.KITAEVGEN.glue_step
#print axioms QAlgLib.KITAEVGEN.stepProd_eq
