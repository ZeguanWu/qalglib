import QAlgLib.HUBBARDGEN.Main
import QAlgLib.HUBBARDGEN.Sanity

/-!
# HUBBARDGEN: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.HUBBARDGEN.statement
#print axioms QAlgLib.HUBBARDGEN.statement_of
#print axioms QAlgLib.HUBBARDGEN.chain_of
#print axioms QAlgLib.HUBBARDGEN.globalPhase
#print axioms QAlgLib.HUBBARDGEN.chainExact_of
#print axioms QAlgLib.HUBBARDGEN.adaptive
#print axioms QAlgLib.HUBBARDGEN.counts
#print axioms QAlgLib.HUBBARDGEN.placed_panel
#print axioms QAlgLib.HUBBARDGEN.glue_step
#print axioms QAlgLib.HUBBARDGEN.hStepProd_eq
#print axioms QAlgLib.HUBBARDGEN.hAngle_congr
