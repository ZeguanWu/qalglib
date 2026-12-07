import QAlgLib.FIXEDPOINT.Main

/-!
# FIXEDPOINT: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.FIXEDPOINT.statement
#print axioms QAlgLib.FIXEDPOINT.representation
#print axioms QAlgLib.FIXEDPOINT.truncation
#print axioms QAlgLib.FIXEDPOINT.precision
#print axioms QAlgLib.FIXEDPOINT.classical_evaluation
#print axioms QAlgLib.FIXEDPOINT.function_evaluation
#print axioms QAlgLib.FIXEDPOINT.function_evaluation2
#print axioms QAlgLib.FIXEDPOINT.fixed_point_addition
#print axioms QAlgLib.FIXEDPOINT.angle_range
#print axioms QAlgLib.FIXEDPOINT.angle_error
#print axioms QAlgLib.FIXEDPOINT.angle_map
#print axioms QAlgLib.FIXEDPOINT.exists_boolCircuit
