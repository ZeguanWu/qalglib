import QCertBench.FIXEDPOINT.Main

/-!
# FIXEDPOINT: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.FIXEDPOINT.statement
#print axioms QCertBench.FIXEDPOINT.representation
#print axioms QCertBench.FIXEDPOINT.truncation
#print axioms QCertBench.FIXEDPOINT.precision
#print axioms QCertBench.FIXEDPOINT.classical_evaluation
#print axioms QCertBench.FIXEDPOINT.function_evaluation
#print axioms QCertBench.FIXEDPOINT.function_evaluation2
#print axioms QCertBench.FIXEDPOINT.fixed_point_addition
#print axioms QCertBench.FIXEDPOINT.angle_range
#print axioms QCertBench.FIXEDPOINT.angle_error
#print axioms QCertBench.FIXEDPOINT.angle_map
#print axioms QCertBench.FIXEDPOINT.exists_boolCircuit
