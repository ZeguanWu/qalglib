import QAlgLib.CENTRALPATH.Main
import QAlgLib.CENTRALPATH.Sanity

/-!
# CENTRALPATH: axiom audit

Prints the axioms of the main theorem, of each of its nine parts, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.CENTRALPATH.statement
#print axioms QAlgLib.CENTRALPATH.centralPath
#print axioms QAlgLib.CENTRALPATH.dualCenter
#print axioms QAlgLib.CENTRALPATH.newtonStep
#print axioms QAlgLib.CENTRALPATH.feasibleStep
#print axioms QAlgLib.CENTRALPATH.quadraticConvergence
#print axioms QAlgLib.CENTRALPATH.dualityGap
#print axioms QAlgLib.CENTRALPATH.proximityAfterUpdate
#print axioms QAlgLib.CENTRALPATH.barrierUpdateCount
#print axioms QAlgLib.CENTRALPATH.fullNewtonAlgorithm
#print axioms QAlgLib.CENTRALPATH.kkt_1
#print axioms QAlgLib.CENTRALPATH.proximity_center_1
#print axioms QAlgLib.CENTRALPATH.newtonDs_sh
#print axioms QAlgLib.CENTRALPATH.proximity_sh
#print axioms QAlgLib.CENTRALPATH.xOf_sh
#print axioms QAlgLib.CENTRALPATH.proximity_step_sh
#print axioms QAlgLib.CENTRALPATH.boundary_step
#print axioms QAlgLib.CENTRALPATH.newtonDs_2
#print axioms QAlgLib.CENTRALPATH.xOf_2
#print axioms QAlgLib.CENTRALPATH.proximity_2
#print axioms QAlgLib.CENTRALPATH.printed_count_false
#print axioms QAlgLib.CENTRALPATH.printed_count_false_qdlbm
#print axioms QAlgLib.CENTRALPATH.corrected_count_attained
#print axioms QAlgLib.CENTRALPATH.boundary_case_runs_twice
