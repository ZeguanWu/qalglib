import QCertBench.CENTRALPATH.Main
import QCertBench.CENTRALPATH.Sanity

/-!
# CENTRALPATH: axiom audit

Prints the axioms of the main theorem, of each of its nine parts, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.CENTRALPATH.statement
#print axioms QCertBench.CENTRALPATH.centralPath
#print axioms QCertBench.CENTRALPATH.dualCenter
#print axioms QCertBench.CENTRALPATH.newtonStep
#print axioms QCertBench.CENTRALPATH.feasibleStep
#print axioms QCertBench.CENTRALPATH.quadraticConvergence
#print axioms QCertBench.CENTRALPATH.dualityGap
#print axioms QCertBench.CENTRALPATH.proximityAfterUpdate
#print axioms QCertBench.CENTRALPATH.barrierUpdateCount
#print axioms QCertBench.CENTRALPATH.fullNewtonAlgorithm
#print axioms QCertBench.CENTRALPATH.kkt_1
#print axioms QCertBench.CENTRALPATH.proximity_center_1
#print axioms QCertBench.CENTRALPATH.newtonDs_sh
#print axioms QCertBench.CENTRALPATH.proximity_sh
#print axioms QCertBench.CENTRALPATH.xOf_sh
#print axioms QCertBench.CENTRALPATH.proximity_step_sh
#print axioms QCertBench.CENTRALPATH.boundary_step
#print axioms QCertBench.CENTRALPATH.newtonDs_2
#print axioms QCertBench.CENTRALPATH.xOf_2
#print axioms QCertBench.CENTRALPATH.proximity_2
#print axioms QCertBench.CENTRALPATH.printed_count_false
#print axioms QCertBench.CENTRALPATH.printed_count_false_qdlbm
#print axioms QCertBench.CENTRALPATH.corrected_count_attained
#print axioms QCertBench.CENTRALPATH.boundary_case_runs_twice
