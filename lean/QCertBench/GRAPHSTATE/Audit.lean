import QCertBench.GRAPHSTATE.Main
import QCertBench.GRAPHSTATE.Sanity

/-!
# GRAPHSTATE: axiom audit

Prints the axioms the main theorem depends on, then those of its parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.GRAPHSTATE.statement

#print axioms QCertBench.GRAPHSTATE.plusState
#print axioms QCertBench.GRAPHSTATE.phaseGate
#print axioms QCertBench.GRAPHSTATE.graphStates
#print axioms QCertBench.GRAPHSTATE.correlationOperators
#print axioms QCertBench.GRAPHSTATE.edgeConjugation
#print axioms QCertBench.GRAPHSTATE.graphStateStabilized
#print axioms QCertBench.GRAPHSTATE.stabilizerGroup

#print axioms QCertBench.GRAPHSTATE.graphState_apply
#print axioms QCertBench.GRAPHSTATE.graphState_bot
#print axioms QCertBench.GRAPHSTATE.graphState_top_fin2
#print axioms QCertBench.GRAPHSTATE.graphState_top_bool
#print axioms QCertBench.GRAPHSTATE.corrPauli_top_bool
#print axioms QCertBench.GRAPHSTATE.corrLabel_path3
#print axioms QCertBench.GRAPHSTATE.exists_toggle
