import QAlgLib.GRAPHSTATE.Main
import QAlgLib.GRAPHSTATE.Sanity

/-!
# GRAPHSTATE: axiom audit

Prints the axioms the main theorem depends on, then those of its parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.GRAPHSTATE.statement

#print axioms QAlgLib.GRAPHSTATE.plusState
#print axioms QAlgLib.GRAPHSTATE.phaseGate
#print axioms QAlgLib.GRAPHSTATE.graphStates
#print axioms QAlgLib.GRAPHSTATE.correlationOperators
#print axioms QAlgLib.GRAPHSTATE.edgeConjugation
#print axioms QAlgLib.GRAPHSTATE.graphStateStabilized
#print axioms QAlgLib.GRAPHSTATE.stabilizerGroup

#print axioms QAlgLib.GRAPHSTATE.graphState_apply
#print axioms QAlgLib.GRAPHSTATE.graphState_bot
#print axioms QAlgLib.GRAPHSTATE.graphState_top_fin2
#print axioms QAlgLib.GRAPHSTATE.graphState_top_bool
#print axioms QAlgLib.GRAPHSTATE.corrPauli_top_bool
#print axioms QAlgLib.GRAPHSTATE.corrLabel_path3
#print axioms QAlgLib.GRAPHSTATE.exists_toggle
