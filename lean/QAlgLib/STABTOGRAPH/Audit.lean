import QAlgLib.STABTOGRAPH.Main
import QAlgLib.STABTOGRAPH.Sanity

/-!
# STABTOGRAPH: axiom audit

Prints the axioms of the main theorem, of its five parts, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.STABTOGRAPH.statement
#print axioms QAlgLib.STABTOGRAPH.localSymplectic
#print axioms QAlgLib.STABTOGRAPH.binaryReduction
#print axioms QAlgLib.STABTOGRAPH.theorem1
#print axioms QAlgLib.STABTOGRAPH.graphBasisStates
#print axioms QAlgLib.STABTOGRAPH.proposition4
#print axioms QAlgLib.STABTOGRAPH.binary_core
#print axioms QAlgLib.STABTOGRAPH.isUnit_lowerBlock
#print axioms QAlgLib.STABTOGRAPH.exists_rows
#print axioms QAlgLib.STABTOGRAPH.gate_conj
#print axioms QAlgLib.STABTOGRAPH.prod_gens
#print axioms QAlgLib.STABTOGRAPH.rank_of_independent
#print axioms QAlgLib.STABTOGRAPH.theorem1_core
#print axioms QAlgLib.STABTOGRAPH.Sanity.graphState_isStabilizerState
#print axioms QAlgLib.STABTOGRAPH.Sanity.graphState_hdervb
#print axioms QAlgLib.STABTOGRAPH.Sanity.graph_binary
#print axioms QAlgLib.STABTOGRAPH.Sanity.zero_binary
#print axioms QAlgLib.STABTOGRAPH.Sanity.graphBasis_hyp
#print axioms QAlgLib.STABTOGRAPH.Sanity.exact_needs_qubit
