import QCertBench.STABTOGRAPH.Main
import QCertBench.STABTOGRAPH.Sanity

/-!
# STABTOGRAPH: axiom audit

Prints the axioms of the main theorem, of its five parts, of the key lemmas, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.STABTOGRAPH.statement
#print axioms QCertBench.STABTOGRAPH.localSymplectic
#print axioms QCertBench.STABTOGRAPH.binaryReduction
#print axioms QCertBench.STABTOGRAPH.theorem1
#print axioms QCertBench.STABTOGRAPH.graphBasisStates
#print axioms QCertBench.STABTOGRAPH.proposition4
#print axioms QCertBench.STABTOGRAPH.binary_core
#print axioms QCertBench.STABTOGRAPH.isUnit_lowerBlock
#print axioms QCertBench.STABTOGRAPH.exists_rows
#print axioms QCertBench.STABTOGRAPH.gate_conj
#print axioms QCertBench.STABTOGRAPH.prod_gens
#print axioms QCertBench.STABTOGRAPH.rank_of_independent
#print axioms QCertBench.STABTOGRAPH.theorem1_core
#print axioms QCertBench.STABTOGRAPH.Sanity.graphState_isStabilizerState
#print axioms QCertBench.STABTOGRAPH.Sanity.graphState_hdervb
#print axioms QCertBench.STABTOGRAPH.Sanity.graph_binary
#print axioms QCertBench.STABTOGRAPH.Sanity.zero_binary
#print axioms QCertBench.STABTOGRAPH.Sanity.graphBasis_hyp
#print axioms QCertBench.STABTOGRAPH.Sanity.exact_needs_qubit
