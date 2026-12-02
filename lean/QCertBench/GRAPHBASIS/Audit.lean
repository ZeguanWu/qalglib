import QCertBench.GRAPHBASIS.Main
import QCertBench.GRAPHBASIS.Sanity

/-!
# GRAPHBASIS: axiom audit

Prints the axioms of the main theorem, of its five parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.GRAPHBASIS.statement
#print axioms QCertBench.GRAPHBASIS.zCommutation
#print axioms QCertBench.GRAPHBASIS.eigenvalues
#print axioms QCertBench.GRAPHBASIS.graphStateBasis
#print axioms QCertBench.GRAPHBASIS.jointEigenspaces
#print axioms QCertBench.GRAPHBASIS.stabilizerProjector
#print axioms QCertBench.GRAPHBASIS.graphBasis_bot
#print axioms QCertBench.GRAPHBASIS.graphBasis_top_fin2
#print axioms QCertBench.GRAPHBASIS.relabel_graphBasis_top_bool
#print axioms QCertBench.GRAPHBASIS.wSign_injective
