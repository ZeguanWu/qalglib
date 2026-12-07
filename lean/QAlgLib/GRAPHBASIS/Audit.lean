import QAlgLib.GRAPHBASIS.Main
import QAlgLib.GRAPHBASIS.Sanity

/-!
# GRAPHBASIS: axiom audit

Prints the axioms of the main theorem, of its five parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.GRAPHBASIS.statement
#print axioms QAlgLib.GRAPHBASIS.zCommutation
#print axioms QAlgLib.GRAPHBASIS.eigenvalues
#print axioms QAlgLib.GRAPHBASIS.graphStateBasis
#print axioms QAlgLib.GRAPHBASIS.jointEigenspaces
#print axioms QAlgLib.GRAPHBASIS.stabilizerProjector
#print axioms QAlgLib.GRAPHBASIS.graphBasis_bot
#print axioms QAlgLib.GRAPHBASIS.graphBasis_top_fin2
#print axioms QAlgLib.GRAPHBASIS.relabel_graphBasis_top_bool
#print axioms QAlgLib.GRAPHBASIS.wSign_injective
