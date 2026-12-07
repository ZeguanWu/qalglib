import QAlgLib.HAMSIM.Main
import QAlgLib.HAMSIM.Sanity

/-!
# HAMSIM: axiom audit

Prints the axioms of the main theorem, of its eight parts, of the lemmas the proof must prove under
rule 4 (Suzuki's order, the `1`-sparse simulation, the compilation of a query algorithm), and of the
sanity theorems. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.HAMSIM.statement
#print axioms QAlgLib.HAMSIM.lemma1
#print axioms QAlgLib.HAMSIM.traceDistanceBound
#print axioms QAlgLib.HAMSIM.theorem1
#print axioms QAlgLib.HAMSIM.eq2
#print axioms QAlgLib.HAMSIM.lemma2
#print axioms QAlgLib.HAMSIM.theorem2
#print axioms QAlgLib.HAMSIM.rowGivesColumn
#print axioms QAlgLib.HAMSIM.dhmColouring
#print axioms QAlgLib.HAMSIM.suzPath_order
#print axioms QAlgLib.HAMSIM.suzuki_bound
#print axioms QAlgLib.HAMSIM.word_error
#print axioms QAlgLib.HAMSIM.nuX_ne
#print axioms QAlgLib.HAMSIM.zn_le
#print axioms QAlgLib.HAMSIM.norm_rowPiece_le
#print axioms QAlgLib.HAMSIM.queryL_action
#print axioms QAlgLib.HAMSIM.computeG_action
#print axioms QAlgLib.HAMSIM.pieceL_action
#print axioms QAlgLib.HAMSIM.wordL_action
#print axioms QAlgLib.HAMSIM.Sanity.exists_valueCode
#print axioms QAlgLib.HAMSIM.Sanity.exists_rowFunction
#print axioms QAlgLib.HAMSIM.Sanity.exists_rowOracle
#print axioms QAlgLib.HAMSIM.Sanity.valueOracle_exists
#print axioms QAlgLib.HAMSIM.Sanity.positionOracle_example
#print axioms QAlgLib.HAMSIM.Sanity.theorem2_hyps
#print axioms QAlgLib.HAMSIM.Sanity.rowSparse_of_rowFunction
#print axioms QAlgLib.HAMSIM.Sanity.row_not_col
#print axioms QAlgLib.HAMSIM.Sanity.lemma1_hyps
#print axioms QAlgLib.HAMSIM.Sanity.eq2_hyps
#print axioms QAlgLib.HAMSIM.Sanity.lemma1_false_without_norm
#print axioms QAlgLib.HAMSIM.Sanity.logStar_two
