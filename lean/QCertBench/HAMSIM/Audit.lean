import QCertBench.HAMSIM.Main
import QCertBench.HAMSIM.Sanity

/-!
# HAMSIM: axiom audit

Prints the axioms of the main theorem, of its eight parts, of the lemmas the proof must prove under
rule 4 (Suzuki's order, the `1`-sparse simulation, the compilation of a query algorithm), and of the
sanity theorems. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.HAMSIM.statement
#print axioms QCertBench.HAMSIM.lemma1
#print axioms QCertBench.HAMSIM.traceDistanceBound
#print axioms QCertBench.HAMSIM.theorem1
#print axioms QCertBench.HAMSIM.eq2
#print axioms QCertBench.HAMSIM.lemma2
#print axioms QCertBench.HAMSIM.theorem2
#print axioms QCertBench.HAMSIM.rowGivesColumn
#print axioms QCertBench.HAMSIM.dhmColouring
#print axioms QCertBench.HAMSIM.suzPath_order
#print axioms QCertBench.HAMSIM.suzuki_bound
#print axioms QCertBench.HAMSIM.word_error
#print axioms QCertBench.HAMSIM.nuX_ne
#print axioms QCertBench.HAMSIM.zn_le
#print axioms QCertBench.HAMSIM.norm_rowPiece_le
#print axioms QCertBench.HAMSIM.queryL_action
#print axioms QCertBench.HAMSIM.computeG_action
#print axioms QCertBench.HAMSIM.pieceL_action
#print axioms QCertBench.HAMSIM.wordL_action
#print axioms QCertBench.HAMSIM.Sanity.exists_valueCode
#print axioms QCertBench.HAMSIM.Sanity.exists_rowFunction
#print axioms QCertBench.HAMSIM.Sanity.exists_rowOracle
#print axioms QCertBench.HAMSIM.Sanity.valueOracle_exists
#print axioms QCertBench.HAMSIM.Sanity.positionOracle_example
#print axioms QCertBench.HAMSIM.Sanity.theorem2_hyps
#print axioms QCertBench.HAMSIM.Sanity.rowSparse_of_rowFunction
#print axioms QCertBench.HAMSIM.Sanity.row_not_col
#print axioms QCertBench.HAMSIM.Sanity.lemma1_hyps
#print axioms QCertBench.HAMSIM.Sanity.eq2_hyps
#print axioms QCertBench.HAMSIM.Sanity.lemma1_false_without_norm
#print axioms QCertBench.HAMSIM.Sanity.logStar_two
