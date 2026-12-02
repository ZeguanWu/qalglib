import QCertBench.LOCALCOMP.Main
import QCertBench.LOCALCOMP.Sanity

/-!
# LOCALCOMP: axiom audit

Prints the axioms of the main theorem, of its nine parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.LOCALCOMP.statement
#print axioms QCertBench.LOCALCOMP.localComplement
#print axioms QCertBench.LOCALCOMP.matrixForm
#print axioms QCertBench.LOCALCOMP.binaryTheorem2
#print axioms QCertBench.LOCALCOMP.quarterRotations
#print axioms QCertBench.LOCALCOMP.lcOperator
#print axioms QCertBench.LOCALCOMP.conjugation
#print axioms QCertBench.LOCALCOMP.stabilizerMap
#print axioms QCertBench.LOCALCOMP.lcRule
#print axioms QCertBench.LOCALCOMP.lcSequence
#print axioms QCertBench.LOCALCOMP.localComp_path_middle
#print axioms QCertBench.LOCALCOMP.matrixForm_path
#print axioms QCertBench.LOCALCOMP.lcRule_edge2
#print axioms QCertBench.LOCALCOMP.exists_unitary_edge2
#print axioms QCertBench.LOCALCOMP.printed_eq42_false
