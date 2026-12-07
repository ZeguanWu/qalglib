import QAlgLib.LOCALCOMP.Main
import QAlgLib.LOCALCOMP.Sanity

/-!
# LOCALCOMP: axiom audit

Prints the axioms of the main theorem, of its nine parts, and of the checks in `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.LOCALCOMP.statement
#print axioms QAlgLib.LOCALCOMP.localComplement
#print axioms QAlgLib.LOCALCOMP.matrixForm
#print axioms QAlgLib.LOCALCOMP.binaryTheorem2
#print axioms QAlgLib.LOCALCOMP.quarterRotations
#print axioms QAlgLib.LOCALCOMP.lcOperator
#print axioms QAlgLib.LOCALCOMP.conjugation
#print axioms QAlgLib.LOCALCOMP.stabilizerMap
#print axioms QAlgLib.LOCALCOMP.lcRule
#print axioms QAlgLib.LOCALCOMP.lcSequence
#print axioms QAlgLib.LOCALCOMP.localComp_path_middle
#print axioms QAlgLib.LOCALCOMP.matrixForm_path
#print axioms QAlgLib.LOCALCOMP.lcRule_edge2
#print axioms QAlgLib.LOCALCOMP.exists_unitary_edge2
#print axioms QAlgLib.LOCALCOMP.printed_eq42_false
