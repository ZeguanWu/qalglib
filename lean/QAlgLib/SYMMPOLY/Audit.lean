import QAlgLib.SYMMPOLY.Main
import QAlgLib.SYMMPOLY.Sanity

/-!
# SYMMPOLY: axiom audit

Prints the axioms of the main theorem `statement`, of its seven parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.SYMMPOLY.statement

#print axioms QAlgLib.SYMMPOLY.symValue
#print axioms QAlgLib.SYMMPOLY.symDegree
#print axioms QAlgLib.SYMMPOLY.symSymmetric
#print axioms QAlgLib.SYMMPOLY.symExpansion
#print axioms QAlgLib.SYMMPOLY.esymmValue
#print axioms QAlgLib.SYMMPOLY.choosePoly
#print axioms QAlgLib.SYMMPOLY.lemma32

#print axioms QAlgLib.SYMMPOLY.Sanity.hyps
#print axioms QAlgLib.SYMMPOLY.Sanity.or_example
#print axioms QAlgLib.SYMMPOLY.Sanity.or_example_degree
#print axioms QAlgLib.SYMMPOLY.Sanity.orPoly_totalDegree
#print axioms QAlgLib.SYMMPOLY.Sanity.const_example
#print axioms QAlgLib.SYMMPOLY.Sanity.lower_example
