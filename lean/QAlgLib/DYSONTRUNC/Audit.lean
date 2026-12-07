import QAlgLib.DYSONTRUNC.Main
import QAlgLib.DYSONTRUNC.Sanity

/-!
# DYSONTRUNC: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.DYSONTRUNC.statement
#print axioms QAlgLib.DYSONTRUNC.lemma5Corrected
#print axioms QAlgLib.DYSONTRUNC.lemma5ShortTime
#print axioms QAlgLib.DYSONTRUNC.evolutionExistsUnique
#print axioms QAlgLib.DYSONTRUNC.agreesWithTexp
#print axioms QAlgLib.DYSONTRUNC.core
#print axioms QAlgLib.DYSONTRUNC.norm_texp_sub_le
#print axioms QAlgLib.DYSONTRUNC.sum_error_le
#print axioms QAlgLib.DYSONTRUNC.expTail_le
#print axioms QAlgLib.DYSONTRUNC.printedLemma5_false
