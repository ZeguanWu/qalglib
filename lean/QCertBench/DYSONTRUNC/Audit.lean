import QCertBench.DYSONTRUNC.Main
import QCertBench.DYSONTRUNC.Sanity

/-!
# DYSONTRUNC: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.DYSONTRUNC.statement
#print axioms QCertBench.DYSONTRUNC.lemma5Corrected
#print axioms QCertBench.DYSONTRUNC.lemma5ShortTime
#print axioms QCertBench.DYSONTRUNC.evolutionExistsUnique
#print axioms QCertBench.DYSONTRUNC.agreesWithTexp
#print axioms QCertBench.DYSONTRUNC.core
#print axioms QCertBench.DYSONTRUNC.norm_texp_sub_le
#print axioms QCertBench.DYSONTRUNC.sum_error_le
#print axioms QCertBench.DYSONTRUNC.expTail_le
#print axioms QCertBench.DYSONTRUNC.printedLemma5_false
