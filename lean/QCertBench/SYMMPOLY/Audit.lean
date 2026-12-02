import QCertBench.SYMMPOLY.Main
import QCertBench.SYMMPOLY.Sanity

/-!
# SYMMPOLY: axiom audit

Prints the axioms of the main theorem `statement`, of its seven parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.SYMMPOLY.statement

#print axioms QCertBench.SYMMPOLY.symValue
#print axioms QCertBench.SYMMPOLY.symDegree
#print axioms QCertBench.SYMMPOLY.symSymmetric
#print axioms QCertBench.SYMMPOLY.symExpansion
#print axioms QCertBench.SYMMPOLY.esymmValue
#print axioms QCertBench.SYMMPOLY.choosePoly
#print axioms QCertBench.SYMMPOLY.lemma32

#print axioms QCertBench.SYMMPOLY.Sanity.hyps
#print axioms QCertBench.SYMMPOLY.Sanity.or_example
#print axioms QCertBench.SYMMPOLY.Sanity.or_example_degree
#print axioms QCertBench.SYMMPOLY.Sanity.orPoly_totalDegree
#print axioms QCertBench.SYMMPOLY.Sanity.const_example
#print axioms QCertBench.SYMMPOLY.Sanity.lower_example
