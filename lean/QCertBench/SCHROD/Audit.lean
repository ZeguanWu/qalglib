import QCertBench.SCHROD.Main
import QCertBench.SCHROD.Sanity

/-! Prints the axioms of the main theorem and the sanity theorems (AGENTS.md §3 step 4).
Expected: `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms QCertBench.SCHROD.statement
#print axioms QCertBench.SCHROD.projection_holds
#print axioms QCertBench.SCHROD.counterexample_holds
#print axioms QCertBench.SCHROD.eigenbasis_exists
#print axioms QCertBench.SCHROD.evenSol_eigenvector
