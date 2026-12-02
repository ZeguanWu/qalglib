import QCertBench.LCU2.Main
import QCertBench.LCU2.Sanity

/-! Prints the axioms of the main theorem, its parts and the sanity theorems (AGENTS.md §3 step 4).
Expected: `propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms QCertBench.LCU2.statement
#print axioms QCertBench.LCU2.lemma2
#print axioms QCertBench.LCU2.subtractAlt
#print axioms QCertBench.LCU2.fail_zero_of_eq
#print axioms QCertBench.LCU2.kappa_zero
