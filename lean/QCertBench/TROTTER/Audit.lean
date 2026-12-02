import QCertBench.TROTTER.Main
import QCertBench.TROTTER.Sanity

/-!
# TROTTER: axiom audit

Prints the axioms of the main theorem and of the lemmas it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.TROTTER.statement
#print axioms QCertBench.TROTTER.lemma6
#print axioms QCertBench.TROTTER.corollary7
#print axioms QCertBench.TROTTER.lieTrotterFirstOrder
#print axioms QCertBench.TROTTER.eq517
#print axioms QCertBench.TROTTER.eqs54_55
#print axioms QCertBench.TROTTER.blockFirstOrder
#print axioms QCertBench.TROTTER.blockLimit
#print axioms QCertBench.TROTTER.ncTheorem43
#print axioms QCertBench.TROTTER.iteratedDeriv_eq_zero_of_isBigO
#print axioms QCertBench.TROTTER.norm_le_of_iteratedDeriv_eq_zero
#print axioms QCertBench.TROTTER.norm_iteratedDeriv_listExp_le
#print axioms QCertBench.TROTTER.Sanity.lieTrotter_hyps
#print axioms QCertBench.TROTTER.Sanity.exact_hyps
#print axioms QCertBench.TROTTER.Sanity.pauli_hyps
