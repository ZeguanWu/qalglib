import QAlgLib.TROTTER.Main
import QAlgLib.TROTTER.Sanity

/-!
# TROTTER: axiom audit

Prints the axioms of the main theorem and of the lemmas it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.TROTTER.statement
#print axioms QAlgLib.TROTTER.lemma6
#print axioms QAlgLib.TROTTER.corollary7
#print axioms QAlgLib.TROTTER.lieTrotterFirstOrder
#print axioms QAlgLib.TROTTER.eq517
#print axioms QAlgLib.TROTTER.eqs54_55
#print axioms QAlgLib.TROTTER.blockFirstOrder
#print axioms QAlgLib.TROTTER.blockLimit
#print axioms QAlgLib.TROTTER.ncTheorem43
#print axioms QAlgLib.TROTTER.iteratedDeriv_eq_zero_of_isBigO
#print axioms QAlgLib.TROTTER.norm_le_of_iteratedDeriv_eq_zero
#print axioms QAlgLib.TROTTER.norm_iteratedDeriv_listExp_le
#print axioms QAlgLib.TROTTER.Sanity.lieTrotter_hyps
#print axioms QAlgLib.TROTTER.Sanity.exact_hyps
#print axioms QAlgLib.TROTTER.Sanity.pauli_hyps
