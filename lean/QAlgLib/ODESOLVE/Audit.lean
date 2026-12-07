import QAlgLib.ODESOLVE.Main
import QAlgLib.ODESOLVE.Sanity

/-!
# ODESOLVE: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.ODESOLVE.statement
#print axioms QAlgLib.ODESOLVE.lemma8
#print axioms QAlgLib.ODESOLVE.lemma13
#print axioms QAlgLib.ODESOLVE.lemma14
#print axioms QAlgLib.ODESOLVE.lemma15
#print axioms QAlgLib.ODESOLVE.sparsity
#print axioms QAlgLib.ODESOLVE.parameters
#print axioms QAlgLib.ODESOLVE.correctness
#print axioms QAlgLib.ODESOLVE.Sanity.lemma8_hyps
#print axioms QAlgLib.ODESOLVE.Sanity.lemma8_register
#print axioms QAlgLib.ODESOLVE.Sanity.lemma8_numeric
#print axioms QAlgLib.ODESOLVE.Sanity.lemma13_hyps
#print axioms QAlgLib.ODESOLVE.Sanity.lemma14_hyps
#print axioms QAlgLib.ODESOLVE.Sanity.sparsity_hyps
#print axioms QAlgLib.ODESOLVE.Sanity.parameters_hyps
#print axioms QAlgLib.ODESOLVE.Sanity.exists_close
#print axioms QAlgLib.ODESOLVE.Sanity.correctness_hyps
#print axioms QAlgLib.ODESOLVE.Sanity.exists_close_b
#print axioms QAlgLib.ODESOLVE.Sanity.correctness_hyps_range
