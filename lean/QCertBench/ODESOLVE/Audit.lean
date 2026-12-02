import QCertBench.ODESOLVE.Main
import QCertBench.ODESOLVE.Sanity

/-!
# ODESOLVE: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.ODESOLVE.statement
#print axioms QCertBench.ODESOLVE.lemma8
#print axioms QCertBench.ODESOLVE.lemma13
#print axioms QCertBench.ODESOLVE.lemma14
#print axioms QCertBench.ODESOLVE.lemma15
#print axioms QCertBench.ODESOLVE.sparsity
#print axioms QCertBench.ODESOLVE.parameters
#print axioms QCertBench.ODESOLVE.correctness
#print axioms QCertBench.ODESOLVE.Sanity.lemma8_hyps
#print axioms QCertBench.ODESOLVE.Sanity.lemma8_register
#print axioms QCertBench.ODESOLVE.Sanity.lemma8_numeric
#print axioms QCertBench.ODESOLVE.Sanity.lemma13_hyps
#print axioms QCertBench.ODESOLVE.Sanity.lemma14_hyps
#print axioms QCertBench.ODESOLVE.Sanity.sparsity_hyps
#print axioms QCertBench.ODESOLVE.Sanity.parameters_hyps
#print axioms QCertBench.ODESOLVE.Sanity.exists_close
#print axioms QCertBench.ODESOLVE.Sanity.correctness_hyps
#print axioms QCertBench.ODESOLVE.Sanity.exists_close_b
#print axioms QCertBench.ODESOLVE.Sanity.correctness_hyps_range
