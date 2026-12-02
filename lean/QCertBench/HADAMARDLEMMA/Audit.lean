import QCertBench.HADAMARDLEMMA.Main
import QCertBench.HADAMARDLEMMA.Sanity

/-!
# HADAMARDLEMMA: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.HADAMARDLEMMA.statement
#print axioms QCertBench.HADAMARDLEMMA.lemma19
#print axioms QCertBench.HADAMARDLEMMA.eq39
#print axioms QCertBench.HADAMARDLEMMA.theorem10
#print axioms QCertBench.HADAMARDLEMMA.taylor_conjPath
#print axioms QCertBench.HADAMARDLEMMA.tendsto_taylor_conjPath
#print axioms QCertBench.HADAMARDLEMMA.conjPath_eq_exp_ad
#print axioms QCertBench.HADAMARDLEMMA.remainder_cons
#print axioms QCertBench.HADAMARDLEMMA.expansion
#print axioms QCertBench.HADAMARDLEMMA.norm_remainder_le
#print axioms QCertBench.HADAMARDLEMMA.Sanity.remainder_one_one
#print axioms QCertBench.HADAMARDLEMMA.Sanity.remainder_two_one
#print axioms QCertBench.HADAMARDLEMMA.Sanity.eq46_p_zero_false
#print axioms QCertBench.HADAMARDLEMMA.Sanity.antiHermitian_hyps
#print axioms QCertBench.HADAMARDLEMMA.Sanity.commuting
#print axioms QCertBench.HADAMARDLEMMA.Sanity.nilpotent
#print axioms QCertBench.HADAMARDLEMMA.Sanity.nilpotent_example
#print axioms QCertBench.HADAMARDLEMMA.Sanity.theorem10_one_one
