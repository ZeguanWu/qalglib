import QCertBench.KPTOMO.Main
import QCertBench.KPTOMO.Sanity

/-!
# KPTOMO: axiom audit

Prints the axioms of the main theorem, of each claim, and of the checks in `Sanity.lean`. Each must
list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.KPTOMO.statement
#print axioms QCertBench.KPTOMO.fact41
#print axioms QCertBench.KPTOMO.runs
#print axioms QCertBench.KPTOMO.lemma42
#print axioms QCertBench.KPTOMO.theorem43
#print axioms QCertBench.KPTOMO.cost
#print axioms QCertBench.KPTOMO.sign_wrong_le
#print axioms QCertBench.KPTOMO.hypotheses_hold
#print axioms QCertBench.KPTOMO.jointProb_univ
#print axioms QCertBench.KPTOMO.d_one
#print axioms QCertBench.KPTOMO.d_two
#print axioms QCertBench.KPTOMO.d_two_success_nontrivial
#print axioms QCertBench.KPTOMO.exact_p
#print axioms QCertBench.KPTOMO.exact_p_neg
#print axioms QCertBench.KPTOMO.basis_exact
#print axioms QCertBench.KPTOMO.printed_combined_false
#print axioms QCertBench.KPTOMO.complex_excluded
