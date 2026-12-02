import QCertBench.AAEXACT.Main
import QCertBench.AAEXACT.Sanity

/-!
# AAEXACT: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items may use and of
the sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.AAEXACT.statement

#print axioms QCertBench.AAEXACT.theorem4_proof
#print axioms QCertBench.AAEXACT.method1_success
#print axioms QCertBench.AAEXACT.eval_method1Prog
#print axioms QCertBench.AAEXACT.controlled_phaseOracle
#print axioms QCertBench.AAEXACT.method2_proof

#print axioms QCertBench.AAEXACT.Sanity.hyps_hold
#print axioms QCertBench.AAEXACT.Sanity.example_half
#print axioms QCertBench.AAEXACT.Sanity.example_three_quarters
