import QAlgLib.AAEXACT.Main
import QAlgLib.AAEXACT.Sanity

/-!
# AAEXACT: axiom audit

Prints the axioms the main theorem depends on, then those of the lemmas later items may use and of
the sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.AAEXACT.statement

#print axioms QAlgLib.AAEXACT.theorem4_proof
#print axioms QAlgLib.AAEXACT.method1_success
#print axioms QAlgLib.AAEXACT.eval_method1Prog
#print axioms QAlgLib.AAEXACT.controlled_phaseOracle
#print axioms QAlgLib.AAEXACT.method2_proof

#print axioms QAlgLib.AAEXACT.Sanity.hyps_hold
#print axioms QAlgLib.AAEXACT.Sanity.example_half
#print axioms QAlgLib.AAEXACT.Sanity.example_three_quarters
