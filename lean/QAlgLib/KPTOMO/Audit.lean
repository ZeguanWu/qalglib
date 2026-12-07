import QAlgLib.KPTOMO.Main
import QAlgLib.KPTOMO.Sanity

/-!
# KPTOMO: axiom audit

Prints the axioms of the main theorem, of each claim, and of the checks in `Sanity.lean`. Each must
list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.KPTOMO.statement
#print axioms QAlgLib.KPTOMO.fact41
#print axioms QAlgLib.KPTOMO.runs
#print axioms QAlgLib.KPTOMO.lemma42
#print axioms QAlgLib.KPTOMO.theorem43
#print axioms QAlgLib.KPTOMO.cost
#print axioms QAlgLib.KPTOMO.sign_wrong_le
#print axioms QAlgLib.KPTOMO.hypotheses_hold
#print axioms QAlgLib.KPTOMO.jointProb_univ
#print axioms QAlgLib.KPTOMO.d_one
#print axioms QAlgLib.KPTOMO.d_two
#print axioms QAlgLib.KPTOMO.d_two_success_nontrivial
#print axioms QAlgLib.KPTOMO.exact_p
#print axioms QAlgLib.KPTOMO.exact_p_neg
#print axioms QAlgLib.KPTOMO.basis_exact
#print axioms QAlgLib.KPTOMO.printed_combined_false
#print axioms QAlgLib.KPTOMO.complex_excluded
