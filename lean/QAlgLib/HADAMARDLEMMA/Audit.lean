import QAlgLib.HADAMARDLEMMA.Main
import QAlgLib.HADAMARDLEMMA.Sanity

/-!
# HADAMARDLEMMA: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.HADAMARDLEMMA.statement
#print axioms QAlgLib.HADAMARDLEMMA.lemma19
#print axioms QAlgLib.HADAMARDLEMMA.eq39
#print axioms QAlgLib.HADAMARDLEMMA.theorem10
#print axioms QAlgLib.HADAMARDLEMMA.taylor_conjPath
#print axioms QAlgLib.HADAMARDLEMMA.tendsto_taylor_conjPath
#print axioms QAlgLib.HADAMARDLEMMA.conjPath_eq_exp_ad
#print axioms QAlgLib.HADAMARDLEMMA.remainder_cons
#print axioms QAlgLib.HADAMARDLEMMA.expansion
#print axioms QAlgLib.HADAMARDLEMMA.norm_remainder_le
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.remainder_one_one
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.remainder_two_one
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.eq46_p_zero_false
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.antiHermitian_hyps
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.commuting
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.nilpotent
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.nilpotent_example
#print axioms QAlgLib.HADAMARDLEMMA.Sanity.theorem10_one_one
