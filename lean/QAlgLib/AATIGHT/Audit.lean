import QAlgLib.AATIGHT.Main
import QAlgLib.AATIGHT.Sanity

/-!
# AATIGHT: axiom audit

Prints the axioms the main theorems depend on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.AATIGHT.statement
#print axioms QAlgLib.AATIGHT.derived

#print axioms QAlgLib.AATIGHT.realForm_proof
#print axioms QAlgLib.AATIGHT.lemma9_proof
#print axioms QAlgLib.AATIGHT.lemma20_proof
#print axioms QAlgLib.AATIGHT.corollary21_proof
#print axioms QAlgLib.AATIGHT.amb12_proof
#print axioms QAlgLib.AATIGHT.cond_iff
#print axioms QAlgLib.AATIGHT.aa03_bound
#print axioms QAlgLib.AATIGHT.amp_bound
#print axioms QAlgLib.AATIGHT.cor21_bound
#print axioms QAlgLib.AATIGHT.step_seven_fourths
#print axioms QAlgLib.AATIGHT.norm_good_iter
#print axioms QAlgLib.AATIGHT.good_iter_scale
#print axioms QAlgLib.AATIGHT.iter_pow_of_good_zero

#print axioms QAlgLib.AATIGHT.Sanity.realForm_hyps
#print axioms QAlgLib.AATIGHT.Sanity.cond_eq
#print axioms QAlgLib.AATIGHT.Sanity.next_fails
#print axioms QAlgLib.AATIGHT.Sanity.alphaK_le
#print axioms QAlgLib.AATIGHT.Sanity.sin_boundary
#print axioms QAlgLib.AATIGHT.Sanity.zero_allowed
#print axioms QAlgLib.AATIGHT.Sanity.run_zero
#print axioms QAlgLib.AATIGHT.Sanity.iter_zero
#print axioms QAlgLib.AATIGHT.Sanity.ratio_zero
#print axioms QAlgLib.AATIGHT.Sanity.lemma9_hyps
#print axioms QAlgLib.AATIGHT.Sanity.lemma20_hyps
#print axioms QAlgLib.AATIGHT.Sanity.derived_hyps
#print axioms QAlgLib.AATIGHT.Sanity.boundary_program
#print axioms QAlgLib.AATIGHT.Sanity.bound_boundary_one
#print axioms QAlgLib.AATIGHT.Sanity.cor21_needs_hyp
#print axioms QAlgLib.AATIGHT.Sanity.cgj_step_false
