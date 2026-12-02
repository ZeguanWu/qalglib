import QCertBench.AATIGHT.Main
import QCertBench.AATIGHT.Sanity

/-!
# AATIGHT: axiom audit

Prints the axioms the main theorems depend on, then those of the lemmas later items use and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.AATIGHT.statement
#print axioms QCertBench.AATIGHT.derived

#print axioms QCertBench.AATIGHT.realForm_proof
#print axioms QCertBench.AATIGHT.lemma9_proof
#print axioms QCertBench.AATIGHT.lemma20_proof
#print axioms QCertBench.AATIGHT.corollary21_proof
#print axioms QCertBench.AATIGHT.amb12_proof
#print axioms QCertBench.AATIGHT.cond_iff
#print axioms QCertBench.AATIGHT.aa03_bound
#print axioms QCertBench.AATIGHT.amp_bound
#print axioms QCertBench.AATIGHT.cor21_bound
#print axioms QCertBench.AATIGHT.step_seven_fourths
#print axioms QCertBench.AATIGHT.norm_good_iter
#print axioms QCertBench.AATIGHT.good_iter_scale
#print axioms QCertBench.AATIGHT.iter_pow_of_good_zero

#print axioms QCertBench.AATIGHT.Sanity.realForm_hyps
#print axioms QCertBench.AATIGHT.Sanity.cond_eq
#print axioms QCertBench.AATIGHT.Sanity.next_fails
#print axioms QCertBench.AATIGHT.Sanity.alphaK_le
#print axioms QCertBench.AATIGHT.Sanity.sin_boundary
#print axioms QCertBench.AATIGHT.Sanity.zero_allowed
#print axioms QCertBench.AATIGHT.Sanity.run_zero
#print axioms QCertBench.AATIGHT.Sanity.iter_zero
#print axioms QCertBench.AATIGHT.Sanity.ratio_zero
#print axioms QCertBench.AATIGHT.Sanity.lemma9_hyps
#print axioms QCertBench.AATIGHT.Sanity.lemma20_hyps
#print axioms QCertBench.AATIGHT.Sanity.derived_hyps
#print axioms QCertBench.AATIGHT.Sanity.boundary_program
#print axioms QCertBench.AATIGHT.Sanity.bound_boundary_one
#print axioms QCertBench.AATIGHT.Sanity.cor21_needs_hyp
#print axioms QCertBench.AATIGHT.Sanity.cgj_step_false
