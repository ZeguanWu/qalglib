import QCertBench.MPFWELL.Main
import QCertBench.MPFWELL.Sanity

/-!
# MPFWELL: axiom audit

Each declaration below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- the main theorem and its six parts
#print axioms QCertBench.MPFWELL.statement
#print axioms QCertBench.MPFWELL.eq5
#print axioms QCertBench.MPFWELL.eq9
#print axioms QCertBench.MPFWELL.eq9Bounds
#print axioms QCertBench.MPFWELL.halfNode
#print axioms QCertBench.MPFWELL.eq10
#print axioms QCertBench.MPFWELL.theorem1Real
-- main lemmas
#print axioms QCertBench.MPFWELL.sum_cos_phi
#print axioms QCertBench.MPFWELL.cc_eq
#print axioms QCertBench.MPFWELL.sum_cc_cos_pow
#print axioms QCertBench.MPFWELL.abs_halfCoeff_le
#print axioms QCertBench.MPFWELL.halfExp_gap
#print axioms QCertBench.MPFWELL.roundExp_strictAnti
-- non-vacuity and definition checks
#print axioms QCertBench.MPFWELL.eq5_hyps
#print axioms QCertBench.MPFWELL.chebCoeff_one
#print axioms QCertBench.MPFWELL.eq9_one
#print axioms QCertBench.MPFWELL.symmetricU2_two
#print axioms QCertBench.MPFWELL.multiproduct_single
