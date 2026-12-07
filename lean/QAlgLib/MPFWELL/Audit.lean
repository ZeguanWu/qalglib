import QAlgLib.MPFWELL.Main
import QAlgLib.MPFWELL.Sanity

/-!
# MPFWELL: axiom audit

Each declaration below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- the main theorem and its six parts
#print axioms QAlgLib.MPFWELL.statement
#print axioms QAlgLib.MPFWELL.eq5
#print axioms QAlgLib.MPFWELL.eq9
#print axioms QAlgLib.MPFWELL.eq9Bounds
#print axioms QAlgLib.MPFWELL.halfNode
#print axioms QAlgLib.MPFWELL.eq10
#print axioms QAlgLib.MPFWELL.theorem1Real
-- main lemmas
#print axioms QAlgLib.MPFWELL.sum_cos_phi
#print axioms QAlgLib.MPFWELL.cc_eq
#print axioms QAlgLib.MPFWELL.sum_cc_cos_pow
#print axioms QAlgLib.MPFWELL.abs_halfCoeff_le
#print axioms QAlgLib.MPFWELL.halfExp_gap
#print axioms QAlgLib.MPFWELL.roundExp_strictAnti
-- non-vacuity and definition checks
#print axioms QAlgLib.MPFWELL.eq5_hyps
#print axioms QAlgLib.MPFWELL.chebCoeff_one
#print axioms QAlgLib.MPFWELL.eq9_one
#print axioms QAlgLib.MPFWELL.symmetricU2_two
#print axioms QAlgLib.MPFWELL.multiproduct_single
