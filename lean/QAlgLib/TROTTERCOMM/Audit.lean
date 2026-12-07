import QAlgLib.TROTTERCOMM.Main
import QAlgLib.TROTTERCOMM.Sanity

/-!
# TROTTERCOMM: audit

Prints the axioms of the item's theorem `statement2` (the target), of the superseded first reading
`statement` and its two parts, of the main lemmas and of the sanity checks. Expected: `propext`,
`Classical.choice`, `Quot.sound`.
-/

#print axioms QAlgLib.TROTTERCOMM.statement2
#print axioms QAlgLib.TROTTERCOMM.theorem11Additive
#print axioms QAlgLib.TROTTERCOMM.statement
#print axioms QAlgLib.TROTTERCOMM.theorem11
#print axioms QAlgLib.TROTTERCOMM.corollary12
#print axioms QAlgLib.TROTTERCOMM.norm_remainder_mul_le
#print axioms QAlgLib.TROTTERCOMM.alphaComm_le_count
#print axioms QAlgLib.TROTTERCOMM.error_eq_sum_remainder
#print axioms QAlgLib.TROTTERCOMM.norm_errF_le
#print axioms QAlgLib.TROTTERCOMM.norm_additive_le
#print axioms QAlgLib.TROTTERCOMM.norm_additive_le_antiHermitian
#print axioms QAlgLib.TROTTERCOMM.Sanity.hypotheses
#print axioms QAlgLib.TROTTERCOMM.Sanity.p_zero_fails
