import QCertBench.TROTTERCOMM.Main
import QCertBench.TROTTERCOMM.Sanity

/-!
# TROTTERCOMM: audit

Prints the axioms of the item's theorem `statement2` (the target), of the superseded first reading
`statement` and its two parts, of the main lemmas and of the sanity checks. Expected: `propext`,
`Classical.choice`, `Quot.sound`.
-/

#print axioms QCertBench.TROTTERCOMM.statement2
#print axioms QCertBench.TROTTERCOMM.theorem11Additive
#print axioms QCertBench.TROTTERCOMM.statement
#print axioms QCertBench.TROTTERCOMM.theorem11
#print axioms QCertBench.TROTTERCOMM.corollary12
#print axioms QCertBench.TROTTERCOMM.norm_remainder_mul_le
#print axioms QCertBench.TROTTERCOMM.alphaComm_le_count
#print axioms QCertBench.TROTTERCOMM.error_eq_sum_remainder
#print axioms QCertBench.TROTTERCOMM.norm_errF_le
#print axioms QCertBench.TROTTERCOMM.norm_additive_le
#print axioms QCertBench.TROTTERCOMM.norm_additive_le_antiHermitian
#print axioms QCertBench.TROTTERCOMM.Sanity.hypotheses
#print axioms QCertBench.TROTTERCOMM.Sanity.p_zero_fails
