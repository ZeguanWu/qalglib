import QCertBench.BELINCOMB.Main
import QCertBench.BELINCOMB.Sanity

/-!
# BELINCOMB: axiom audit

Prints the axioms of the main theorem, of its three parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.BELINCOMB.statement
#print axioms QCertBench.BELINCOMB.lemma52
#print axioms QCertBench.BELINCOMB.blockIdentity
#print axioms QCertBench.BELINCOMB.singleUse
#print axioms QCertBench.BELINCOMB.exists_pair
#print axioms QCertBench.BELINCOMB.exists_pair_zero
#print axioms QCertBench.BELINCOMB.hyps_hold
#print axioms QCertBench.BELINCOMB.hyps_hold_of_unitaries
#print axioms QCertBench.BELINCOMB.pair_of_prepare
#print axioms QCertBench.BELINCOMB.hadamard_pair
#print axioms QCertBench.BELINCOMB.printed_bound_false
#print axioms QCertBench.BELINCOMB.printed_bound_of_one_le
#print axioms QCertBench.BELINCOMB.corrected_bound_tight
#print axioms QCertBench.BELINCOMB.lcu_instance
