import QAlgLib.BELINCOMB.Main
import QAlgLib.BELINCOMB.Sanity

/-!
# BELINCOMB: axiom audit

Prints the axioms of the main theorem, of its three parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.BELINCOMB.statement
#print axioms QAlgLib.BELINCOMB.lemma52
#print axioms QAlgLib.BELINCOMB.blockIdentity
#print axioms QAlgLib.BELINCOMB.singleUse
#print axioms QAlgLib.BELINCOMB.exists_pair
#print axioms QAlgLib.BELINCOMB.exists_pair_zero
#print axioms QAlgLib.BELINCOMB.hyps_hold
#print axioms QAlgLib.BELINCOMB.hyps_hold_of_unitaries
#print axioms QAlgLib.BELINCOMB.pair_of_prepare
#print axioms QAlgLib.BELINCOMB.hadamard_pair
#print axioms QAlgLib.BELINCOMB.printed_bound_false
#print axioms QAlgLib.BELINCOMB.printed_bound_of_one_le
#print axioms QAlgLib.BELINCOMB.corrected_bound_tight
#print axioms QAlgLib.BELINCOMB.lcu_instance
