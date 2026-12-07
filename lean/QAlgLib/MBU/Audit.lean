import QAlgLib.MBU.Main
import QAlgLib.MBU.Sanity

/-!
# MBU: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.MBU.statement
#print axioms QAlgLib.MBU.t_state_input
#print axioms QAlgLib.MBU.and_compute_correct
#print axioms QAlgLib.MBU.and_compute_cost
#print axioms QAlgLib.MBU.and_uncompute_correct
#print axioms QAlgLib.MBU.and_uncompute_cost
#print axioms QAlgLib.MBU.temporary_and
#print axioms QAlgLib.MBU.reverse_alternative
#print axioms QAlgLib.MBU.act_andCompute
#print axioms QAlgLib.MBU.kraus_zero
#print axioms QAlgLib.MBU.kraus_one
#print axioms QAlgLib.MBU.no_correction_wrong
#print axioms QAlgLib.MBU.andHolds_needed
#print axioms QAlgLib.MBU.zero_hypotheses
