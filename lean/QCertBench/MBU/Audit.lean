import QCertBench.MBU.Main
import QCertBench.MBU.Sanity

/-!
# MBU: axiom audit

Prints the axioms of the main theorem and of the claims it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.MBU.statement
#print axioms QCertBench.MBU.t_state_input
#print axioms QCertBench.MBU.and_compute_correct
#print axioms QCertBench.MBU.and_compute_cost
#print axioms QCertBench.MBU.and_uncompute_correct
#print axioms QCertBench.MBU.and_uncompute_cost
#print axioms QCertBench.MBU.temporary_and
#print axioms QCertBench.MBU.reverse_alternative
#print axioms QCertBench.MBU.act_andCompute
#print axioms QCertBench.MBU.kraus_zero
#print axioms QCertBench.MBU.kraus_one
#print axioms QCertBench.MBU.no_correction_wrong
#print axioms QCertBench.MBU.andHolds_needed
#print axioms QCertBench.MBU.zero_hypotheses
