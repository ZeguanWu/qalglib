import QCertBench.SMOOTHHAM.Main
import QCertBench.SMOOTHHAM.Sanity

/-!
# SMOOTHHAM: axiom audit

Prints the axioms of the main theorem, of its steps, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.SMOOTHHAM.statement
#print axioms QCertBench.SMOOTHHAM.theorem40
#print axioms QCertBench.SMOOTHHAM.lemma39
#print axioms QCertBench.SMOOTHHAM.fourier_exists
#print axioms QCertBench.SMOOTHHAM.trunc_bound
#print axioms QCertBench.SMOOTHHAM.norm_sum_expI_sub_cfc_le
#print axioms QCertBench.SMOOTHHAM.block_regroup
#print axioms QCertBench.SMOOTHHAM.sum_signedVal
#print axioms QCertBench.SMOOTHHAM.series_hyps_hold
#print axioms QCertBench.SMOOTHHAM.hyps_hold
#print axioms QCertBench.SMOOTHHAM.ctrlSim_zero_ham
#print axioms QCertBench.SMOOTHHAM.ctrlSim_zero
#print axioms QCertBench.SMOOTHHAM.signedVal_zero
#print axioms QCertBench.SMOOTHHAM.signedVal_one
#print axioms QCertBench.SMOOTHHAM.series_hyps_hold_zero
#print axioms QCertBench.SMOOTHHAM.hyps_hold_general
