import QAlgLib.SMOOTHHAM.Main
import QAlgLib.SMOOTHHAM.Sanity

/-!
# SMOOTHHAM: axiom audit

Prints the axioms of the main theorem, of its steps, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.SMOOTHHAM.statement
#print axioms QAlgLib.SMOOTHHAM.theorem40
#print axioms QAlgLib.SMOOTHHAM.lemma39
#print axioms QAlgLib.SMOOTHHAM.fourier_exists
#print axioms QAlgLib.SMOOTHHAM.trunc_bound
#print axioms QAlgLib.SMOOTHHAM.norm_sum_expI_sub_cfc_le
#print axioms QAlgLib.SMOOTHHAM.block_regroup
#print axioms QAlgLib.SMOOTHHAM.sum_signedVal
#print axioms QAlgLib.SMOOTHHAM.series_hyps_hold
#print axioms QAlgLib.SMOOTHHAM.hyps_hold
#print axioms QAlgLib.SMOOTHHAM.ctrlSim_zero_ham
#print axioms QAlgLib.SMOOTHHAM.ctrlSim_zero
#print axioms QAlgLib.SMOOTHHAM.signedVal_zero
#print axioms QAlgLib.SMOOTHHAM.signedVal_one
#print axioms QAlgLib.SMOOTHHAM.series_hyps_hold_zero
#print axioms QAlgLib.SMOOTHHAM.hyps_hold_general
