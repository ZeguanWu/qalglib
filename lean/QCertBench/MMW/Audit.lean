import QCertBench.MMW.Main
import QCertBench.MMW.Main2
import QCertBench.MMW.Main3
import QCertBench.MMW.Sanity
import QCertBench.MMW.Sanity2

/-! # MMW: axioms of the main theorems, the claims, key lemmas and the sanity checks -/

#print axioms QCertBench.MMW.statement
#print axioms QCertBench.MMW.iterateDensity
#print axioms QCertBench.MMW.expBounds
#print axioms QCertBench.MMW.primalFromFailure
#print axioms QCertBench.MMW.posSemidef_exp
#print axioms QCertBench.MMW.exp_ne_zero
#print axioms QCertBench.MMW.exp_chord_unit
#print axioms QCertBench.MMW.exp_chord_neg
#print axioms QCertBench.MMW.psd_of_spectral
#print axioms QCertBench.MMW.SDP.dir_nonpos
#print axioms QCertBench.MMW.SDP.vertex_lt
#print axioms QCertBench.MMW.mmwIterate_zero
#print axioms QCertBench.MMW.expBounds_hypotheses
#print axioms QCertBench.MMW.primalFromFailure_hypotheses
#print axioms QCertBench.MMW.empty_dualBox_counterexample
#print axioms QCertBench.MMW.exists_oracle
#print axioms QCertBench.MMW.normLE_zero_inInterval_one

/-! ## Statement 3 (the target given the flagged Golden–Thompson inequality, an explicit hypothesis) -/

#print axioms QCertBench.MMW.statement3

/-! ## Statement 2 (with the recorded derivation of AGGW17 Theorems 2 and 5, outside the target) -/

#print axioms QCertBench.MMW.statement2
#print axioms QCertBench.MMW.kaleTheorem10
#print axioms QCertBench.MMW.kaleCorollary3
#print axioms QCertBench.MMW.bsLemma7
#print axioms QCertBench.MMW.aggwTheorem2
#print axioms QCertBench.MMW.bsTheorem8
#print axioms QCertBench.MMW.aggwTheorem5
#print axioms QCertBench.MMW.regret_core
#print axioms QCertBench.MMW.potential_succ_le
#print axioms QCertBench.MMW.kale_eigen
#print axioms QCertBench.MMW.bs_lemma7
#print axioms QCertBench.MMW.aggw_theorem2
#print axioms QCertBench.MMW.neg_log_one_sub_le
#print axioms QCertBench.MMW.quadratic_psd
#print axioms QCertBench.MMW.exp_smul_eq_specFun
#print axioms QCertBench.MMW.ip_eq_sum
#print axioms QCertBench.MMW.exists_eigenvalue_le_ip
#print axioms QCertBench.MMW.eigenvalues_mem_of_inInterval
#print axioms QCertBench.MMW.psd_affine
#print axioms QCertBench.MMW.SDP.slack_avgDual
#print axioms QCertBench.MMW.SDP.primalFromFailure_emptyBox
#print axioms QCertBench.MMW.goldenThompson_of_commute
#print axioms QCertBench.MMW.goldenThompson_one
#print axioms QCertBench.MMW.regret_hypotheses
#print axioms QCertBench.MMW.bsTheorem8_hypotheses
#print axioms QCertBench.MMW.aggwTheorem5_hypotheses
#print axioms QCertBench.MMW.sdpRow_not_dualFeasible
#print axioms QCertBench.MMW.aggwTheorem5_one_row
