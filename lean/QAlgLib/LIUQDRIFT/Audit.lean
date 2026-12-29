import QAlgLib.LIUQDRIFT.Main
import QAlgLib.LIUQDRIFT.Sanity
import QAlgLib.LIUQDRIFT.Sanity2
import QAlgLib.LIUQDRIFT.Sanity3

/-!
# LIUQDRIFT: axiom audit

Prints the axioms of the main theorems of parts 1, 2 and 3 (`statementPart1`, `statementPart2`,
`statementPart3`), of the three parts of part 1, of the three clauses of part 2 (Lemma 5:
`lemma5Algebra`, `lemma5BlockBound`, `lemma5Circuits`), of the main steps of their proofs, and of the
checks in `Sanity.lean`, `Sanity2.lean` and `Sanity3.lean`. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2). No theorem of this item takes a flagged
result (`items/FLAGGED_RESULTS.md`) as a hypothesis.
-/

-- part 1: the target and its parts
#print axioms QAlgLib.LIUQDRIFT.statementPart1
#print axioms QAlgLib.LIUQDRIFT.lemma4
#print axioms QAlgLib.LIUQDRIFT.lemma6
#print axioms QAlgLib.LIUQDRIFT.lemma8Sampling
-- Lemma 4: bias, Freedman tail, probability bound, sample size
#print axioms QAlgLib.LIUQDRIFT.norm_mean_pow_sub_le
#print axioms QAlgLib.LIUQDRIFT.sum_trExp_dil_le
#print axioms QAlgLib.LIUQDRIFT.sum_weight_trExp_le
#print axioms QAlgLib.LIUQDRIFT.sampleProb_le_norm_le
#print axioms QAlgLib.LIUQDRIFT.lemma4_prob
#print axioms QAlgLib.LIUQDRIFT.meetsA1_leastNq
#print axioms QAlgLib.LIUQDRIFT.leastNq_le
-- Lemma 6: block algebra, binomial law, Bernstein family, variance, good event
#print axioms QAlgLib.LIUQDRIFT.norm_le_of_blocks
#print axioms QAlgLib.LIUQDRIFT.norm_pairPart_le
#print axioms QAlgLib.LIUQDRIFT.sum_pairPart_sq
#print axioms QAlgLib.LIUQDRIFT.norm_pinch_le
#print axioms QAlgLib.LIUQDRIFT.hasLaw_card_filter
#print axioms QAlgLib.LIUQDRIFT.isBernsteinFamily_summand
#print axioms QAlgLib.LIUQDRIFT.matVar_summand_le
#print axioms QAlgLib.LIUQDRIFT.goodSplit_of
#print axioms QAlgLib.LIUQDRIFT.prob_goodSplit
-- Lemma 8, first clause: (D2) and Markov
#print axioms QAlgLib.LIUQDRIFT.sum_weight_mul_weightedTime
#print axioms QAlgLib.LIUQDRIFT.sampleProb_weightedTime_gt_le
-- the checks in Sanity.lean
#print axioms QAlgLib.LIUQDRIFT.Sanity.lemma4_hyps
#print axioms QAlgLib.LIUQDRIFT.Sanity.exists_uniformAssignment
#print axioms QAlgLib.LIUQDRIFT.Sanity.lemma6_hyps
#print axioms QAlgLib.LIUQDRIFT.Sanity.lemma8_hyps
-- part 2: Lemma 5, the algebra and the circuits
#print axioms QAlgLib.LIUQDRIFT.lemma5Algebra
#print axioms QAlgLib.LIUQDRIFT.lemma5Circuits
#print axioms QAlgLib.LIUQDRIFT.statementPart2_of_blockBound
#print axioms QAlgLib.LIUQDRIFT.statementPart2
#print axioms QAlgLib.LIUQDRIFT.lemma5BlockBound
-- Eq. (12): split, diagonal part (Fact 1), off-diagonal part (Facts 3 and 2), assembly
#print axioms QAlgLib.LIUQDRIFT.flatP_conj_split
#print axioms QAlgLib.LIUQDRIFT.mul_diag_mul_diag_mul_eq_offDiag
#print axioms QAlgLib.LIUQDRIFT.prob_eq_one_sub
#print axioms QAlgLib.LIUQDRIFT.prob_mono_signs
#print axioms QAlgLib.LIUQDRIFT.prob_le_of_forall
#print axioms QAlgLib.LIUQDRIFT.identDistrib_vec
#print axioms QAlgLib.LIUQDRIFT.indepFun_vec
#print axioms QAlgLib.LIUQDRIFT.cHW_spec
#print axioms QAlgLib.LIUQDRIFT.quad_eq
#print axioms QAlgLib.LIUQDRIFT.trace_quadMat
#print axioms QAlgLib.LIUQDRIFT.frobSq_quadMat_le
#print axioms QAlgLib.LIUQDRIFT.prob_diag_le
#print axioms QAlgLib.LIUQDRIFT.cDec_spec
#print axioms QAlgLib.LIUQDRIFT.varianceParam_row_le
#print axioms QAlgLib.LIUQDRIFT.varianceParam_Y_le
#print axioms QAlgLib.LIUQDRIFT.prob_rows_bad_le
#print axioms QAlgLib.LIUQDRIFT.prob_Y_ge
#print axioms QAlgLib.LIUQDRIFT.prob_off_block_le
#print axioms QAlgLib.LIUQDRIFT.blk_le_of_good
#print axioms QAlgLib.LIUQDRIFT.prob_bad_le
#print axioms QAlgLib.LIUQDRIFT.thr_le
#print axioms QAlgLib.LIUQDRIFT.fail_le
#print axioms QAlgLib.LIUQDRIFT.flatP_transpose_mul
#print axioms QAlgLib.LIUQDRIFT.flatQ_transpose_mul
#print axioms QAlgLib.LIUQDRIFT.expI_conj
#print axioms QAlgLib.LIUQDRIFT.hasExactImpl_walsh
#print axioms QAlgLib.LIUQDRIFT.hasExactImpl_flatP
#print axioms QAlgLib.LIUQDRIFT.Sanity2.lemma5_hyps
#print axioms QAlgLib.LIUQDRIFT.Sanity2.exists_signPair
#print axioms QAlgLib.LIUQDRIFT.Sanity2.lemma5BlockBound_hyps
-- part 3: Lemma 8, the QSVT clause
#print axioms QAlgLib.LIUQDRIFT.statementPart3
#print axioms QAlgLib.LIUQDRIFT.lemma8QSVT
#print axioms QAlgLib.LIUQDRIFT.orderedProd_eq_ofFn
#print axioms QAlgLib.LIUQDRIFT.evolution_time_eq_segment
#print axioms QAlgLib.LIUQDRIFT.segment_mem_unitaryGroup
#print axioms QAlgLib.LIUQDRIFT.Sanity3.exists_good_sample
#print axioms QAlgLib.LIUQDRIFT.Sanity3.lemma8QSVT_hyps
