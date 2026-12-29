import QAlgLib.BLOCKFLAT.Main
import QAlgLib.BLOCKFLAT.Sanity

/-!
# BLOCKFLAT: axiom audit

Prints the axioms of the main theorem, of the steps of the route (YZZ26 Eqs. (16)–(41)), of item
MATCONC's two inequalities that the route uses, and of the checks in `Setup.lean` and `Sanity.lean`.
Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2). No
theorem of this item takes a flagged result (`items/FLAGGED_RESULTS.md`) as a hypothesis.
-/

#print axioms QAlgLib.BLOCKFLAT.statement
#print axioms QAlgLib.BLOCKFLAT.lemmaIII1
#print axioms QAlgLib.BLOCKFLAT.entry_eq
#print axioms QAlgLib.BLOCKFLAT.sum_norm_coef_sq
#print axioms QAlgLib.BLOCKFLAT.prob_re_entry_ge
#print axioms QAlgLib.BLOCKFLAT.prob_im_entry_ge
#print axioms QAlgLib.BLOCKFLAT.prob_entry_ge
#print axioms QAlgLib.BLOCKFLAT.prob_exists_entry_ge
#print axioms QAlgLib.BLOCKFLAT.exists_signs_entries
#print axioms QAlgLib.BLOCKFLAT.posSemidef_sub_sum
#print axioms QAlgLib.BLOCKFLAT.varianceParam_rankOne_le
#print axioms QAlgLib.BLOCKFLAT.prob_block_ge
#print axioms QAlgLib.BLOCKFLAT.prob_exists_block_ge
#print axioms QAlgLib.BLOCKFLAT.exists_signs_blocks
#print axioms QAlgLib.BLOCKFLAT.norm_blockIJ_le_one
#print axioms QAlgLib.MATCONC.rademacherHoeffding
#print axioms QAlgLib.MATCONC.prob_norm_ge_le
#print axioms QAlgLib.MATCONC.isRademacherFamily_coins
#print axioms QAlgLib.BLOCKFLAT.blockSel_mul_conjTranspose
#print axioms QAlgLib.BLOCKFLAT.sum_conjTranspose_mul_blockSel
#print axioms QAlgLib.BLOCKFLAT.walsh_apply
#print axioms QAlgLib.BLOCKFLAT.flatBound_eq
#print axioms QAlgLib.BLOCKFLAT.hyps
#print axioms QAlgLib.BLOCKFLAT.blockSel_ket
#print axioms QAlgLib.BLOCKFLAT.label_toNat
#print axioms QAlgLib.BLOCKFLAT.isPhaseOracle_iff
#print axioms QAlgLib.BLOCKFLAT.flatBound_lt_one
#print axioms QAlgLib.BLOCKFLAT.without_oracles
#print axioms QAlgLib.BLOCKFLAT.natural_log_lt
