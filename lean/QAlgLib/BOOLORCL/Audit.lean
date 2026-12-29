import QAlgLib.BOOLORCL.Main

/-!
# BOOLORCL: axiom audit

Prints the axioms of the main theorem and its three claims, of the route lemmas, and of the checks in
`Sanity.lean` and `Sanity2.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.BOOLORCL.statement2
#print axioms QAlgLib.BOOLORCL.lookupSplit
#print axioms QAlgLib.BOOLORCL.booleanOracleLe
#print axioms QAlgLib.BOOLORCL.signOracle_claim
#print axioms QAlgLib.BOOLORCL.exactImpl_lookup
#print axioms QAlgLib.BOOLORCL.exists_lookup
#print axioms QAlgLib.BOOLORCL.exists_indicator
#print axioms QAlgLib.BOOLORCL.hasExactImpl_signOracle
#print axioms QAlgLib.BOOLORCL.split_le
#print axioms QAlgLib.BOOLORCL.statement2_hyps
#print axioms QAlgLib.BOOLORCL.booleanOracleLe_of_booleanOracle
#print axioms QAlgLib.BOOLORCL.act_boolOracle_ket
#print axioms QAlgLib.BOOLORCL.boolOracle_mem_unitaryGroup
#print axioms QAlgLib.BOOLORCL.booleanOracle_hyps
#print axioms QAlgLib.BOOLORCL.not_exactImpl_nil_bool
#print axioms QAlgLib.BOOLORCL.act_signOracle_ket
#print axioms QAlgLib.BOOLORCL.signOracle_hyps
#print axioms QAlgLib.BOOLORCL.not_exactImpl_nil_sign
#print axioms QAlgLib.BOOLORCL.hasExactImpl_boolOracle_and
#print axioms QAlgLib.BOOLORCL.not_exactImpl_boolOracle_and_swapped
#print axioms QAlgLib.BOOLORCL.hasExactImpl_signOracle_neg_one
#print axioms QAlgLib.BOOLORCL.booleanOracle_blockForm
#print axioms QAlgLib.BOOLORCL.signOracle_blockForm
