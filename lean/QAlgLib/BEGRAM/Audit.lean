import QAlgLib.BEGRAM.Main
import QAlgLib.BEGRAM.Sanity

/-!
# BEGRAM: axiom audit

Prints the axioms of the derivation and of the checks in `Sanity.lean`. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.BEGRAM.lemma47
#print axioms QAlgLib.BEGRAM.block_eq_gram
#print axioms QAlgLib.BEGRAM.hyps_lemma47
#print axioms QAlgLib.BEGRAM.gram_one
#print axioms QAlgLib.BEGRAM.case_a_zero
#print axioms QAlgLib.BEGRAM.case_s_zero
#print axioms QAlgLib.BEGRAM.case_s_zero_enc
#print axioms QAlgLib.BEGRAM.gram_swap
