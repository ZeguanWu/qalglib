import QCertBench.BEGRAM.Main
import QCertBench.BEGRAM.Sanity

/-!
# BEGRAM: axiom audit

Prints the axioms of the derivation and of the checks in `Sanity.lean`. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.BEGRAM.lemma47
#print axioms QCertBench.BEGRAM.block_eq_gram
#print axioms QCertBench.BEGRAM.hyps_lemma47
#print axioms QCertBench.BEGRAM.gram_one
#print axioms QCertBench.BEGRAM.case_a_zero
#print axioms QCertBench.BEGRAM.case_s_zero
#print axioms QCertBench.BEGRAM.case_s_zero_enc
#print axioms QCertBench.BEGRAM.gram_swap
