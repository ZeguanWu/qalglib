import QCertBench.BEPROD.Main
import QCertBench.BEPROD.Sanity

/-!
# BEPROD: axiom audit

Prints the axioms of the main theorem, of its five parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.BEPROD.statement
#print axioms QCertBench.BEPROD.lemma53
#print axioms QCertBench.BEPROD.lemma53Printed
#print axioms QCertBench.BEPROD.blockProduct
#print axioms QCertBench.BEPROD.lemma54
#print axioms QCertBench.BEPROD.corollary55
#print axioms QCertBench.BEPROD.tree
#print axioms QCertBench.BEPROD.wires_val
#print axioms QCertBench.BEPROD.hyps_lemma53
#print axioms QCertBench.BEPROD.hyps_lemma53_printed
#print axioms QCertBench.BEPROD.exact_unitary
#print axioms QCertBench.BEPROD.hyps_lemma54
#print axioms QCertBench.BEPROD.hyps_corollary55
#print axioms QCertBench.BEPROD.ry_isBlockEncoding
#print axioms QCertBench.BEPROD.hyps_lemma54_ry
#print axioms QCertBench.BEPROD.printed_bound_false
#print axioms QCertBench.BEPROD.general_bound_tight
#print axioms QCertBench.BEPROD.printed_bound_of_norm_le
#print axioms QCertBench.BEPROD.lemma53_zero_errors
#print axioms QCertBench.BEPROD.lemma54_zero_left
#print axioms QCertBench.BEPROD.lemma54_zero_errors
#print axioms QCertBench.BEPROD.corollary55_zero
#print axioms QCertBench.BEPROD.corollary55_one
#print axioms QCertBench.BEPROD.block_ryEnc_mul
#print axioms QCertBench.BEPROD.ry_product_error
#print axioms QCertBench.BEPROD.leak_term_needed
#print axioms QCertBench.BEPROD.leak_term_needed_instance
#print axioms QCertBench.BEPROD.printed_line_range
