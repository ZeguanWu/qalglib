import QAlgLib.BEPROD.Main
import QAlgLib.BEPROD.Sanity

/-!
# BEPROD: axiom audit

Prints the axioms of the main theorem, of its five parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.BEPROD.statement
#print axioms QAlgLib.BEPROD.lemma53
#print axioms QAlgLib.BEPROD.lemma53Printed
#print axioms QAlgLib.BEPROD.blockProduct
#print axioms QAlgLib.BEPROD.lemma54
#print axioms QAlgLib.BEPROD.corollary55
#print axioms QAlgLib.BEPROD.tree
#print axioms QAlgLib.BEPROD.wires_val
#print axioms QAlgLib.BEPROD.hyps_lemma53
#print axioms QAlgLib.BEPROD.hyps_lemma53_printed
#print axioms QAlgLib.BEPROD.exact_unitary
#print axioms QAlgLib.BEPROD.hyps_lemma54
#print axioms QAlgLib.BEPROD.hyps_corollary55
#print axioms QAlgLib.BEPROD.ry_isBlockEncoding
#print axioms QAlgLib.BEPROD.hyps_lemma54_ry
#print axioms QAlgLib.BEPROD.printed_bound_false
#print axioms QAlgLib.BEPROD.general_bound_tight
#print axioms QAlgLib.BEPROD.printed_bound_of_norm_le
#print axioms QAlgLib.BEPROD.lemma53_zero_errors
#print axioms QAlgLib.BEPROD.lemma54_zero_left
#print axioms QAlgLib.BEPROD.lemma54_zero_errors
#print axioms QAlgLib.BEPROD.corollary55_zero
#print axioms QAlgLib.BEPROD.corollary55_one
#print axioms QAlgLib.BEPROD.block_ryEnc_mul
#print axioms QAlgLib.BEPROD.ry_product_error
#print axioms QAlgLib.BEPROD.leak_term_needed
#print axioms QAlgLib.BEPROD.leak_term_needed_instance
#print axioms QAlgLib.BEPROD.printed_line_range
