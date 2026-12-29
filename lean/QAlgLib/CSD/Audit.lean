import QAlgLib.CSD.Main
import QAlgLib.CSD.Sanity

/-!
# CSD: axiom audit

Prints the axioms of the main theorem and its three parts, of the route lemmas (the general form
`csd_general`, the `D₂₂` step `d22_form` of issue USYN-3, the Gram lemma
`exists_isUnitaryR_of_gram`), and of the checks in `Sanity.lean`. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CSD.statement
#print axioms QAlgLib.CSD.theoremOne
#print axioms QAlgLib.CSD.equalBlocks
#print axioms QAlgLib.CSD.tanTheorem32
#print axioms QAlgLib.CSD.csd_general
#print axioms QAlgLib.CSD.d22_form
#print axioms QAlgLib.CSD.exists_isUnitaryR_of_gram
#print axioms QAlgLib.CSD.hyps_theoremOne
#print axioms QAlgLib.CSD.hyps_equalBlocks
#print axioms QAlgLib.CSD.hyps_tan
#print axioms QAlgLib.CSD.csdForm_transpose_mul_self
#print axioms QAlgLib.CSD.csdForm_mul_transpose_self
#print axioms QAlgLib.CSD.cosSinForm_mem_unitaryGroup
#print axioms QAlgLib.CSD.csdForm_two
