import QAlgLib.SPANALG.Main
import QAlgLib.SPANALG.Sanity

/-!
# SPANALG: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QAlgLib.SPANALG.statement
#print axioms QAlgLib.SPANALG.lemma22_claim
#print axioms QAlgLib.SPANALG.wsizeAttained_claim
#print axioms QAlgLib.SPANALG.theorem52_claim
#print axioms QAlgLib.SPANALG.theorem85_claim
#print axioms QAlgLib.SPANALG.lemma810_claim
#print axioms QAlgLib.SPANALG.theorem89_claim
#print axioms QAlgLib.SPANALG.theorem87_claim
#print axioms QAlgLib.SPANALG.theorem83_claim
#print axioms QAlgLib.SPANALG.theorem61Lower_claim
#print axioms QAlgLib.SPANALG.theorem14Lower_claim
#print axioms QAlgLib.SPANALG.one_le_wsizeOn
#print axioms QAlgLib.SPANALG.key810
#print axioms QAlgLib.SPANALG.advPMCost_one_le_advPM
#print axioms QAlgLib.SPANALG.exists_min_affine
#print axioms QAlgLib.SPANALG.exists_eigenbasis
#print axioms QAlgLib.SPANALG.orP_wsizeOn
#print axioms QAlgLib.SPANALG.orP_wsize_01
#print axioms QAlgLib.SPANALG.theorem87_hyps
#print axioms QAlgLib.SPANALG.theorem89_hyps
#print axioms QAlgLib.SPANALG.theorem89_false_without_nonzero
#print axioms QAlgLib.SPANALG.lemma22_second_false_at_zero
#print axioms QAlgLib.SPANALG.printed83_false
#print axioms QAlgLib.SPANALG.theorem14_hyps
