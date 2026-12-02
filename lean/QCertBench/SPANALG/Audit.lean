import QCertBench.SPANALG.Main
import QCertBench.SPANALG.Sanity

/-!
# SPANALG: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QCertBench.SPANALG.statement
#print axioms QCertBench.SPANALG.lemma22_claim
#print axioms QCertBench.SPANALG.wsizeAttained_claim
#print axioms QCertBench.SPANALG.theorem52_claim
#print axioms QCertBench.SPANALG.theorem85_claim
#print axioms QCertBench.SPANALG.lemma810_claim
#print axioms QCertBench.SPANALG.theorem89_claim
#print axioms QCertBench.SPANALG.theorem87_claim
#print axioms QCertBench.SPANALG.theorem83_claim
#print axioms QCertBench.SPANALG.theorem61Lower_claim
#print axioms QCertBench.SPANALG.theorem14Lower_claim
#print axioms QCertBench.SPANALG.one_le_wsizeOn
#print axioms QCertBench.SPANALG.key810
#print axioms QCertBench.SPANALG.advPMCost_one_le_advPM
#print axioms QCertBench.SPANALG.exists_min_affine
#print axioms QCertBench.SPANALG.exists_eigenbasis
#print axioms QCertBench.SPANALG.orP_wsizeOn
#print axioms QCertBench.SPANALG.orP_wsize_01
#print axioms QCertBench.SPANALG.theorem87_hyps
#print axioms QCertBench.SPANALG.theorem89_hyps
#print axioms QCertBench.SPANALG.theorem89_false_without_nonzero
#print axioms QCertBench.SPANALG.lemma22_second_false_at_zero
#print axioms QCertBench.SPANALG.printed83_false
#print axioms QCertBench.SPANALG.theorem14_hyps
