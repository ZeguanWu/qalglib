import QAlgLib.COMPORACLE.Main
import QAlgLib.COMPORACLE.Sanity

/-!
# COMPORACLE: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QAlgLib.COMPORACLE.statement
#print axioms QAlgLib.COMPORACLE.compUnitary_claim
#print axioms QAlgLib.COMPORACLE.purifiedStart_claim
#print axioms QAlgLib.COMPORACLE.purification_claim
#print axioms QAlgLib.COMPORACLE.compressedRun_claim
#print axioms QAlgLib.COMPORACLE.fourierAction_claim
#print axioms QAlgLib.COMPORACLE.supportSize_claim
#print axioms QAlgLib.COMPORACLE.lemma43_claim
#print axioms QAlgLib.COMPORACLE.ineq8_claim
#print axioms QAlgLib.COMPORACLE.lemma41_claim
#print axioms QAlgLib.COMPORACLE.corollary42_claim
#print axioms QAlgLib.COMPORACLE.theorem529_claim
#print axioms QAlgLib.COMPORACLE.theorem529BigO_claim
#print axioms QAlgLib.COMPORACLE.lemma41_any
#print axioms QAlgLib.COMPORACLE.cO_apply
#print axioms QAlgLib.COMPORACLE.cO_bound
#print axioms QAlgLib.COMPORACLE.block_bound
#print axioms QAlgLib.COMPORACLE.compRun_coll_le
#print axioms QAlgLib.COMPORACLE.extra_query_apply
#print axioms QAlgLib.COMPORACLE.probStd_guess
#print axioms QAlgLib.COMPORACLE.probComp_guess
#print axioms QAlgLib.COMPORACLE.compRun_guess
