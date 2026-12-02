import QCertBench.COMPORACLE.Main
import QCertBench.COMPORACLE.Sanity

/-!
# COMPORACLE: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QCertBench.COMPORACLE.statement
#print axioms QCertBench.COMPORACLE.compUnitary_claim
#print axioms QCertBench.COMPORACLE.purifiedStart_claim
#print axioms QCertBench.COMPORACLE.purification_claim
#print axioms QCertBench.COMPORACLE.compressedRun_claim
#print axioms QCertBench.COMPORACLE.fourierAction_claim
#print axioms QCertBench.COMPORACLE.supportSize_claim
#print axioms QCertBench.COMPORACLE.lemma43_claim
#print axioms QCertBench.COMPORACLE.ineq8_claim
#print axioms QCertBench.COMPORACLE.lemma41_claim
#print axioms QCertBench.COMPORACLE.corollary42_claim
#print axioms QCertBench.COMPORACLE.theorem529_claim
#print axioms QCertBench.COMPORACLE.theorem529BigO_claim
#print axioms QCertBench.COMPORACLE.lemma41_any
#print axioms QCertBench.COMPORACLE.cO_apply
#print axioms QCertBench.COMPORACLE.cO_bound
#print axioms QCertBench.COMPORACLE.block_bound
#print axioms QCertBench.COMPORACLE.compRun_coll_le
#print axioms QCertBench.COMPORACLE.extra_query_apply
#print axioms QCertBench.COMPORACLE.probStd_guess
#print axioms QCertBench.COMPORACLE.probComp_guess
#print axioms QCertBench.COMPORACLE.compRun_guess
