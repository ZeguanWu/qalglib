import QCertBench.UNIVRESOURCE.Main
import QCertBench.UNIVRESOURCE.Sanity

/-!
# UNIVRESOURCE: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.UNIVRESOURCE.statement
#print axioms QCertBench.UNIVRESOURCE.theorem1
#print axioms QCertBench.UNIVRESOURCE.corollary2
#print axioms QCertBench.UNIVRESOURCE.bridge
#print axioms QCertBench.UNIVRESOURCE.onSite_isMeasurement
#print axioms QCertBench.UNIVRESOURCE.bisplit_onSite_mem
#print axioms QCertBench.UNIVRESOURCE.bisplit_onSite_not_mem
#print axioms QCertBench.UNIVRESOURCE.Sanity.allStates_universal
#print axioms QCertBench.UNIVRESOURCE.Sanity.qubitCount_typeII
#print axioms QCertBench.UNIVRESOURCE.Sanity.supAll_qubitCount
#print axioms QCertBench.UNIVRESOURCE.Sanity.cor2_hyps
#print axioms QCertBench.UNIVRESOURCE.Sanity.thm1_hyps
#print axioms QCertBench.UNIVRESOURCE.Sanity.transforms_self
