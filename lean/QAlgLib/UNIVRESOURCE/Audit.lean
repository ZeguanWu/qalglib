import QAlgLib.UNIVRESOURCE.Main
import QAlgLib.UNIVRESOURCE.Sanity

/-!
# UNIVRESOURCE: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.UNIVRESOURCE.statement
#print axioms QAlgLib.UNIVRESOURCE.theorem1
#print axioms QAlgLib.UNIVRESOURCE.corollary2
#print axioms QAlgLib.UNIVRESOURCE.bridge
#print axioms QAlgLib.UNIVRESOURCE.onSite_isMeasurement
#print axioms QAlgLib.UNIVRESOURCE.bisplit_onSite_mem
#print axioms QAlgLib.UNIVRESOURCE.bisplit_onSite_not_mem
#print axioms QAlgLib.UNIVRESOURCE.Sanity.allStates_universal
#print axioms QAlgLib.UNIVRESOURCE.Sanity.qubitCount_typeII
#print axioms QAlgLib.UNIVRESOURCE.Sanity.supAll_qubitCount
#print axioms QAlgLib.UNIVRESOURCE.Sanity.cor2_hyps
#print axioms QAlgLib.UNIVRESOURCE.Sanity.thm1_hyps
#print axioms QAlgLib.UNIVRESOURCE.Sanity.transforms_self
