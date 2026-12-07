import QAlgLib.TRACEDIST.Main
import QAlgLib.TRACEDIST.Sanity

/-!
# TRACEDIST: axiom audit

Prints the axioms of the main theorem and of its three parts, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.TRACEDIST.statement
#print axioms QAlgLib.TRACEDIST.traceNorm_claim
#print axioms QAlgLib.TRACEDIST.hermitian_claim
#print axioms QAlgLib.TRACEDIST.pureStates_claim
#print axioms QAlgLib.TRACEDIST.exists_unit
#print axioms QAlgLib.TRACEDIST.pureStates_hyps
#print axioms QAlgLib.TRACEDIST.hermitian_hyps
#print axioms QAlgLib.TRACEDIST.sqrt_posSemidef
#print axioms QAlgLib.TRACEDIST.traceDist_ketbra_self
#print axioms QAlgLib.TRACEDIST.traceDist_single
#print axioms QAlgLib.TRACEDIST.traceDist_zero_plus
