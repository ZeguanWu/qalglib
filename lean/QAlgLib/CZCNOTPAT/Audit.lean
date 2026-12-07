import QAlgLib.CZCNOTPAT.Main
import QAlgLib.CZCNOTPAT.Sanity

/-!
# CZCNOTPAT: axiom audit

Prints the axioms of the main theorem, of its five claims, of the branch-map lemmas, of the lemmas
for later items, and of the checks in `Sanity.lean`. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CZCNOTPAT.statement
#print axioms QAlgLib.CZCNOTPAT.cz
#print axioms QAlgLib.CZCNOTPAT.wire
#print axioms QAlgLib.CZCNOTPAT.phase
#print axioms QAlgLib.CZCNOTPAT.rotation
#print axioms QAlgLib.CZCNOTPAT.cnot
#print axioms QAlgLib.CZCNOTPAT.branchMat_cz
#print axioms QAlgLib.CZCNOTPAT.branchMat_cnot
#print axioms QAlgLib.CZCNOTPAT.branchMat_chain3
#print axioms QAlgLib.CZCNOTPAT.branchMat_rotation
#print axioms QAlgLib.CZCNOTPAT.branchMat_eq
#print axioms QAlgLib.CZCNOTPAT.czPattern_upToPhase
#print axioms QAlgLib.CZCNOTPAT.wirePattern_upToPhase
#print axioms QAlgLib.CZCNOTPAT.phasePattern_upToPhase
#print axioms QAlgLib.CZCNOTPAT.rotationPattern_upToPhase
#print axioms QAlgLib.CZCNOTPAT.cnotPattern_upToPhase
#print axioms QAlgLib.CZCNOTPAT.Sanity.eq_ofPrinted
#print axioms QAlgLib.CZCNOTPAT.Sanity.valid
#print axioms QAlgLib.CZCNOTPAT.Sanity.phasePattern_zero
#print axioms QAlgLib.CZCNOTPAT.Sanity.cnot_eq_hzh
#print axioms QAlgLib.CZCNOTPAT.Sanity.czMat_mul_self
#print axioms QAlgLib.CZCNOTPAT.Sanity.rotMat_facts
