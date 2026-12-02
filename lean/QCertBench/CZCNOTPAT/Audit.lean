import QCertBench.CZCNOTPAT.Main
import QCertBench.CZCNOTPAT.Sanity

/-!
# CZCNOTPAT: axiom audit

Prints the axioms of the main theorem, of its five claims, of the branch-map lemmas, of the lemmas
for later items, and of the checks in `Sanity.lean`. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.CZCNOTPAT.statement
#print axioms QCertBench.CZCNOTPAT.cz
#print axioms QCertBench.CZCNOTPAT.wire
#print axioms QCertBench.CZCNOTPAT.phase
#print axioms QCertBench.CZCNOTPAT.rotation
#print axioms QCertBench.CZCNOTPAT.cnot
#print axioms QCertBench.CZCNOTPAT.branchMat_cz
#print axioms QCertBench.CZCNOTPAT.branchMat_cnot
#print axioms QCertBench.CZCNOTPAT.branchMat_chain3
#print axioms QCertBench.CZCNOTPAT.branchMat_rotation
#print axioms QCertBench.CZCNOTPAT.branchMat_eq
#print axioms QCertBench.CZCNOTPAT.czPattern_upToPhase
#print axioms QCertBench.CZCNOTPAT.wirePattern_upToPhase
#print axioms QCertBench.CZCNOTPAT.phasePattern_upToPhase
#print axioms QCertBench.CZCNOTPAT.rotationPattern_upToPhase
#print axioms QCertBench.CZCNOTPAT.cnotPattern_upToPhase
#print axioms QCertBench.CZCNOTPAT.Sanity.eq_ofPrinted
#print axioms QCertBench.CZCNOTPAT.Sanity.valid
#print axioms QCertBench.CZCNOTPAT.Sanity.phasePattern_zero
#print axioms QCertBench.CZCNOTPAT.Sanity.cnot_eq_hzh
#print axioms QCertBench.CZCNOTPAT.Sanity.czMat_mul_self
#print axioms QCertBench.CZCNOTPAT.Sanity.rotMat_facts
