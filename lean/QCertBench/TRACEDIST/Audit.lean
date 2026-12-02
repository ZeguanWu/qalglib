import QCertBench.TRACEDIST.Main
import QCertBench.TRACEDIST.Sanity

/-!
# TRACEDIST: axiom audit

Prints the axioms of the main theorem and of its three parts, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.TRACEDIST.statement
#print axioms QCertBench.TRACEDIST.traceNorm_claim
#print axioms QCertBench.TRACEDIST.hermitian_claim
#print axioms QCertBench.TRACEDIST.pureStates_claim
#print axioms QCertBench.TRACEDIST.exists_unit
#print axioms QCertBench.TRACEDIST.pureStates_hyps
#print axioms QCertBench.TRACEDIST.hermitian_hyps
#print axioms QCertBench.TRACEDIST.sqrt_posSemidef
#print axioms QCertBench.TRACEDIST.traceDist_ketbra_self
#print axioms QCertBench.TRACEDIST.traceDist_single
#print axioms QCertBench.TRACEDIST.traceDist_zero_plus
