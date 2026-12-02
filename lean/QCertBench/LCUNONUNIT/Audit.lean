import QCertBench.LCUNONUNIT.Main
import QCertBench.LCUNONUNIT.Sanity

/-!
# LCUNONUNIT: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.LCUNONUNIT.statement
#print axioms QCertBench.LCUNONUNIT.lemma6_proof
#print axioms QCertBench.LCUNONUNIT.eq10_proof
#print axioms QCertBench.LCUNONUNIT.flagLaw_proof
#print axioms QCertBench.LCUNONUNIT.lemma7_proof
#print axioms QCertBench.LCUNONUNIT.run_claims
#print axioms QCertBench.LCUNONUNIT.exact_attempt
#print axioms QCertBench.LCUNONUNIT.attempt_decomp
#print axioms QCertBench.LCUNONUNIT.Sanity.isBlockOf_one
#print axioms QCertBench.LCUNONUNIT.Sanity.isBlockOf_hadamard
#print axioms QCertBench.LCUNONUNIT.Sanity.hyps_hold
#print axioms QCertBench.LCUNONUNIT.Sanity.exists_run
