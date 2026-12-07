import QAlgLib.LCUNONUNIT.Main
import QAlgLib.LCUNONUNIT.Sanity

/-!
# LCUNONUNIT: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.LCUNONUNIT.statement
#print axioms QAlgLib.LCUNONUNIT.lemma6_proof
#print axioms QAlgLib.LCUNONUNIT.eq10_proof
#print axioms QAlgLib.LCUNONUNIT.flagLaw_proof
#print axioms QAlgLib.LCUNONUNIT.lemma7_proof
#print axioms QAlgLib.LCUNONUNIT.run_claims
#print axioms QAlgLib.LCUNONUNIT.exact_attempt
#print axioms QAlgLib.LCUNONUNIT.attempt_decomp
#print axioms QAlgLib.LCUNONUNIT.Sanity.isBlockOf_one
#print axioms QAlgLib.LCUNONUNIT.Sanity.isBlockOf_hadamard
#print axioms QAlgLib.LCUNONUNIT.Sanity.hyps_hold
#print axioms QAlgLib.LCUNONUNIT.Sanity.exists_run
