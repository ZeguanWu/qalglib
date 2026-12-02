import QCertBench.WALKCHEB.Main
import QCertBench.WALKCHEB.Sanity

/-!
# WALKCHEB: axiom audit

Prints the axioms of the main theorem, of its seven parts, of issue WALKCHEB-1, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.WALKCHEB.statement
#print axioms QCertBench.WALKCHEB.normBound_proof
#print axioms QCertBench.WALKCHEB.observe_proof
#print axioms QCertBench.WALKCHEB.lemma15_proof
#print axioms QCertBench.WALKCHEB.lemma16_proof
#print axioms QCertBench.WALKCHEB.eq71_proof
#print axioms QCertBench.WALKCHEB.eq72_proof
#print axioms QCertBench.WALKCHEB.blockForm_proof
#print axioms QCertBench.WALKCHEB.negativeDiagonal
#print axioms QCertBench.WALKCHEB.hypotheses_hold
#print axioms QCertBench.WALKCHEB.value_only_fails
#print axioms QCertBench.WALKCHEB.ex_input
#print axioms QCertBench.WALKCHEB.ex_isometry
#print axioms QCertBench.WALKCHEB.ex_swap
#print axioms QCertBench.WALKCHEB.lemma16_zero
#print axioms QCertBench.WALKCHEB.lemma16_one
#print axioms QCertBench.WALKCHEB.lemma16_two
