import QAlgLib.WALKCHEB.Main
import QAlgLib.WALKCHEB.Sanity

/-!
# WALKCHEB: axiom audit

Prints the axioms of the main theorem, of its seven parts, of issue WALKCHEB-1, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.WALKCHEB.statement
#print axioms QAlgLib.WALKCHEB.normBound_proof
#print axioms QAlgLib.WALKCHEB.observe_proof
#print axioms QAlgLib.WALKCHEB.lemma15_proof
#print axioms QAlgLib.WALKCHEB.lemma16_proof
#print axioms QAlgLib.WALKCHEB.eq71_proof
#print axioms QAlgLib.WALKCHEB.eq72_proof
#print axioms QAlgLib.WALKCHEB.blockForm_proof
#print axioms QAlgLib.WALKCHEB.negativeDiagonal
#print axioms QAlgLib.WALKCHEB.hypotheses_hold
#print axioms QAlgLib.WALKCHEB.value_only_fails
#print axioms QAlgLib.WALKCHEB.ex_input
#print axioms QAlgLib.WALKCHEB.ex_isometry
#print axioms QAlgLib.WALKCHEB.ex_swap
#print axioms QAlgLib.WALKCHEB.lemma16_zero
#print axioms QAlgLib.WALKCHEB.lemma16_one
#print axioms QAlgLib.WALKCHEB.lemma16_two
