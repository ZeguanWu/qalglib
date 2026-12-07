import QAlgLib.ABHSP.Main
import QAlgLib.ABHSP.Sanity

/-!
# ABHSP: axiom audit

Prints the axioms of the main theorem, of each of its fifteen claims, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QAlgLib.ABHSP.statement
#print axioms QAlgLib.ABHSP.theorem313
#print axioms QAlgLib.ABHSP.lomontAlgorithm
#print axioms QAlgLib.ABHSP.algorithmBound
#print axioms QAlgLib.ABHSP.fourierSampling
#print axioms QAlgLib.ABHSP.theoremD1
#print axioms QAlgLib.ABHSP.lemmaD3
#print axioms QAlgLib.ABHSP.lemmaD4
#print axioms QAlgLib.ABHSP.system70
#print axioms QAlgLib.ABHSP.smithSampling
#print axioms QAlgLib.ABHSP.characterLaws
#print axioms QAlgLib.ABHSP.tensorQFT
#print axioms QAlgLib.ABHSP.theorem39
#print axioms QAlgLib.ABHSP.theorem310
#print axioms QAlgLib.ABHSP.theorem311
#print axioms QAlgLib.ABHSP.shiftLaw
#print axioms QAlgLib.ABHSP.Sanity.fourier_two
#print axioms QAlgLib.ABHSP.Sanity.hypotheses_two
#print axioms QAlgLib.ABHSP.Sanity.orth_bot_two
#print axioms QAlgLib.ABHSP.Sanity.orth_top_two
#print axioms QAlgLib.ABHSP.Sanity.generates_nontrivial
#print axioms QAlgLib.ABHSP.Sanity.queries_two
#print axioms QAlgLib.ABHSP.Sanity.sol_two
#print axioms QAlgLib.ABHSP.Sanity.smith_hypotheses
