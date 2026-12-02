import QCertBench.ABHSP.Main
import QCertBench.ABHSP.Sanity

/-!
# ABHSP: axiom audit

Prints the axioms of the main theorem, of each of its fifteen claims, and of the checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard
rule 2).
-/

#print axioms QCertBench.ABHSP.statement
#print axioms QCertBench.ABHSP.theorem313
#print axioms QCertBench.ABHSP.lomontAlgorithm
#print axioms QCertBench.ABHSP.algorithmBound
#print axioms QCertBench.ABHSP.fourierSampling
#print axioms QCertBench.ABHSP.theoremD1
#print axioms QCertBench.ABHSP.lemmaD3
#print axioms QCertBench.ABHSP.lemmaD4
#print axioms QCertBench.ABHSP.system70
#print axioms QCertBench.ABHSP.smithSampling
#print axioms QCertBench.ABHSP.characterLaws
#print axioms QCertBench.ABHSP.tensorQFT
#print axioms QCertBench.ABHSP.theorem39
#print axioms QCertBench.ABHSP.theorem310
#print axioms QCertBench.ABHSP.theorem311
#print axioms QCertBench.ABHSP.shiftLaw
#print axioms QCertBench.ABHSP.Sanity.fourier_two
#print axioms QCertBench.ABHSP.Sanity.hypotheses_two
#print axioms QCertBench.ABHSP.Sanity.orth_bot_two
#print axioms QCertBench.ABHSP.Sanity.orth_top_two
#print axioms QCertBench.ABHSP.Sanity.generates_nontrivial
#print axioms QCertBench.ABHSP.Sanity.queries_two
#print axioms QCertBench.ABHSP.Sanity.sol_two
#print axioms QCertBench.ABHSP.Sanity.smith_hypotheses
