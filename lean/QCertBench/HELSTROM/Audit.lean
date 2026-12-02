import QCertBench.HELSTROM.Main
import QCertBench.HELSTROM.Sanity

/-!
# HELSTROM: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.HELSTROM.statement
#print axioms QCertBench.HELSTROM.probabilities_claim
#print axioms QCertBench.HELSTROM.holevoHelstrom_claim
#print axioms QCertBench.HELSTROM.equalPriors_claim
#print axioms QCertBench.HELSTROM.tensorPowers_claim
#print axioms QCertBench.HELSTROM.nCopies_claim
#print axioms QCertBench.HELSTROM.norm_sum_smul_le
#print axioms QCertBench.HELSTROM.norm_hsInner_le
#print axioms QCertBench.HELSTROM.traceNorm_real_smul
#print axioms QCertBench.HELSTROM.hyps
#print axioms QCertBench.HELSTROM.nCopies_hyps
#print axioms QCertBench.HELSTROM.successProb_const
#print axioms QCertBench.HELSTROM.IsMeasurement.coarse
#print axioms QCertBench.HELSTROM.outcomeProb_coarse
#print axioms QCertBench.HELSTROM.isProjective_embed_proj
#print axioms QCertBench.HELSTROM.outcomeProb_embed_proj
#print axioms QCertBench.HELSTROM.value_self
#print axioms QCertBench.HELSTROM.perfect_single
#print axioms QCertBench.HELSTROM.tensorPower_one_apply
