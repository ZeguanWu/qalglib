import QAlgLib.HELSTROM.Main
import QAlgLib.HELSTROM.Sanity

/-!
# HELSTROM: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.HELSTROM.statement
#print axioms QAlgLib.HELSTROM.probabilities_claim
#print axioms QAlgLib.HELSTROM.holevoHelstrom_claim
#print axioms QAlgLib.HELSTROM.equalPriors_claim
#print axioms QAlgLib.HELSTROM.tensorPowers_claim
#print axioms QAlgLib.HELSTROM.nCopies_claim
#print axioms QAlgLib.HELSTROM.norm_sum_smul_le
#print axioms QAlgLib.HELSTROM.norm_hsInner_le
#print axioms QAlgLib.HELSTROM.traceNorm_real_smul
#print axioms QAlgLib.HELSTROM.hyps
#print axioms QAlgLib.HELSTROM.nCopies_hyps
#print axioms QAlgLib.HELSTROM.successProb_const
#print axioms QAlgLib.HELSTROM.IsMeasurement.coarse
#print axioms QAlgLib.HELSTROM.outcomeProb_coarse
#print axioms QAlgLib.HELSTROM.isProjective_embed_proj
#print axioms QAlgLib.HELSTROM.outcomeProb_embed_proj
#print axioms QAlgLib.HELSTROM.value_self
#print axioms QAlgLib.HELSTROM.perfect_single
#print axioms QAlgLib.HELSTROM.tensorPower_one_apply
