import QAlgLib.SZEGEDYDETECT.Main
import QAlgLib.SZEGEDYDETECT.Sanity

/-!
# SZEGEDYDETECT: axiom audit

Prints the axioms the main theorem depends on, then those of its parts, the proof's main steps and
the sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.SZEGEDYDETECT.statement

#print axioms QAlgLib.SZEGEDYDETECT.theorem2
#print axioms QAlgLib.SZEGEDYDETECT.lemma1
#print axioms QAlgLib.SZEGEDYDETECT.lemma2
#print axioms QAlgLib.SZEGEDYDETECT.lemma3
#print axioms QAlgLib.SZEGEDYDETECT.absorbingChain
#print axioms QAlgLib.SZEGEDYDETECT.finalState
#print axioms QAlgLib.SZEGEDYDETECT.walkSteps

#print axioms QAlgLib.SZEGEDYDETECT.nu_LA
#print axioms QAlgLib.SZEGEDYDETECT.nu_LB
#print axioms QAlgLib.SZEGEDYDETECT.Pm_contract
#print axioms QAlgLib.SZEGEDYDETECT.exists_y
#print axioms QAlgLib.SZEGEDYDETECT.sum_amp_le
#print axioms QAlgLib.SZEGEDYDETECT.runProb_eq
#print axioms QAlgLib.SZEGEDYDETECT.diff_bound

#print axioms QAlgLib.SZEGEDYDETECT.Sanity.symmetricHyps_iff
#print axioms QAlgLib.SZEGEDYDETECT.Sanity.detectHyps_family
#print axioms QAlgLib.SZEGEDYDETECT.Sanity.szegedyGap_of_detectHyps
#print axioms QAlgLib.SZEGEDYDETECT.Sanity.detectHyps_of_szegedyGap
#print axioms QAlgLib.SZEGEDYDETECT.Sanity.exists_walkBox
#print axioms QAlgLib.SZEGEDYDETECT.Sanity.twoState_marked
#print axioms QAlgLib.SZEGEDYDETECT.Sanity.twoState_empty
#print axioms QAlgLib.SZEGEDYDETECT.Sanity.perturbedWalk_differs
