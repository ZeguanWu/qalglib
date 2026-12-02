import QCertBench.SZEGEDYDETECT.Main
import QCertBench.SZEGEDYDETECT.Sanity

/-!
# SZEGEDYDETECT: axiom audit

Prints the axioms the main theorem depends on, then those of its parts, the proof's main steps and
the sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.SZEGEDYDETECT.statement

#print axioms QCertBench.SZEGEDYDETECT.theorem2
#print axioms QCertBench.SZEGEDYDETECT.lemma1
#print axioms QCertBench.SZEGEDYDETECT.lemma2
#print axioms QCertBench.SZEGEDYDETECT.lemma3
#print axioms QCertBench.SZEGEDYDETECT.absorbingChain
#print axioms QCertBench.SZEGEDYDETECT.finalState
#print axioms QCertBench.SZEGEDYDETECT.walkSteps

#print axioms QCertBench.SZEGEDYDETECT.nu_LA
#print axioms QCertBench.SZEGEDYDETECT.nu_LB
#print axioms QCertBench.SZEGEDYDETECT.Pm_contract
#print axioms QCertBench.SZEGEDYDETECT.exists_y
#print axioms QCertBench.SZEGEDYDETECT.sum_amp_le
#print axioms QCertBench.SZEGEDYDETECT.runProb_eq
#print axioms QCertBench.SZEGEDYDETECT.diff_bound

#print axioms QCertBench.SZEGEDYDETECT.Sanity.symmetricHyps_iff
#print axioms QCertBench.SZEGEDYDETECT.Sanity.detectHyps_family
#print axioms QCertBench.SZEGEDYDETECT.Sanity.szegedyGap_of_detectHyps
#print axioms QCertBench.SZEGEDYDETECT.Sanity.detectHyps_of_szegedyGap
#print axioms QCertBench.SZEGEDYDETECT.Sanity.exists_walkBox
#print axioms QCertBench.SZEGEDYDETECT.Sanity.twoState_marked
#print axioms QCertBench.SZEGEDYDETECT.Sanity.twoState_empty
#print axioms QCertBench.SZEGEDYDETECT.Sanity.perturbedWalk_differs
