import QCertBench.AGGWTOMO.Main
import QCertBench.AGGWTOMO.Sanity

/-!
# AGGWTOMO: axiom audit

Prints the axioms of the main theorem, of each claim, and of the checks in `Sanity.lean`. Each must
list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.AGGWTOMO.statement
#print axioms QCertBench.AGGWTOMO.lemma6
#print axioms QCertBench.AGGWTOMO.lemma3
#print axioms QCertBench.AGGWTOMO.phaseRemark
#print axioms QCertBench.AGGWTOMO.lemma5
#print axioms QCertBench.AGGWTOMO.footnote3
#print axioms QCertBench.AGGWTOMO.cor9GradBound
#print axioms QCertBench.AGGWTOMO.cor9Closeness
#print axioms QCertBench.AGGWTOMO.corollary9
#print axioms QCertBench.AGGWTOMO.proposition22
#print axioms QCertBench.AGGWTOMO.theorem23
#print axioms QCertBench.AGGWTOMO.one_hyps
#print axioms QCertBench.AGGWTOMO.d_one
#print axioms QCertBench.AGGWTOMO.basis_hyps
#print axioms QCertBench.AGGWTOMO.trivial_eps
#print axioms QCertBench.AGGWTOMO.zero_estimate_fails
#print axioms QCertBench.AGGWTOMO.cor9_hyps
#print axioms QCertBench.AGGWTOMO.cor9_event_nonempty
#print axioms QCertBench.AGGWTOMO.lemma3_same_prep
#print axioms QCertBench.AGGWTOMO.ranges
