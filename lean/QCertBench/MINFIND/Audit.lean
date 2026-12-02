import QCertBench.MINFIND.Main
import QCertBench.MINFIND.Sanity

/-!
# MINFIND: axiom audit

Each main theorem and each Sanity result must depend only on `propext`, `Classical.choice` and
`Quot.sound` (AGENTS.md §2 rule 2).
-/

#print axioms QCertBench.MINFIND.statement
#print axioms QCertBench.MINFIND.searchFacts_proof
#print axioms QCertBench.MINFIND.lemma1_proof
#print axioms QCertBench.MINFIND.lemma2_proof
#print axioms QCertBench.MINFIND.afterCutoff_proof
#print axioms QCertBench.MINFIND.theorem1_proof
#print axioms QCertBench.MINFIND.Sanity.exists_run
#print axioms QCertBench.MINFIND.Sanity.hyps_hold
#print axioms QCertBench.MINFIND.Sanity.never_returns_one
#print axioms QCertBench.MINFIND.Sanity.printed_theorem1_false_one
#print axioms QCertBench.MINFIND.Sanity.lemma1_max
#print axioms QCertBench.MINFIND.Sanity.lemma1_recursion
#print axioms QCertBench.MINFIND.Sanity.cutoff_four
#print axioms QCertBench.MINFIND.Sanity.searchBound_le
#print axioms QCertBench.MINFIND.Sanity.bbht_printed_sum
#print axioms QCertBench.MINFIND.Sanity.bbht_reach_sum
