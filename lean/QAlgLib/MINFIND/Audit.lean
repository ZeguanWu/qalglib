import QAlgLib.MINFIND.Main
import QAlgLib.MINFIND.Sanity

/-!
# MINFIND: axiom audit

Each main theorem and each Sanity result must depend only on `propext`, `Classical.choice` and
`Quot.sound` (AGENTS.md §2 rule 2).
-/

#print axioms QAlgLib.MINFIND.statement
#print axioms QAlgLib.MINFIND.searchFacts_proof
#print axioms QAlgLib.MINFIND.lemma1_proof
#print axioms QAlgLib.MINFIND.lemma2_proof
#print axioms QAlgLib.MINFIND.afterCutoff_proof
#print axioms QAlgLib.MINFIND.theorem1_proof
#print axioms QAlgLib.MINFIND.Sanity.exists_run
#print axioms QAlgLib.MINFIND.Sanity.hyps_hold
#print axioms QAlgLib.MINFIND.Sanity.never_returns_one
#print axioms QAlgLib.MINFIND.Sanity.printed_theorem1_false_one
#print axioms QAlgLib.MINFIND.Sanity.lemma1_max
#print axioms QAlgLib.MINFIND.Sanity.lemma1_recursion
#print axioms QAlgLib.MINFIND.Sanity.cutoff_four
#print axioms QAlgLib.MINFIND.Sanity.searchBound_le
#print axioms QAlgLib.MINFIND.Sanity.bbht_printed_sum
#print axioms QAlgLib.MINFIND.Sanity.bbht_reach_sum
