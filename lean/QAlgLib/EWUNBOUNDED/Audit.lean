import QAlgLib.EWUNBOUNDED.Main
import QAlgLib.EWUNBOUNDED.Sanity

/-!
# EWUNBOUNDED: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.EWUNBOUNDED.statement
#print axioms QAlgLib.EWUNBOUNDED.statement_of_widths
#print axioms QAlgLib.EWUNBOUNDED.clusterBound
#print axioms QAlgLib.EWUNBOUNDED.gridWidth_of
#print axioms QAlgLib.EWUNBOUNDED.theorem5_of
#print axioms QAlgLib.EWUNBOUNDED.notUniversal_of
#print axioms QAlgLib.EWUNBOUNDED.boundedRankWidth_of
#print axioms QAlgLib.EWUNBOUNDED.Sanity.card_sq
#print axioms QAlgLib.EWUNBOUNDED.Sanity.clusterSq_hyps
#print axioms QAlgLib.EWUNBOUNDED.Sanity.universal_hyps
#print axioms QAlgLib.EWUNBOUNDED.Sanity.boundedRW_hyps
#print axioms QAlgLib.EWUNBOUNDED.Sanity.bounded_hyps
