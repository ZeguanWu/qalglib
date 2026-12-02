import QCertBench.EWUNBOUNDED.Main
import QCertBench.EWUNBOUNDED.Sanity

/-!
# EWUNBOUNDED: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.EWUNBOUNDED.statement
#print axioms QCertBench.EWUNBOUNDED.statement_of_widths
#print axioms QCertBench.EWUNBOUNDED.clusterBound
#print axioms QCertBench.EWUNBOUNDED.gridWidth_of
#print axioms QCertBench.EWUNBOUNDED.theorem5_of
#print axioms QCertBench.EWUNBOUNDED.notUniversal_of
#print axioms QCertBench.EWUNBOUNDED.boundedRankWidth_of
#print axioms QCertBench.EWUNBOUNDED.Sanity.card_sq
#print axioms QCertBench.EWUNBOUNDED.Sanity.clusterSq_hyps
#print axioms QCertBench.EWUNBOUNDED.Sanity.universal_hyps
#print axioms QCertBench.EWUNBOUNDED.Sanity.boundedRW_hyps
#print axioms QCertBench.EWUNBOUNDED.Sanity.bounded_hyps
