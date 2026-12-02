import QCertBench.DLBMINEXACT.Algorithm

/-!
# DLBMINEXACT: the main theorem

`QCertBench.DLBMINEXACT.statement : Statement`: QDLBM24 (arXiv:2412.15977v1) §3.1. Theorem 3.1 and the
steps of Lemma 3.2 are in `Core.lean`; Theorem 3.3 (corrected count, repaired invariant) in
`Algorithm.lean`.
-/

namespace QCertBench.DLBMINEXACT

/-- **QDLBM24 Theorem 3.1, the steps of Lemma 3.2, and Theorem 3.3 (corrected).** -/
theorem statement : Statement :=
  ⟨thm31, lemma32Steps, thm33⟩

end QCertBench.DLBMINEXACT
