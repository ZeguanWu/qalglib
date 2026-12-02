import QCertBench.LCHS.Theorem1

/-!
# LCHS: main theorem

`statement` is the theorem of item `LCHS` (`Statement.lean`): ALL23 Theorem 1 with its
decomposition, Eq. (4) with `b = 0`, and Lemmas 4–5. The proof is in `Bounds`, `Analytic`,
`Contour` and `Theorem1`.
-/

namespace QCertBench.LCHS

theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨decomposition, shift, lemma4, lemma5, theorem1⟩

end QCertBench.LCHS
