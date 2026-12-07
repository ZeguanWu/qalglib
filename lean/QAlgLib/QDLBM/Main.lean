import QAlgLib.QDLBM.Algorithm

/-!
# QDLBM: the main theorem

`QAlgLib.QDLBM.statement : Statement`: QDLBM24 (arXiv:2412.15977v1) §3.2: Eq. (3), the sine identity,
Lemma 3.5, Proposition 3.4, and Theorem 3.8's classical outer loop for any solver outputs that meet
Proposition 3.4's accuracy.
-/

namespace QAlgLib.QDLBM

/-- **The main theorem of item QDLBM.** -/
theorem statement : Statement :=
  ⟨eq3, sinIdentity, lemma35, prop34, thm38Loop⟩

end QAlgLib.QDLBM
