import QAlgLib.GKWCOUNT.LemmaA5

/-!
# GKWCOUNT, part 1: the main theorem

`statement : Statement` (`Statement.lean`, frozen): GKW24 (arXiv:2411.04790v3) Fact A.6 without its claim on
`C₁` (`factA6`, `FactA6.lean`) and Lemma A.5 (`lemmaA5`, `LemmaA5.lean`).
-/

namespace QAlgLib.GKWCOUNT

/-- **The main theorem of part 1** of item `GKWCOUNT`: GKW24 Fact A.6 for `C₀` (p. 37, by the proof cited from
BCHK20) and Lemma A.5 (p. 35, by the proof of §A.1, pp. 36–37). -/
theorem statement : Statement :=
  ⟨factA6, lemmaA5⟩

end QAlgLib.GKWCOUNT
