import QAlgLib.GKWCOUNT.TheoremA2

/-!
# GKWCOUNT, part 2: the main theorem

`statement2 : Statement2` (`Statement2.lean`, frozen): GKW24 (arXiv:2411.04790v3) Fact A.3 (`factA3`,
`FactA3.lean`), Lemma A.4 (`lemmaA4`, `LemmaA4.lean`), Theorem A.2 and Lemma 4.8 (`theoremA2`,
`lemma48`, `TheoremA2.lean`).
-/

namespace QAlgLib.GKWCOUNT

/-- **The main theorem of part 2** of item `GKWCOUNT`: GKW24 Fact A.3 (p. 33, by its printed proof),
Lemma A.4 (p. 33, by the proof on p. 34), Theorem A.2 (p. 33, by the proof on pp. 35–36) and Lemma 4.8
(p. 25, from Theorem A.2 by the remark on p. 33). -/
theorem statement2 : Statement2 :=
  ⟨factA3, lemmaA4, theoremA2, lemma48⟩

end QAlgLib.GKWCOUNT
