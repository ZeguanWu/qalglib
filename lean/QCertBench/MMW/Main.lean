import QCertBench.MMW.Iterate
import QCertBench.MMW.Chord
import QCertBench.MMW.Failure

/-!
# MMW: the main theorem

`QCertBench.MMW.statement : Statement`, from `Iterate` (the MMW iterates are density matrices),
`Chord` (Kale07 Corollary 2, both sign cases) and `Failure` (Kale07 Lemma 3 = AK16 Lemma 4.2 =
AGGW17 Lemma 3, by a direct certificate instead of the thesis's LP duality).
-/

namespace QCertBench.MMW

universe u v

/-- **The main theorem.** -/
theorem statement : Statement.{u, v} :=
  ⟨iterateDensity, expBounds, primalFromFailure⟩

end QCertBench.MMW
