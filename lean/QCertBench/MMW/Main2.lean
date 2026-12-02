import QCertBench.MMW.Runs

/-!
# MMW: the second main theorem, given the flagged Golden–Thompson inequality

`QCertBench.MMW.statement2 : GoldenThompson → Statement2`. The Golden–Thompson inequality
(`QCertBench.FLAGGED.GoldenThompson`, flag "proof not found yet", owner decision 2026-11-12) is an
explicit hypothesis, never an axiom. The claims come from `Regret` (Kale07 Theorem 10 and Corollary 3,
BS16 Lemma 7, AGGW17 Theorem 2, through one core lemma) and `Runs` (BS16 Theorem 8, AGGW17 Theorem 5).
-/

namespace QCertBench.MMW

open QCertBench.FLAGGED

universe u v

/-- **The second main theorem**: `Statement2`, given Golden–Thompson. -/
theorem statement2 : GoldenThompson.{u} → Statement2.{u, v} := fun hGT =>
  ⟨kaleTheorem10 hGT, kaleCorollary3 hGT, bsLemma7 hGT, aggwTheorem2 hGT, bsTheorem8 hGT,
    aggwTheorem5 hGT⟩

end QCertBench.MMW
