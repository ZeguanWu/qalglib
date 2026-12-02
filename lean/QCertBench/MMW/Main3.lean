import QCertBench.MMW.Runs
import QCertBench.MMW.Statement3

/-!
# MMW: the main theorem given the flagged Golden–Thompson inequality (the target)

`QCertBench.MMW.statement3 : GoldenThompson → Statement3`: Kale07 Theorem 10 and Corollary 3, BS16 Lemma 7
and BS16 Theorem 8 (`ITEM.md`, R17). The Golden–Thompson inequality (`QCertBench.FLAGGED.GoldenThompson`,
flag "proof not found yet", owner decision 2026-11-12) is an explicit hypothesis, never an axiom.

`Main2.statement2`, which also covers AGGW17 Theorems 2 and 5, is a recorded derivation outside the target
(those results are quoted without proof; AGENTS.md §2 rule 5; issue SDP-3(f)).
-/

namespace QCertBench.MMW

open QCertBench.FLAGGED

universe u v

/-- **The main theorem given Golden–Thompson**: `Statement3`. -/
theorem statement3 : GoldenThompson.{u} → Statement3.{u, v} := fun hGT =>
  ⟨kaleTheorem10 hGT, kaleCorollary3 hGT, bsLemma7 hGT, bsTheorem8 hGT⟩

end QCertBench.MMW
