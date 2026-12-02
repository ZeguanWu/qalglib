import QCertBench.BSSDP.Dual
import QCertBench.BSSDP.Time

/-!
# BSSDP: the main theorem given the flagged Golden–Thompson inequality

`QCertBench.BSSDP.statement : GoldenThompson → Statement`: BS16 Theorem 4's dual branch, assuming the run does
not fail (`theorem4Dual`), and its running time as the count supports it (`theorem4Time`). The dual branch uses
BS16 Lemma 7 (item MMW's `bs_lemma7`), proved there given the Golden–Thompson inequality
(`QCertBench.FLAGGED.GoldenThompson`, flag "proof not found yet", owner decision 2026-11-12,
`items/FLAGGED_RESULTS.md`): it is an explicit hypothesis, never an axiom. The running time needs no hypothesis.
-/

namespace QCertBench.BSSDP

open QCertBench.FLAGGED

universe u v

/-- **The main theorem of item BSSDP, given Golden–Thompson**: `Statement`. -/
theorem statement : GoldenThompson.{u} → Statement.{u, v} := fun hGT =>
  ⟨theorem4Dual hGT, theorem4Time⟩

end QCertBench.BSSDP
