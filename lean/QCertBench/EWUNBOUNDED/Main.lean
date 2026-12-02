import QCertBench.EWUNBOUNDED.Proofs
import QCertBench.EWRANKWIDTH.Main

/-!
# EWUNBOUNDED: the main theorem

`statement_of_widths` proves the frozen `Statement` (`Statement.lean`) from item EWRANKWIDTH's `Widths`
(`E_wd(|G⟩) = χ_wd(|G⟩) = rwd(G)`); `ClusterBound` does not use it. `statement` applies it to item EWRANKWIDTH's
theorem, so it proves `Statement` with no hypothesis.
-/

namespace QCertBench.EWUNBOUNDED

/-- **The statement of item `EWUNBOUNDED`**, from item EWRANKWIDTH's `Widths`. -/
theorem statement_of_widths (hW : EWRANKWIDTH.Widths) : Statement :=
  ⟨clusterBound, gridWidth_of hW, theorem5_of hW, notUniversal_of hW, boundedRankWidth_of hW⟩

/-- **The statement of item `EWUNBOUNDED`**, proved with no hypothesis. -/
theorem statement : Statement :=
  statement_of_widths EWRANKWIDTH.statement.2.2

end QCertBench.EWUNBOUNDED
