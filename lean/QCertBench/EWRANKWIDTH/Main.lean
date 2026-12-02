import QCertBench.EWRANKWIDTH.Proof

/-!
# EWRANKWIDTH: the main theorem

`QCertBench.EWRANKWIDTH.statement : Statement`, from `Proof`: Eq. (7) per bipartition (item SCHMIDTGRAPH's
`SchmidtRank`, and the flat spectrum (45) from its `FlatSpectrum` and `StabilizerRank`), and the widths (item
RANKWIDTH's `RankWidthReal`).
-/

namespace QCertBench.EWRANKWIDTH

/-- **The main theorem.** -/
theorem statement : Statement :=
  ⟨eq7, eq45, widths⟩

end QCertBench.EWRANKWIDTH
