import QCertBench.RANKWIDTH.Width

/-!
# RANKWIDTH: the main theorem

`QCertBench.RANKWIDTH.statement : Statement`, from `CutRank` (VDVB07 Eq. (6) entry by entry, `rank Γ(B, A) =
rank Γ(A, B)`, the cut-rank under graph isomorphisms) and `Width` (the minimum in Eq. (8) attained, fewer than two
vertices, rank-width under graph isomorphisms, the real-valued form of item ENTWIDTH's widths).
-/

namespace QCertBench.RANKWIDTH

/-- **The main theorem.** -/
theorem statement : Statement :=
  ⟨cutMatrix, cutRankSymm, cutRankRelabel, rankWidthRelabel, rankWidthMin, rankWidthSmall, rankWidthReal⟩

end QCertBench.RANKWIDTH
