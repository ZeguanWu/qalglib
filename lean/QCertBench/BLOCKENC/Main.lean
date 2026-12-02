import QCertBench.BLOCKENC.Basic

/-!
# BLOCKENC: main theorem

`statement : Statement`: GSLW (arXiv:1806.01838v1) p. 41, the norm bound `‖A‖ ≤ α + ε` for an
`(α, a, ε)`-block-encoding (`normBound`), and Definition 44, the trivial block-encoding
(`trivial`). Both are proved in `QCertBench.BLOCKENC.Basic`.
-/

namespace QCertBench.BLOCKENC

/-- The statement of item `BLOCKENC`. -/
theorem statement : Statement :=
  ⟨normBound, trivial⟩

end QCertBench.BLOCKENC
