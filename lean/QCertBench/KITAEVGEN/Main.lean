import QCertBench.KITAEVGEN.Chain
import QCertBench.KITAEVGEN.Rounds
import QCertBench.KITAEVGEN.Counts

/-!
# KITAEVGEN: the statement, proved

`statement : Statement` for item `KITAEVGEN` (`items/KITAEVGEN/ITEM.md`, block `kitaevmbqc`, every
`N ≥ 2` and `M ≥ 1`): the `M`-step pattern on the glued graph realizes `U_Σ U_g^M` with nonzero outputs
(`chain`), it is adaptive (`adaptive`), and the counts (`counts`).
-/

namespace QCertBench.KITAEVGEN

/-- **The statement of item `KITAEVGEN`.** -/
theorem statement : Statement :=
  ⟨chain, adaptive, counts⟩

end QCertBench.KITAEVGEN
