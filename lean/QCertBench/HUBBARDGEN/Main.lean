import QCertBench.HUBBARDGEN.Chain
import QCertBench.HUBBARDGEN.Phase
import QCertBench.HUBBARDGEN.Rounds
import QCertBench.HUBBARDGEN.Counts
import QCertBench.HUBBARDMBQC.Main
import QCertBench.HUBBARDEND.Main

/-!
# HUBBARDGEN: the statement, proved from the panels and (S57)

`statement_of`: the statement of item `HUBBARDGEN` (`items/HUBBARDGEN/ITEM.md`, block `hubbardmbqc`, every
`N ≥ 2` and `M ≥ 1`) from the claims `PanelV` (item HUBBARDMBQC, Fig. S5(a)), `PanelW` and `TrotterStep`
(item HUBBARDEND, Fig. S5(b) and (S57)), which those items prove: the `M`-step pattern on the glued graph
realizes `U_Σ U_g^M` with nonzero outputs (`chain_of`), Eq. (6) is the exact Trotter step up to the phase
`e^{−iτNU/4}` (`globalPhase`), so the pattern realizes the exact step too (`chainExact_of`), it is adaptive
(`adaptive`), and the counts (`counts`). `statement` instantiates it with those items' theorems.
-/

namespace QCertBench.HUBBARDGEN

/-- **The statement of item `HUBBARDGEN`**, from the claims of items HUBBARDMBQC and HUBBARDEND. -/
theorem statement_of (hV : HUBBARDMBQC.PanelV) (hW : HUBBARDEND.PanelW) (hT : HUBBARDEND.TrotterStep) :
    Statement :=
  ⟨chain_of hV hW hT, globalPhase, chainExact_of (chain_of hV hW hT), adaptive, counts⟩

/-- **The statement of item `HUBBARDGEN`**, with the claims proved by items HUBBARDMBQC (`panelV`) and
HUBBARDEND (`panelW`, `trotterStep`). -/
theorem statement : Statement :=
  statement_of HUBBARDMBQC.panelV HUBBARDEND.panelW HUBBARDEND.trotterStep

end QCertBench.HUBBARDGEN
