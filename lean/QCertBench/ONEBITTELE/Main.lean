import QCertBench.ONEBITTELE.ZLC

/-!
# ONEBITTELE: main theorem

`statement` is the theorem of item `ONEBITTELE`: the conjunction of the claims of
`QCertBench.ONEBITTELE.Statement`, proved in `QCertBench.ONEBITTELE.Nielsen` (`CZAction`,
`ZRotation`, Nielsen's Eqs. (11)–(12)) and `QCertBench.ONEBITTELE.ZLC` (Zhou–Leung–Chuang's Facts
1–3, the disentangled state, Eqs. (5) and (7)).
-/

namespace QCertBench.ONEBITTELE

theorem statement : Statement :=
  ⟨cz_action, z_rotation, nielsen11_claim, nielsen12_claim, fact1, fact2, fact3, disentangled,
    z_teleport, x_teleport⟩

end QCertBench.ONEBITTELE
