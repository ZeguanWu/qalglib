import QAlgLib.ONEBITTELE.ZLC

/-!
# ONEBITTELE: main theorem

`statement` is the theorem of item `ONEBITTELE`: the conjunction of the claims of
`QAlgLib.ONEBITTELE.Statement`, proved in `QAlgLib.ONEBITTELE.Nielsen` (`CZAction`,
`ZRotation`, Nielsen's Eqs. (11)–(12)) and `QAlgLib.ONEBITTELE.ZLC` (Zhou–Leung–Chuang's Facts
1–3, the disentangled state, Eqs. (5) and (7)).
-/

namespace QAlgLib.ONEBITTELE

theorem statement : Statement :=
  ⟨cz_action, z_rotation, nielsen11_claim, nielsen12_claim, fact1, fact2, fact3, disentangled,
    z_teleport, x_teleport⟩

end QAlgLib.ONEBITTELE
