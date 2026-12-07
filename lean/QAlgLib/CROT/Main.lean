import QAlgLib.CROT.Inversion

/-!
# CROT: main theorem

`statement` is the theorem of item `CROT`: the conjunction of the claims of
`QAlgLib.CROT.Statement`, proved in `QAlgLib.CROT.Rotation` (`RyConvention`,
`MultiplexedRotation`, `ControlledRotation`) and `QAlgLib.CROT.Inversion`
(`ComputedRotation` with `K = 6`, `AmplitudeRotation`, `EigenvalueInversion`).
-/

namespace QAlgLib.CROT

theorem statement : Statement :=
  ⟨ry_convention, multiplexed_rotation, controlled_rotation, computed_rotation,
    amplitude_rotation, eigenvalue_inversion⟩

end QAlgLib.CROT
