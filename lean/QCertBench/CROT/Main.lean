import QCertBench.CROT.Inversion

/-!
# CROT: main theorem

`statement` is the theorem of item `CROT`: the conjunction of the claims of
`QCertBench.CROT.Statement`, proved in `QCertBench.CROT.Rotation` (`RyConvention`,
`MultiplexedRotation`, `ControlledRotation`) and `QCertBench.CROT.Inversion`
(`ComputedRotation` with `K = 6`, `AmplitudeRotation`, `EigenvalueInversion`).
-/

namespace QCertBench.CROT

theorem statement : Statement :=
  ⟨ry_convention, multiplexed_rotation, controlled_rotation, computed_rotation,
    amplitude_rotation, eigenvalue_inversion⟩

end QCertBench.CROT
