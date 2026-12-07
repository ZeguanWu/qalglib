import QAlgLib.UNCOMPUTE.Copy
import QAlgLib.UNCOMPUTE.Controlled
import QAlgLib.UNCOMPUTE.Bennett

/-!
# UNCOMPUTE: main theorem

`statement` is the theorem of item `UNCOMPUTE`: the conjunction of the claims of
`QAlgLib.UNCOMPUTE.Statement`, proved in `QAlgLib.UNCOMPUTE.Copy` (`UncomputeCopy`,
`UncomputeError`), `QAlgLib.UNCOMPUTE.Controlled` (`UncomputeControlled`) and
`QAlgLib.UNCOMPUTE.Bennett` (`GarbageFreeSimulation`, with `C = 6`).
-/

namespace QAlgLib.UNCOMPUTE

theorem statement : Statement :=
  ⟨uncompute_copy, uncompute_error, uncompute_controlled, garbage_free_simulation⟩

end QAlgLib.UNCOMPUTE
