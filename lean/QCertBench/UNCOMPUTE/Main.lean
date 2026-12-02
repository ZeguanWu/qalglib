import QCertBench.UNCOMPUTE.Copy
import QCertBench.UNCOMPUTE.Controlled
import QCertBench.UNCOMPUTE.Bennett

/-!
# UNCOMPUTE: main theorem

`statement` is the theorem of item `UNCOMPUTE`: the conjunction of the claims of
`QCertBench.UNCOMPUTE.Statement`, proved in `QCertBench.UNCOMPUTE.Copy` (`UncomputeCopy`,
`UncomputeError`), `QCertBench.UNCOMPUTE.Controlled` (`UncomputeControlled`) and
`QCertBench.UNCOMPUTE.Bennett` (`GarbageFreeSimulation`, with `C = 6`).
-/

namespace QCertBench.UNCOMPUTE

theorem statement : Statement :=
  ⟨uncompute_copy, uncompute_error, uncompute_controlled, garbage_free_simulation⟩

end QCertBench.UNCOMPUTE
