import QCertBench.GR.Boxes
import QCertBench.GR.Rounding

/-!
# GR: main theorem

`statement` is the theorem of item `GR`: the conjunction of the claims of
`QCertBench.GR.Statement`, proved in `QCertBench.GR.Mass` (`MassLaw`, `DensityDiscretization`,
`AngleIdentity`, `ExactRecursion`), `QCertBench.GR.Count` (`Cost`), `QCertBench.GR.Run` (`Run`,
`ExactRun`) and `QCertBench.GR.Boxes` (`ClassicalBoxes`).

`rounding_error` (`QCertBench.GR.Rounding`) is not part of `statement`: Grover–Rudolph states no
error, and it is this item's own local derivation.
-/

namespace QCertBench.GR

theorem statement : Statement :=
  ⟨mass_law, density_discretization, angle_identity, exact_recursion, cost, run_claim, exact_run,
    classical_boxes⟩

end QCertBench.GR
