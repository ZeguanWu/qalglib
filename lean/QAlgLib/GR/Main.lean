import QAlgLib.GR.Boxes
import QAlgLib.GR.Rounding

/-!
# GR: main theorem

`statement` is the theorem of item `GR`: the conjunction of the claims of
`QAlgLib.GR.Statement`, proved in `QAlgLib.GR.Mass` (`MassLaw`, `DensityDiscretization`,
`AngleIdentity`, `ExactRecursion`), `QAlgLib.GR.Count` (`Cost`), `QAlgLib.GR.Run` (`Run`,
`ExactRun`) and `QAlgLib.GR.Boxes` (`ClassicalBoxes`).

`rounding_error` (`QAlgLib.GR.Rounding`) is not part of `statement`: Grover–Rudolph states no
error, and it is this item's own local derivation.
-/

namespace QAlgLib.GR

theorem statement : Statement :=
  ⟨mass_law, density_discretization, angle_identity, exact_recursion, cost, run_claim, exact_run,
    classical_boxes⟩

end QAlgLib.GR
