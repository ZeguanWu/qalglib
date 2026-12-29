import QAlgLib.LIUUSYN.Log
import QAlgLib.LIUUSYN.Telescope
import QAlgLib.LIUUSYN.Update
import QAlgLib.LIUUSYN.Catalyst
import QAlgLib.LIUUSYN.Prep

/-!
# LIUUSYN, part 1: the main theorem

`statementPart1 : StatementPart1`, the frozen part 1 of the proof of Liu26 (arXiv:2610.18589v1)
Theorem 4 (App. E2–E3, pp. 23–25): the steps of the accuracy argument that hold for any parameters.

* `residualData` (`Log.lean`): the principal logarithm of a unitary residual and its bounds
  (§VI, p. 10; App. E2, p. 23).
* `expLipschitz` (`Duhamel.lean`): Duhamel's bound `‖e^{iX} − e^{iY}‖ ≤ ‖X − Y‖`, through item
  DUHAMEL.
* `eq9` (`Telescope.lean`): the first inequality of (E9), by product telescoping.
* `residualUpdate` (`Update.lean`): (E10) and (E11).
* `catalystComparison` (`Catalyst.lean`): the comparison with an exactly initialized catalyst
  (p. 11, "bounds the combined error by `2δ_c`").
* `catalystPrep`, `segmentCompile` (`Prep.lean`, `Compile.lean`): the preparation of the catalyst and
  the compilation of the QSVT circuits into Clifford+T, both under the flagged single-qubit
  approximation `FLAGGED.SingleQubitCliffordTApprox` (Eq. (3); owner's decision of 2026-12-07,
  `items/FLAGGED_RESULTS.md`), which is an explicit hypothesis, never an axiom.
-/

namespace QAlgLib.LIUUSYN

/-- **Part 1 of the proof of Liu26 Theorem 4** (proof of the frozen `StatementPart1`). -/
theorem statementPart1 : StatementPart1 where
  residualData := residualData
  expLipschitz := expLipschitz
  eq9 := eq9
  residualUpdate := residualUpdate
  catalystComparison := catalystComparison
  synthesis := fun hCT => ⟨catalystPrep hCT, segmentCompile hCT⟩

end QAlgLib.LIUUSYN
