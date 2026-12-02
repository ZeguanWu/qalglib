import QCertBench.STABSIM.Cost
import QCertBench.STABSIM.Statement2

/-!
# STABSIM: the main theorem

The item's target is `Statement2` (`Statement2.lean`, reading R13 in `ITEM.md`, after Astra's first
review): `statement2 : Statement2`. The first statement `Statement`, which also has AG04
Proposition 3 as a conjunct, stays frozen and proved (`statement`); Proposition 3 is printed without a
proof and is not a target (STABSIM-1), so `proposition3` is a proved lemma.

* `Rows`: `Costed` loops, the bits-to-labels dictionary, `symplecticCommutation`, `rowsum_op`,
  `gateUpdates`.
* `Invariant`: `Good`, the basis of row vectors, `Good.closure_stab_eq`, `Good.closure_rows_eq`,
  `Good.unique`.
* `Measure`: `initialTableau`, `good_init`, `good_gate`, Case I (`prob_caseI`, `good_caseI`), Case II
  (`caseII`, `measProj_caseII`).
* `Simulation`: `good_simulate`, `count_simulate`, `gottesmanKnill`, `measurementCases`,
  `proposition3`.
* `Cost`: `costs`, `tableauBits`.
-/

namespace QCertBench.STABSIM

/-- **The theorem of item `STABSIM`** (second reading `Statement2`, the item's target). -/
theorem statement2 : Statement2 :=
  ⟨tableauBits, initialTableau, symplecticCommutation, rowsum_claim, gateUpdates, gottesmanKnill,
    measurementCases, costs⟩

/-- The first statement, with AG04 Proposition 3: proved, no longer the target. -/
theorem statement : Statement :=
  ⟨tableauBits, initialTableau, symplecticCommutation, rowsum_claim, gateUpdates, gottesmanKnill,
    measurementCases, proposition3, costs⟩

end QCertBench.STABSIM
