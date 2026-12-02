import QCertBench.STABSIM.Statement

/-!
# STABSIM: the statement, second reading (`Statement2`)

Item `STABSIM` (`items/STABSIM/ITEM.md`, reading R13), written 2026-11-09 after Astra's review
`STABSIM_2026-11-09` (verdict FAIL, blocking finding B1). `Statement.lean` stays frozen as it was
(AGENTS.md rule 1); this file is the item's target from now on. It states; it proves nothing.

## Why a second reading

`Statement` made AG04 Proposition 3 a target (`Proposition3`), although AG04 prints it without a
proof ("Using that fact it is not hard to show the following"). Under rule 5 and the defaults of
auto-approval (AGENTS.md §3 step 2), a claim the source asserts without proof stays out of the target
and is recorded as an issue with the derivation the agent has (STABSIM-1). The derivation is the
proof of `Proposition3`, which stays in the code as a proved lemma (`proposition3`); the invariant
it rests on is proved inside the proof of `GottesmanKnill` and `MeasurementCases` either way.

## What is stated

The eight other components of `Statement`, unchanged: `TableauBits`, `InitialTableau`,
`SymplecticCommutation`, `Rowsum`, `GateUpdates`, `GottesmanKnill`, `MeasurementCases`, `Costs`.
-/

namespace QCertBench.STABSIM

/-- The statement of item `STABSIM`, second reading: `Statement` without AG04 Proposition 3. -/
def Statement2 : Prop :=
  TableauBits ∧ InitialTableau ∧ SymplecticCommutation ∧ Rowsum ∧ GateUpdates ∧ GottesmanKnill ∧
    MeasurementCases ∧ Costs

end QCertBench.STABSIM
