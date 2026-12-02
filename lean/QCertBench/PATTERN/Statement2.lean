import QCertBench.PATTERN.Statement

/-!
# PATTERN: measurement patterns — the statement, second reading (`Statement2`)

Item `PATTERN` (`items/PATTERN/ITEM.md`, reading R16), written 2026-11-08 after Astra's review
`PATTERN_2026-11-08` (verdict FAIL, blocking finding B1). `Statement.lean` stays frozen as it was
(AGENTS.md rule 1); this file is the item's target from now on. It states; it proves nothing.

## Why a second reading

`Statement` made nine properties targets, among them properties DKP07 asserts without a written
proof: Eqs. (2)–(5) (`Actions`), the conjugation reading of Eq. (1) (`DependentMeasurement`), the
`X`/`Y` measurements at `α = 0, π/2` (`PauliMeasurements`), the sentences of p. 7 and p. 9 on the
run of a pattern (`LiveSets`) and the count of p. 10 (`Counts`). Under rule 5 and the defaults of
auto-approval (AGENTS.md §3 step 2), such claims stay out of the target and are recorded as an
issue with the derivation the agent has (issue PATTERN-5; the derivations are the proofs of those
five claims, which remain in `Syntax.lean` and `Basis.lean` as proved lemmas for later items).

## What is stated

The block's definitions (`Model.lean`) and the claims that check that they are the sources'
objects, or that the sources prove with a printed reason:
* `Signals`: the normal form has Figure 1's values, and its domain is DKP07's domain, "the set of
  qubits on which it depends" (a check of the representation).
* `Definiteness`: DK06's runnability is DKP07's definiteness with every preparation written (the
  block's own bridge between the two definitions; neither source asserts or proves it).
* `MeasBasis`: `M^α`, "defined by orthogonal projections on `|±_α⟩`", is a projective measurement
  in CIRCUIT's sense, and `|±_α⟩` an orthonormal basis (a check of the definition).
* `AnglesMod2Pi`: angles in `ℝ` implement "Expressions involving angles are always evaluated
  modulo `2π`" (a check of the representation).
* `ActionsCommute` (new here): the remark after Eq. (3), with the reason DKP07 prints for it.
-/

namespace QCertBench.PATTERN

universe u

/-- **The X- and Z-actions commute** (DKP07 p. 6, after Eq. (3): "Note that these two actions
commute, since `−α + π = −α − π` up to `2π`, and hence the order in which one applies them does not
matter"). The X-action `α ↦ −α` after the Z-action `α ↦ α + π` gives `−(α + π)`, the other order
gives `−α + π`; the two angles are equal modulo `2π`, so they give the same basis `|±⟩`. -/
def ActionsCommute : Prop :=
  ∀ α : ℝ, ((-(α + Real.pi) : ℝ) : Real.Angle) = ((-α + Real.pi : ℝ) : Real.Angle) ∧
    ∀ b : Fin 2, ketPM (-(α + Real.pi)) b = ketPM (-α + Real.pi) b

/-- The statement of item `PATTERN`, second reading (R16): the representation and definition
checks of `Statement`, without the properties DKP07 asserts without proof (PATTERN-5), and the
commuting remark after Eq. (3). -/
def Statement2 : Prop :=
  Signals.{u} ∧ Definiteness.{u} ∧ MeasBasis ∧ AnglesMod2Pi ∧ ActionsCommute

end QCertBench.PATTERN
