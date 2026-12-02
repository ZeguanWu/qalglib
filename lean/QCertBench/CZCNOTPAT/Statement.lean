import QCertBench.CZCNOTPAT.Model

/-!
# CZCNOTPAT: standard patterns for `∧Z`, the wire, `P(α)`, the general rotation and CNOT
# (statement)

Item `CZCNOTPAT` (`items/CZCNOTPAT/ITEM.md`), library block `czcnotpat`. The definitions are in
`QCertBench.CZCNOTPAT.Model`. This file states; it proves nothing. `QCertBench.CZCNOTPAT.Main`
proves `statement : Statement`.

## What is stated

The block: "`∧𝒵 = E_12` with `I = O = {1, 2}` realizes the controlled-`Z` gate (Eq. (8)). …
the wire …, which realizes the identity from qubit 1 to qubit 3 (p. 20; BK09 Eq. (15)); `P(α)` up
to a global phase …; a general rotation `J(0)J(−α)J(−β)J(−γ)` on five qubits …; and CNOT … (p. 23)
… an item may instead compute the branch maps of each standard pattern directly."

For each of the five printed patterns: it is a pattern whose run is defined (item `PATTERN`'s
`Valid`), and the map it realizes (item `PATTERNSEM`'s `realize`, DKP07 Definition 4) is
`ρ ↦ W ρ W†` for the stated unitary `W` (DKP07: the pattern "implements" the unitary). Realized maps
do not see global phases, so DKP07's "`P(α)` up to a global phase" is an exact equation here. The
route is the block's alternative (owner look): the branch maps of each printed pattern are computed
directly, not derived by rewriting from a composite.

Not claimed (`ITEM.md`): the rewrite derivations of DKP07 §6 (they rest on the soundness of
rewriting, item STANDARD's excluded Proposition 10, and for CNOT on the tensor case of Theorem 1,
issue MC-3); strong determinism up to a global phase, which the block adds but neither source
states for these patterns (proved as lemmas for later items); the other patterns of §6
(teleportation `𝔍(α, β)` in general, `R_x(α)`, the 5-qubit `R_z(α)`, `P(π/2)`, GHZ, controlled-`U`).
-/

namespace QCertBench.CZCNOTPAT

open Matrix QCertBench.VREG QCertBench.PATTERN QCertBench.PATTERNSEM QCertBench.JGADGET
  QCertBench.CIRCUIT

/-- **`∧𝒵` realizes `∧Z`** (DKP07 Eq. (8), p. 13; Proposition 8's proof: "we claim `𝒥(α)` and `∧𝒵`
respectively realize `J(α)` and `∧Z` … The case of `∧Z` is obvious"; BK09 Eq. (14)). -/
def CZ : Prop :=
  czPattern.Valid ∧ ∀ ρ, realize czPattern ρ = czMat * ρ * czMatᴴ

/-- **The wire realizes the identity from qubit 1 to qubit 3** (DKP07 p. 20: "this pattern
implements the identity, or in other words it teleports qubit 1 to qubit 3"; BK09 Eq. (15): "the
following pattern implements teleportation from input qubit `i` to output qubit `k` that is simply
the identity map"). -/
def Wire : Prop :=
  wirePattern.Valid ∧ ∀ ρ, realize wirePattern ρ = liftMat 1 3 1 * ρ * (liftMat 1 3 1)ᴴ

/-- **The pattern for `P(α)`** (DKP07 p. 22: the `z`-rotation pattern `X_3^{s_2} Z_3^{s_1} M_2^x
M_1^{-α} E_123`; "Since the `z`-rotation `R_z(α)` is the same as the phase operator `P(α)` up to a
global phase, we also obtain with the same pattern an implementation of the phase operator"),
with CIRCUIT's `phaseMat α = diag(1, e^{iα})`, for every angle. -/
def Phase : Prop :=
  ∀ α : ℝ, (phasePattern α).Valid ∧
    ∀ ρ, realize (phasePattern α) ρ = liftMat 1 3 (phaseMat α) * ρ * (liftMat 1 3 (phaseMat α))ᴴ

/-- **The general rotation** (DKP07 p. 22: "We get a 5 qubit implementation based on the `J(α)`
decomposition: `R(α, β, γ) = J(0)J(−α)J(−β)J(−γ)`"), for all angles. -/
def Rotation : Prop :=
  ∀ α β γ : ℝ, (rotationPattern α β γ).Valid ∧
    ∀ ρ, realize (rotationPattern α β γ) ρ =
      liftMat 1 5 (rotMat α β γ) * ρ * (liftMat 1 5 (rotMat α β γ))ᴴ

/-- **CNOT** (DKP07 p. 23: "`∧X = (I ⊗ H) ∧Z (I ⊗ H)`, so we get a pattern using 4 qubits over
`{1, 2, 3, 4}`, with inputs `{1, 2}`, and outputs `{1, 4}`"). -/
def CNOT : Prop :=
  cnotPattern.Valid ∧ ∀ ρ, realize cnotPattern ρ = cnotMat * ρ * cnotMatᴴ

/-- The statement of item `CZCNOTPAT`. -/
def Statement : Prop :=
  CZ ∧ Wire ∧ Phase ∧ Rotation ∧ CNOT

end QCertBench.CZCNOTPAT
