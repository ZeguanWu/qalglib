import QCertBench.DIAMOND.Model
import QCertBench.DENSITY.Model

/-!
# DIAMOND: the diamond norm distance between channels (statement)

Item `DIAMOND` (`items/DIAMOND/ITEM.md`), library block `diamond`. The definitions are in
`QCertBench.DIAMOND.Model`, whose header records the model and quotes the sources. This file states;
it proves nothing. `QCertBench.DIAMOND.Main` states `statement : Statement`, which step 3 proves.

## The block, and who proves what

The block: "For a linear map `Φ` on operators, `‖Φ‖_⋄ = max_{‖X‖₁≤1} ‖(Φ ⊗ id)(X)‖₁`; the distance
of channels is `½‖Φ − Ψ‖_⋄`. It is submultiplicative, and for channels it is subadditive under
composition: `‖Φ_N⋯Φ_1 − Ψ_N⋯Ψ_1‖_⋄ ≤ ∑_i ‖Φ_i − Ψ_i‖_⋄`. It bounds the trace distance of outputs
for every input, including inputs entangled with a reference system."

Campbell (`Cam18`, App. A) and Kimmel et al. (`KLLR17`, p. 3) define the diamond distance and use
these properties without proving them; Cam18 cites Watrous's book for them ([34]). Every claim below
is proved in J. Watrous, *The Theory of Quantum Information* (`TQI`), §3.3, and is taken from there
(reading R1 in `ITEM.md`):

* `Maximum`: the supremum of the definition is attained, so it is the block's and TQI's maximum
  (TQI p. 167, after Definition 3.37; Definition 3.43).
* `UnitSphere`: Cam18's (A2), the supremum over `‖ρ‖₁ = 1`, is the same number (a local derivation
  from `Maximum` by scaling).
* `Reference`: TQI Theorem 3.46. A reference system `Z` of any size gives at most `‖Φ‖_⋄`, and
  exactly `‖Φ‖_⋄` when `dim Z ≥ dim X`.
* `PureInputs`: TQI Theorem 3.51. For a Hermitian-preserving map the maximum is attained at a pure
  state `uu*` on `X ⊗ X`.
* `ChannelDifference`: the difference of two completely positive maps is Hermitian preserving (TQI
  p. 178, with Theorem 2.25).
* `KimmelForm`: KLLR17's (6), the maximum over every reference dimension `k` and every density
  operator on `H ⊗ H_k`, is the diamond distance of two channels (from `Reference`, `PureInputs` and
  `ChannelDifference`).
* `ChannelNorm`: TQI Proposition 3.44, statement 2. `‖Φ‖_⋄ = 1` for a channel.
* `Submultiplicative`: TQI Proposition 3.48, statement 1. `‖ΨΦ‖_⋄ ≤ ‖Ψ‖_⋄ ‖Φ‖_⋄`.
* `ChannelComposition`: TQI Proposition 3.48, statement 2. For channels,
  `‖Ψ₁Ψ₀ − Φ₁Φ₀‖_⋄ ≤ ‖Ψ₀ − Φ₀‖_⋄ + ‖Ψ₁ − Φ₁‖_⋄`.
* `Subadditive`: the block's chain form, TQI (3.306) for a chain of channels on one space; and
  Cam18's (B13), `d_⋄(Φ^N, Ψ^N) ≤ N d_⋄(Φ, Ψ)`.
* `OutputBound`: the block's last sentence. For every density operator `ρ` on `X`,
  `D(Φ(ρ), Ψ(ρ)) ≤ ½‖Φ − Ψ‖_⋄` (Cam18 (A3)); and for every finite reference `Z` and every density
  operator `ρ` on `X ⊗ Z`, `D((Φ ⊗ 1)(ρ), (Ψ ⊗ 1)(ρ)) ≤ ½‖Φ − Ψ‖_⋄` (TQI Theorem 3.46).

Not stated (`ITEM.md`, R1 and issues): TQI Proposition 3.38 and Lemmas 3.45, 3.50 (route lemmas,
proved for the claims above); Theorem 3.39 and Corollary 3.40 for positive maps (the route takes
channels only, R9); Proposition 3.41 (the induced trace norm alone); Example 3.42 (a sanity check
only); Theorem 3.49 (tensor products); Theorem 3.52 (discrimination); Cam18's (A4) and its triangle
inequality; KLLR17's (5); "the distance of two channels is at most 1", which no source states
(issue DIAMOND-2).
-/

namespace QCertBench.DIAMOND

open Matrix QCertBench.CPTP QCertBench.TRACEDIST QCertBench.DENSITY

/-- **The maximum** (TQI p. 167, after Definition 3.37: "The use of the maximum, rather than the
supremum, is justified …"; Definition 3.43; the block's `max`): the supremum `inducedTraceNorm Φ` is
attained on the trace-norm unit ball, and so is `diamondNorm Φ`. -/
def Maximum.{a, b} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    IsGreatest ((fun M => traceNorm (Φ M)) '' {M | traceNorm M ≤ 1}) (inducedTraceNorm Φ) ∧
      IsGreatest ((fun M => traceNorm (tensorId Φ X M)) '' {M | traceNorm M ≤ 1}) (diamondNorm Φ)

/-- **Cam18 (A2)**: `‖P‖_⋄ = sup_{‖ρ‖₁ = 1} ‖(P ⊗ 1)(ρ)‖₁`, the identity on a space of the size of
the input. The supremum is the diamond norm, and it is attained. -/
def UnitSphere.{a, b} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    IsGreatest ((fun M => traceNorm (tensorId Φ X M)) '' {M | traceNorm M = 1}) (diamondNorm Φ)

/-- **TQI Theorem 3.46** (p. 173): `‖Φ ⊗ 1_{L(Z)}‖₁ ≤ |||Φ|||₁` for every complex Euclidean space
`Z`, with equality when `dim(Z) ≥ dim(X)`. -/
def Reference.{a, b, c} : Prop :=
  ∀ (X : Type a) (Y : Type b) (Z : Type c) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    inducedTraceNorm (tensorId Φ Z) ≤ diamondNorm Φ ∧
      (Fintype.card X ≤ Fintype.card Z → inducedTraceNorm (tensorId Φ Z) = diamondNorm Φ)

/-- **TQI Theorem 3.51** (p. 176): for a Hermitian-preserving `Φ`,
`|||Φ|||₁ = max_{u ∈ S(X ⊗ X)} ‖(Φ ⊗ 1_{L(X)})(uu*)‖₁`. -/
def PureInputs.{a, b} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ), IsHermitianPreserving Φ →
    IsGreatest ((fun u : EuclideanSpace ℂ (X × X) => traceNorm (tensorId Φ X (ketbra u))) ''
      {u | ‖u‖ = 1}) (diamondNorm Φ)

/-- **TQI p. 178** ("Hermitian preserving, by virtue of the fact that `Φ₀` and `Φ₁` are completely
positive"; Theorem 2.25): the difference of two completely positive maps is Hermitian preserving. -/
def ChannelDifference.{a, b, c} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    IsCompletelyPositive.{c} Φ → IsCompletelyPositive.{c} Ψ → IsHermitianPreserving (Φ - Ψ)

/-- **KLLR17 (6)**: `½‖E₁ − E₂‖_⋄ = ½ max_{k, ρ ∈ D(H ⊗ H_k)} ‖(E₁ ⊗ I)(ρ) − (E₂ ⊗ I)(ρ)‖₁`, with
`I` the identity channel on a `k`-dimensional `H_k = ℂ^k`. For two channels, the maximum exists and
is the diamond distance. -/
def KimmelForm.{a, b, c} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (E₁ E₂ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ), IsChannel.{c} E₁ → IsChannel.{c} E₂ →
    IsGreatest {r : ℝ | ∃ (k : ℕ) (ρ : Matrix (X × Fin k) (X × Fin k) ℂ), IsDensity ρ ∧
        r = traceDist (tensorId E₁ (Fin k) ρ) (tensorId E₂ (Fin k) ρ)} (diamondDist E₁ E₂)

/-- **TQI Proposition 3.44, statement 2** (p. 171): `|||Φ|||₁ = 1` for every channel `Φ`. -/
def ChannelNorm.{a, b, c} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
    (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ), IsChannel.{c} Φ → diamondNorm Φ = 1

/-- **TQI Proposition 3.48, statement 1** (p. 174), (3.272); the block's "submultiplicative":
`|||ΨΦ|||₁ ≤ |||Ψ|||₁ |||Φ|||₁`. -/
def Submultiplicative.{a, b, d} : Prop :=
  ∀ (X : Type a) (Y : Type b) (W : Type d) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] (Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (Ψ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ),
    diamondNorm (Ψ ∘ₗ Φ) ≤ diamondNorm Ψ * diamondNorm Φ

/-- **TQI Proposition 3.48, statement 2** (p. 174), (3.273): for channels `Φ₀, Ψ₀ ∈ C(X, Y)` and
`Φ₁, Ψ₁ ∈ C(Y, W)`, `|||Ψ₁Ψ₀ − Φ₁Φ₀|||₁ ≤ |||Ψ₀ − Φ₀|||₁ + |||Ψ₁ − Φ₁|||₁`. -/
def ChannelComposition.{a, b, c, d} : Prop :=
  ∀ (X : Type a) (Y : Type b) (W : Type d) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype W] [DecidableEq W] (Φ₀ Ψ₀ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ)
    (Φ₁ Ψ₁ : Matrix Y Y ℂ →ₗ[ℂ] Matrix W W ℂ),
    IsChannel.{c} Φ₀ → IsChannel.{c} Ψ₀ → IsChannel.{c} Φ₁ → IsChannel.{c} Ψ₁ →
    diamondNorm (Ψ₁ ∘ₗ Ψ₀ - Φ₁ ∘ₗ Φ₀) ≤ diamondNorm (Ψ₀ - Φ₀) + diamondNorm (Ψ₁ - Φ₁)

/-- **The block's subadditivity** (TQI (3.306), p. 179, for a chain of channels on one space):
`‖Φ_N⋯Φ_1 − Ψ_N⋯Ψ_1‖_⋄ ≤ ∑_i ‖Φ_i − Ψ_i‖_⋄`; and **Cam18 (B13)** for powers of one pair of
channels: `d_⋄(Φ^N, Ψ^N) ≤ N d_⋄(Φ, Ψ)`. -/
def Subadditive.{a, c} : Prop :=
  ∀ (X : Type a) [Fintype X] [DecidableEq X] (N : ℕ),
    (∀ Φ Ψ : Fin N → (Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ),
      (∀ i, IsChannel.{c} (Φ i)) → (∀ i, IsChannel.{c} (Ψ i)) →
      diamondNorm (chain Φ - chain Ψ) ≤ ∑ i, diamondNorm (Φ i - Ψ i)) ∧
    (∀ Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ, IsChannel.{c} Φ → IsChannel.{c} Ψ →
      diamondDist (chain fun _ : Fin N => Φ) (chain fun _ : Fin N => Ψ) ≤ N * diamondDist Φ Ψ)

/-- **The block's last sentence**: the diamond distance bounds the trace distance of the outputs for
every input, without a reference system (Cam18 (A3)) and with a finite reference system `Z` of any
size (TQI Theorem 3.46). -/
def OutputBound.{a, b, c} : Prop :=
  ∀ (X : Type a) (Y : Type b) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (Φ Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ),
    (∀ ρ : Matrix X X ℂ, IsDensity ρ → traceDist (Φ ρ) (Ψ ρ) ≤ diamondDist Φ Ψ) ∧
      ∀ (Z : Type c) [Fintype Z] [DecidableEq Z] (ρ : Matrix (X × Z) (X × Z) ℂ), IsDensity ρ →
        traceDist (tensorId Φ Z ρ) (tensorId Ψ Z ρ) ≤ diamondDist Φ Ψ

/-- The statement of item `DIAMOND`, for all universe levels: `a` of `X`, `b` of `Y`, `c` of the
reference systems and of the `Z` in complete positivity, `d` of a third space `W`. -/
def Statement.{a, b, c, d} : Prop :=
  Maximum.{a, b} ∧ UnitSphere.{a, b} ∧ Reference.{a, b, c} ∧ PureInputs.{a, b} ∧
    ChannelDifference.{a, b, c} ∧ KimmelForm.{a, b, c} ∧ ChannelNorm.{a, b, c} ∧
    Submultiplicative.{a, b, d} ∧ ChannelComposition.{a, b, c, d} ∧ Subadditive.{a, c} ∧
    OutputBound.{a, b, c}

end QCertBench.DIAMOND
