import QCertBench.QDETBAL.Model

/-!
# QDETBAL: quantum detailed balance and Gibbs fixed points (statement)

Item `QDETBAL` (`items/QDETBAL/ITEM.md`), library block `qdetbal`. The definitions are in
`QCertBench.QDETBAL.Model`; its header quotes the sources and lists the model.

## What is claimed (reading choice R1)

From CKBG23 (arXiv:2303.18224v2) §II:
* `AdjointForms`: the displayed identity of Definition II.1,
  `𝒟(ρ, 𝓛)† = ρ^{1/4} 𝓛†[ρ^{−1/4} · ρ^{−1/4}] ρ^{1/4}`; the adjoint rule (2.1); and p. 15's
  `Tr[ρ𝓛†[O]] = Tr[𝓛[ρ]O]` for `ρ ⪰ 0` when `𝓛` preserves Hermiticity.
* `TraceGenerator`: the first step of Proposition II.1's proof, `e^{t𝓛}` trace-preserving gives
  `𝓛†[I] = 0`, with its converse.
* `GibbsFixedPoint`: Proposition II.1, `𝓛[ρ] = 0` and `𝒟(ρ, 𝓛)[√ρ] = 0`.
* `ApproxDetailedBalance`: Definition II.2's `𝒟 = ℋ + 𝒜`, `𝒟† = ℋ − 𝒜`,
  `½‖𝒟 − 𝒟†‖_{2−2} = ‖𝒜‖_{2−2}`, and "if the anti-Hermitian part vanishes, we recover the exact
  detailed balance condition" (`0`-approximate detailed balance is detailed balance).

From TOVPV09 (arXiv:0911.3635v2) §6:
* `TemmeFixedPoint`: Lemma (fixed point), with trace preservation added (issue QDETBAL-1: the
  printed lemma omits it, is false without it, and its proof uses `∑_μ A_μ†A_μ = I`).
* `TemmeCriterion`: Lemma (detailed balance criterion), (72) = (25), and its "Therefore `σ` is the
  fixed point of `ℰ`" under trace preservation (QDETBAL-1).

Proved here, not claimed by either source (R8):
* `Relation`: for a full-rank state, CKBG23's and TOVPV09's definitions agree; for a completely
  positive `ℰ`, (25) is equivalent to TOVPV09's definition (the block's "Temme et al. give a
  basis-dependent version").

**Not claimed** (R1): Proposition II.2 (mixing time from the spectral gap) and Corollary II.1
(fixed-point accuracy), scope exclusions with cited dependencies (QDETBAL-2, QDETBAL-3).
-/

namespace QCertBench.QDETBAL

open Matrix QCertBench.CPTP QCertBench.DENSITY
open scoped ComplexOrder

/-- **CKBG23 Definition II.1, its displayed identity; (2.1); p. 15.**
1. For a normalized full-rank state `ρ`,
   `𝒟(ρ, 𝓛)† = ρ^{1/4} 𝓛†[ρ^{−1/4} · ρ^{−1/4}] ρ^{1/4}`.
2. (2.1): `𝒞[·] = ∑_j α_j A_j[·]B_j` has `𝒞†[·] = ∑_j α_j* A_j†[·]B_j†`, for any `A_j`, `B_j`.
3. If `𝓛` maps Hermitian matrices to Hermitian matrices, `Tr[ρ𝓛†[O]] = Tr[𝓛[ρ]O]` for each
   `ρ ⪰ 0` and every `O`. -/
def AdjointForms.{u} : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X],
    (∀ (ρ : Matrix X X ℂ) (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ), IsDensity ρ → ρ.PosDef →
      hsAdjoint (discriminant ρ L) =
        sandwich (mpow ρ (1 / 4)) (mpow ρ (1 / 4)) ∘ₗ hsAdjoint L ∘ₗ
          sandwich (mpow ρ (-(1 / 4))) (mpow ρ (-(1 / 4)))) ∧
    (∀ (r : ℕ) (α : Fin r → ℂ) (A B : Fin r → Matrix X X ℂ),
      hsAdjoint (∑ j, α j • sandwich (A j) (B j)) = ∑ j, star (α j) • sandwich (A j)ᴴ (B j)ᴴ) ∧
    (∀ L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ,
      (∀ M : Matrix X X ℂ, M.IsHermitian → (L M).IsHermitian) →
        ∀ ρ O : Matrix X X ℂ, ρ.PosSemidef → trace (ρ * hsAdjoint L O) = trace (L ρ * O))

/-- **CKBG23 Proposition II.1, first step of the proof**: if `e^{t𝓛}` is trace-preserving for all
`t ≥ 0`, then `𝓛†[I] = 0`; and conversely (finite dimension). -/
def TraceGenerator.{u} : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ),
    GeneratesTracePreserving L ↔ hsAdjoint L 1 = 0

/-- **CKBG23 Proposition II.1** (Gibbs fixed point): if `𝓛` generates a trace-preserving map and
satisfies `ρ`-detailed balance, then `𝓛[ρ] = 0` and `𝒟(ρ, 𝓛)[√ρ] = 0`. -/
def GibbsFixedPoint.{u} : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ)
    (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ),
    GeneratesTracePreserving L → IsDetailedBalance ρ L →
      L ρ = 0 ∧ discriminant ρ L (mpow ρ (1 / 2)) = 0

/-- **CKBG23 Definition II.2** and the sentence after it: `𝒟 = ℋ + 𝒜`, `𝒟† = ℋ − 𝒜`,
`½‖𝒟 − 𝒟†‖_{2−2} = ‖𝒜‖_{2−2}`, and `0`-approximate `ρ`-detailed balance is `ρ`-detailed
balance. -/
def ApproxDetailedBalance.{u} : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ)
    (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ),
    discriminant ρ L = hermPart ρ L + antiHermPart ρ L ∧
    hsAdjoint (discriminant ρ L) = hermPart ρ L - antiHermPart ρ L ∧
    (1 / 2 : ℝ) * norm22 (discriminant ρ L - hsAdjoint (discriminant ρ L)) =
      norm22 (antiHermPart ρ L) ∧
    (IsApproxDetailedBalance 0 ρ L ↔ IsDetailedBalance ρ L)

/-- **TOVPV09 §6, Lemma (fixed point)**, with trace preservation (QDETBAL-1): for a state `σ` and a
completely positive `ℰ[ρ] = ∑_μ A_μ ρ A_μ†` that is trace-preserving and obeys quantum detailed
balance with respect to `σ`, `ℰ[σ] = σ`. -/
def TemmeFixedPoint.{u} : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (σ : Matrix X X ℂ)
    (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (r : ℕ) (A : Fin r → Matrix X X ℂ),
    IsKrausRep E A A → IsTracePreserving E → IsQuantumDetailedBalance σ E → E σ = σ

/-- **TOVPV09 §6, Lemma (detailed balance criterion), (72) = (25).** For a complete orthonormal
basis `{|ψ_i⟩}`, a probability distribution `{p_i}` and a completely positive
`ℰ[ρ] = ∑_μ A_μ ρ A_μ†` obeying (72), `σ = ∑_i p_i |ψ_i⟩⟨ψ_i|` and `ℰ` obey quantum detailed
balance; if `ℰ` is also trace-preserving, `σ` is a fixed point of `ℰ` (QDETBAL-1). -/
def TemmeCriterion.{u, v} : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] (ι : Type v) [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (p : ι → ℝ)
    (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (r : ℕ) (A : Fin r → Matrix X X ℂ),
    (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → IsKrausRep E A A → BasisCondition E b p →
      IsQuantumDetailedBalance (diagState b p) E ∧
        (IsTracePreserving E → E (diagState b p) = diagState b p)

/-- **The relation of the two definitions** (proved here, R8; the block: "Temme et al. give a
basis-dependent version, Eq. (25)").
1. For a full-rank `ρ`, CKBG23's `ρ`-detailed balance is TOVPV09's quantum detailed balance with
   respect to `ρ`.
2. For a completely positive `ℰ[ρ] = ∑_μ A_μ ρ A_μ†`, a complete orthonormal basis and a
   probability distribution, (25) holds exactly when `ℰ` obeys quantum detailed balance with
   respect to `σ = ∑_i p_i |ψ_i⟩⟨ψ_i|`. -/
def Relation.{u, v} : Prop :=
  (∀ (X : Type u) [Fintype X] [DecidableEq X] (ρ : Matrix X X ℂ)
      (L : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ),
      ρ.PosDef → (IsDetailedBalance ρ L ↔ IsQuantumDetailedBalance ρ L)) ∧
  (∀ (X : Type u) [Fintype X] [DecidableEq X] (ι : Type v) [Fintype ι]
      (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ X)) (p : ι → ℝ)
      (E : Matrix X X ℂ →ₗ[ℂ] Matrix X X ℂ) (r : ℕ) (A : Fin r → Matrix X X ℂ),
      (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → IsKrausRep E A A →
        (BasisCondition E b p ↔ IsQuantumDetailedBalance (diagState b p) E))

/-- The item's statement: the seven claims above. -/
def Statement.{u, v} : Prop :=
  AdjointForms.{u} ∧ TraceGenerator.{u} ∧ GibbsFixedPoint.{u} ∧ ApproxDetailedBalance.{u} ∧
    TemmeFixedPoint.{u} ∧ TemmeCriterion.{u, v} ∧ Relation.{u, v}

end QCertBench.QDETBAL
