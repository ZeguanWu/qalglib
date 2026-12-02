import QCertBench.QDRIFT.Defs
import QCertBench.CPTP.Model

/-!
# QDRIFT: the statement

The claims of item `QDRIFT` about the definitions in `QCertBench.QDRIFT.Defs`. Source: E. Campbell,
arXiv:1811.08017v2 (library `Cam18`), main text Eqs. (1)–(11) with Fig. 1 (pp. 2–3), App. B (B1)–(B13)
(pp. 6–7). Formulas checked on rendered pages 2, 3, 6 and 7 (2026-11-10).

* `Channels`: `ℰ` (Eqs. (5)–(6)), `𝒰_N` (Eq. (8)) and `𝒰` are channels ("a quantum channel that mixes
  unitaries", p. 3).
* `Average` (Eqs. (4)–(5)): averaging the channel of the random circuit `V_j` over the product
  distribution `P_j` gives `ℰ^N` ("we can consider the evolution resulting from a single random
  operation", p. 3).
* `Liouville` ((B1)–(B2)): `e^{isK} ρ e^{−isK} = ∑_n sⁿℒ_Kⁿ(ρ)/n!` for Hermitian `K`.
* `Generators` ((B3)–(B5)): `‖ℒ_K‖_⋄ ≤ 2‖K‖` for every `K`, `ℒ = ∑_j h_j ℒ_j` and `‖H‖ ≤ λ`.
* `FirstOrder` (Eqs. (7), (9), (B8)–(B9)): "the zeroth and first order terms match whenever
  `τ = tλ/N`".
* `TailBound` ((B11)): `∑_{n≥2} xⁿ/n! ≤ (x²/2)eˣ` for `x ≥ 0` (cited by the source to [25]).
* `StepBound` (Eq. (10), (B10), (B12)): `d_⋄(𝒰_N, ℰ) ≤ ∑_{n≥2}(2λt/N)ⁿ/n! ≤ (2λ²t²/N²) e^{2λt/N}`.
* `Repetitions` (Eq. (11), (B13)): `d_⋄(𝒰, ℰ^N) ≤ N d_⋄(𝒰_N, ℰ) ≤ (2λ²t²/N) e^{2λt/N}`. (B13) prints
  "`=`" before the last bound; it is read as "`≤`" (issue QD-3).
* `GateCount` (Fig. 1, the text after Eq. (11)): every sampled circuit is the product of its `N`
  gates `e^{iτH_j}`, in the order of the list; and `N ≥ 2λ²t²/ε + 2λt` suffices for
  `d_⋄(𝒰, ℰ^N) < ε`, a local derivation from Eq. (10) that replaces the source's
  "`N_qD = 2λ²t²/ε` (rounding up to nearest integer) suffices" (issue QDRIFT-1, reading R8).

## Modeling choices (reading choices in `ITEM.md`)

* The norm of an operator is the spectral norm (`Matrix.Norms.L2Operator`), the source's "largest
  singular value" (R2). `‖·‖_⋄` is DIAMOND's `diamondNorm`, and `d_⋄` is DIAMOND's `diamondDist`
  `½‖·‖_⋄` (Cam18 (A1); (B10): "our definition of diamond distance includes a factor 1/2") (R3).
* The hypotheses of Eq. (1) are `IsDecomposition`: every `h_j > 0`, every `H_j` Hermitian with
  `‖H_j‖ = 1`; there is at least one term (`Nonempty ι`, so `λ > 0`) (R2).
* Time is `t ≥ 0` ((B11) is used "for all positive `x`" with `x = 2λt/N`), and `N ≥ 1` (R4).
* Finite types are in `Type` (R1).
-/

namespace QCertBench.QDRIFT

open Matrix QCertBench.CPTP QCertBench.DIAMOND
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **Eq. (1)**: every weight is positive and every term is Hermitian with largest singular value
`1` (the spectral norm). -/
def IsDecomposition {X ι : Type} [Fintype X] [DecidableEq X] (h : ι → ℝ)
    (Hs : ι → Matrix X X ℂ) : Prop :=
  (∀ j, 0 < h j) ∧ ∀ j, (Hs j).IsHermitian ∧ ‖Hs j‖ = 1

/-- **Channels**: `ℰ`, `𝒰_N` and `𝒰` are channels (completely positive for every reference type in
`Type`, and trace preserving). -/
def Channels : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] (h : ι → ℝ)
    (Hs : ι → Matrix X X ℂ), IsDecomposition h Hs → ∀ (t : ℝ) (N : ℕ),
      IsChannel.{0} (qdriftChannel h Hs t N) ∧ IsChannel.{0} (stepChannel h Hs t N) ∧
        IsChannel.{0} (targetChannel h Hs t)

/-- **Eqs. (4)–(5)**: the average over the product distribution `P_j` of the channels
`ρ ↦ V_j ρ V_j*` of the random circuits is `ℰ^N`. -/
def Average : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] (h : ι → ℝ) (Hs : ι → Matrix X X ℂ)
    (t : ℝ) (N : ℕ),
    ∑ j : Fin N → ι, ((sampleProb h j : ℝ) : ℂ) • conjMap (circuit Hs (tau h t N) j) =
      chain fun _ : Fin N => qdriftChannel h Hs t N

/-- **(B1)–(B2)**: `e^{isK} ρ e^{−isK} = e^{sℒ_K}(ρ) = ∑_n sⁿ ℒ_Kⁿ(ρ)/n!`, for Hermitian `K`. -/
def Liouville : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (K : Matrix X X ℂ), K.IsHermitian → ∀ (s : ℝ)
    (ρ : Matrix X X ℂ),
    HasSum (fun n : ℕ => ((s ^ n / n.factorial : ℝ) : ℂ) • (liou K ^ n) ρ) (conjMap (expI K s) ρ)

/-- **(B3)–(B5)**: `‖ℒ_K‖_⋄ ≤ 2‖K‖` for every `K`; and for a decomposition, `ℒ_H = ∑_j h_j ℒ_{H_j}`
and `‖H‖ ≤ λ`, so `‖ℒ_H‖_⋄ ≤ 2λ` and `‖ℒ_{H_j}‖_⋄ ≤ 2`. -/
def Generators : Prop :=
  (∀ (X : Type) [Fintype X] [DecidableEq X] (K : Matrix X X ℂ), diamondNorm (liou K) ≤ 2 * ‖K‖) ∧
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] (h : ι → ℝ) (Hs : ι → Matrix X X ℂ),
    IsDecomposition h Hs →
      liou (ham h Hs) = ∑ j, ((h j : ℝ) : ℂ) • liou (Hs j) ∧ ‖ham h Hs‖ ≤ lam h

/-- **Eqs. (7), (9), (B8)–(B9)**: the zeroth and first order terms of `𝒰_N = e^{tℒ/N}` and of
`ℰ = ∑_j p_j e^{τℒ_j}` match: `1 + (t/N)ℒ = ∑_j (h_j/λ)(1 + τℒ_j)` with `τ = tλ/N`. -/
def FirstOrder : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] (h : ι → ℝ)
    (Hs : ι → Matrix X X ℂ), IsDecomposition h Hs → ∀ (t : ℝ) (N : ℕ), 0 < N →
      LinearMap.id + ((t / N : ℝ) : ℂ) • liou (ham h Hs) =
        ∑ j, ((h j / lam h : ℝ) : ℂ) • (LinearMap.id + ((tau h t N : ℝ) : ℂ) • liou (Hs j))

/-- **(B11)** (cited by the source to Lemma F.2 of its Ref. [25]): for `x ≥ 0` the tail
`∑_{n≥2} xⁿ/n!` converges and is at most `(x²/2) eˣ`. -/
def TailBound : Prop :=
  ∀ x : ℝ, 0 ≤ x → Summable (fun n : ℕ => x ^ (n + 2) / (n + 2).factorial) ∧
    ∑' n : ℕ, x ^ (n + 2) / (n + 2).factorial ≤ x ^ 2 / 2 * Real.exp x

/-- **Eq. (10), (B10), (B12)**: `d_⋄(𝒰_N, ℰ) ≤ ∑_{n≥2} (2λt/N)ⁿ/n! ≤ (2λ²t²/N²) e^{2λt/N}`. -/
def StepBound : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] (h : ι → ℝ)
    (Hs : ι → Matrix X X ℂ), IsDecomposition h Hs → ∀ (t : ℝ), 0 ≤ t → ∀ N : ℕ, 0 < N →
      diamondDist (stepChannel h Hs t N) (qdriftChannel h Hs t N) ≤
          ∑' n : ℕ, (2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial ∧
      diamondDist (stepChannel h Hs t N) (qdriftChannel h Hs t N) ≤
          2 * lam h ^ 2 * t ^ 2 / N ^ 2 * Real.exp (2 * lam h * t / N)

/-- **Eq. (11), (B13)**: `d_⋄(𝒰, ℰ^N) ≤ N d_⋄(𝒰_N, ℰ) ≤ (2λ²t²/N) e^{2λt/N}`. -/
def Repetitions : Prop :=
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] (h : ι → ℝ)
    (Hs : ι → Matrix X X ℂ), IsDecomposition h Hs → ∀ (t : ℝ), 0 ≤ t → ∀ N : ℕ, 0 < N →
      diamondDist (targetChannel h Hs t) (chain fun _ : Fin N => qdriftChannel h Hs t N) ≤
          N * diamondDist (stepChannel h Hs t N) (qdriftChannel h Hs t N) ∧
      diamondDist (targetChannel h Hs t) (chain fun _ : Fin N => qdriftChannel h Hs t N) ≤
          2 * lam h ^ 2 * t ^ 2 / N * Real.exp (2 * lam h * t / N)

/-- **Fig. 1 and the text after Eq. (11)**: the unitary of a sample is the product of its `N` gates
in list order (the first gate acts first); and `N ≥ 2λ²t²/ε + 2λt` (with `N ≥ 1`) gives
`d_⋄(𝒰, ℰ^N) < ε`. -/
def GateCount : Prop :=
  (∀ (X ι : Type) [Fintype X] [DecidableEq X] (Hs : ι → Matrix X X ℂ) (τ : ℝ) (N : ℕ)
    (j : Fin N → ι), (gates Hs τ j).length = N ∧ (gates Hs τ j).reverse.prod = circuit Hs τ j) ∧
  ∀ (X ι : Type) [Fintype X] [DecidableEq X] [Fintype ι] [Nonempty ι] (h : ι → ℝ)
    (Hs : ι → Matrix X X ℂ), IsDecomposition h Hs → ∀ (t : ℝ), 0 ≤ t → ∀ ε : ℝ, 0 < ε →
      ∀ N : ℕ, 0 < N → 2 * lam h ^ 2 * t ^ 2 / ε + 2 * lam h * t ≤ N →
        diamondDist (targetChannel h Hs t) (chain fun _ : Fin N => qdriftChannel h Hs t N) < ε

/-- The theorem of item `QDRIFT`. -/
def Statement : Prop :=
  Channels ∧ Average ∧ Liouville ∧ Generators ∧ FirstOrder ∧ TailBound ∧ StepBound ∧
    Repetitions ∧ GateCount

end

end QCertBench.QDRIFT
