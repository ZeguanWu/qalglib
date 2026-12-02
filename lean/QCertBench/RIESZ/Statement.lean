import QCertBench.CAUCHY.Statement

/-!
# RIESZ: the Riesz projection onto an isolated part of the spectrum (statement)

Item `RIESZ` (`items/RIESZ/ITEM.md`), library block `riesz`, which uses `spectral` (Mathlib) and
`cauchy` (accepted). This file states; it proves nothing. `QCertBench.RIESZ.Main` proves
`statement : Statement ι A`.

## Source

**JRS07** (Jansen–Ruskai–Seiler, arXiv:quant-ph/0603175v3, §II, PDF p. 3) lists two "well known
facts":
* "Let `Γ` be a positively oriented loop in the complex plane circling the spectrum associated with
  an orthogonal eigenprojection `P` of a self-adjoint operator `H`. Then
  `P = -(2πi)⁻¹ ∮_Γ (H - z)⁻¹ dz`." JRS07 give no proof. The proving sources are
  **ADM96** (Albrecht–Duong–McIntosh, CMA Proc. 34, §B, print pp. 81–84: Theorem B and the spectral
  decomposition after it) and **Rab18** (Raban's notes of Math 255A, Lecture 22, Prop. 1.1 and §1.2,
  the self-adjoint residue); in this setting it is a local derivation from `CAUCHY.ResidueForm` and
  the spectral theorem (`ITEM.md`, R2).
* "Let `P(s)` be a smooth family of orthogonal projections and `Q(s) = 1 - P(s)` ... Differentiating
  the relation `P²(s) = P(s)` gives `Ṗ(s) = P(s)Ṗ(s)Q(s) + Q(s)Ṗ(s)P(s)`", Eq. (5). JRS07's own
  sentence is the proof.

## What is stated (each point is a reading choice in `ITEM.md`)

* `RieszProjection`: the first fact, for a Hermitian matrix and a loop that `Encircles` a part `S`
  of the spectrum: the integral is the orthogonal projection onto `spectralSubspace H S`, and it
  equals `CAUCHY`'s form `(2πi)⁻¹ ∮ (z - H)⁻¹ dz`.
* `CircleEncircles`, `BandEncircles`: the loop exists when the part lies in a disc that avoids the
  rest; in particular for a band bordered by gaps, JRS07's condition (iii).
* `OffDiagonal`: Eq. (5), at one point, in any normed algebra, for any family of idempotents.

## Modeling choices

* `H` is a Hermitian matrix, a finite-dimensional reading of JRS07's self-adjoint operator (R1). The
  result is **not** the general operator statement. `OffDiagonal` alone is not restricted this way.
* "Circling" is read through winding numbers, as `CAUCHY` does: `1` on the part, `0` on the rest
  (R3). A loop need not be simple.
* The inverse is Mathlib's matrix inverse; the loop avoids the spectrum, so it is a true inverse on
  the loop. The integral is `CAUCHY.matrixPathIntegral`, entry by entry.
* "Orthogonal projection onto" is Mathlib's `Submodule.starProjection`, on `EuclideanSpace ℂ ι`,
  compared through the star-algebra isomorphism `Matrix.toEuclideanCLM` (R4).
-/

namespace QCertBench.RIESZ

open QCertBench.CAUCHY Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- JRS07's integral `-(2πi)⁻¹ ∮_γ (H - z)⁻¹ dz`, with the printed sign. -/
noncomputable def rieszIntegral (H : Matrix ι ι ℂ) (γ : ℝ → ℂ) (a b : ℝ) : Matrix ι ι ℂ :=
  -(2 * Real.pi * Complex.I)⁻¹ • matrixPathIntegral γ a b fun z => (H - z • 1)⁻¹

/-- The spectral subspace of the part `S` of the spectrum: the span of the eigenspaces of `H` for
the numbers in `S`. A number in `S` that is no eigenvalue contributes `⊥`. -/
noncomputable def spectralSubspace (H : Matrix ι ι ℂ) (S : Set ℝ) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  ⨆ μ ∈ S, Module.End.eigenspace (Matrix.toEuclideanLin H) (μ : ℂ)

/-- The loop `γ` on `[a, b]` circles the part `S` of the spectrum of `H` and no other spectrum: it
is a closed piecewise `C¹` contour off the spectrum, with winding number `1` around each eigenvalue
in `S` and `0` around each other eigenvalue (R3). -/
structure Encircles {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (γ : ℝ → ℂ) (a b : ℝ) (S : Set ℝ) :
    Prop where
  contour : IsPiecewiseC1 γ a b
  closed : γ a = γ b
  avoids : ∀ t ∈ Icc a b, ∀ j, γ t ≠ (hH.eigenvalues j : ℂ)
  inside : ∀ j, hH.eigenvalues j ∈ S → windingNumber γ a b (hH.eigenvalues j : ℂ) = 1
  outside : ∀ j, hH.eigenvalues j ∉ S → windingNumber γ a b (hH.eigenvalues j : ℂ) = 0

/-- JRS07 §II, first fact: if `γ` circles the part `S` of the spectrum of the Hermitian `H` and no
other spectrum, then `P = -(2πi)⁻¹ ∮_γ (H - z)⁻¹ dz` is `CAUCHY`'s `(2πi)⁻¹ ∮ (z - H)⁻¹ dz`, and it
is the orthogonal projection onto the spectral subspace of `S`. -/
def RieszProjection (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (γ : ℝ → ℂ) (a b : ℝ) (S : Set ℝ),
    Encircles hH γ a b S →
    rieszIntegral H γ a b = resolventIntegral H γ a b (fun _ => 1) ∧
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (rieszIntegral H γ a b) =
        (spectralSubspace H S).starProjection

/-- The loop exists when the part `S` lies in an open disc whose closure avoids the rest of the
spectrum: the boundary circle, positively oriented, circles `S` and no other spectrum. -/
def CircleEncircles (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (S : Set ℝ) (c : ℂ) (R : ℝ), 0 < R →
    (∀ j, hH.eigenvalues j ∈ S → (hH.eigenvalues j : ℂ) ∈ Metric.ball c R) →
    (∀ j, hH.eigenvalues j ∉ S → (hH.eigenvalues j : ℂ) ∉ Metric.closedBall c R) →
    Encircles hH (circleMap c R) 0 (2 * Real.pi) S

/-- JRS07's condition (iii) at one `s`: a band `σ(H) ∩ [lo, hi]` (JRS07's `b₋`, `b₊`) bordered by
gaps. The circle on the diameter `[lo, hi]` circles the band and no other spectrum. The band may be
empty; JRS07 require it to be nonempty, which is not needed here. -/
def BandEncircles (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (lo hi : ℝ), lo < hi →
    (∀ j, hH.eigenvalues j ≠ lo ∧ hH.eigenvalues j ≠ hi) →
    Encircles hH (circleMap (((lo + hi) / 2 : ℝ) : ℂ) ((hi - lo) / 2)) 0 (2 * Real.pi) (Icc lo hi)

/-- JRS07 Eq. (5), at one point `s`: for a family `P` of idempotents on a set `I` that is
differentiable at `s` within `I`, `Ṗ = P Ṗ Q + Q Ṗ P` with `Q = 1 - P`. Here `I` is any set on which
the derivative at `s` is unique: an interval with `s` at an endpoint, or a neighbourhood of `s`. The
derivative lives in the normed algebra `A`, which may be the bounded operators on a Hilbert space
or matrices under any algebra norm. The family need not be orthogonal, or come from a resolvent. -/
def OffDiagonal (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : Prop :=
  ∀ (I : Set ℝ) (P : ℝ → A) (P' : A) (s : ℝ), s ∈ I → UniqueDiffWithinAt ℝ I s →
    (∀ t ∈ I, P t * P t = P t) → HasDerivWithinAt P P' I s →
    P' = P s * P' * (1 - P s) + (1 - P s) * P' * P s

/-- Everything item `RIESZ` proves. `ι` indexes the matrices; `A` is the algebra of Eq. (5). -/
def Statement (ι A : Type*) [Fintype ι] [DecidableEq ι] [NormedRing A] [NormedAlgebra ℝ A] : Prop :=
  RieszProjection ι ∧ CircleEncircles ι ∧ BandEncircles ι ∧ OffDiagonal A

end QCertBench.RIESZ
