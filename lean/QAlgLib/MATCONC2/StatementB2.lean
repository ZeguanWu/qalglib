import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Distributions.Binomial

/-!
# MATCONC2: the concentration inequalities of Liu et al., Appendix B2 (statement)

Item `MATCONC2` (`items/MATCONC2/ITEM.md`), part (c) of library block `matconc` of family `USYN`
(wave 12). This file has the tools of Appendix B2 (matrix Bernstein, scalar Chernoff); those of
Appendix B1 (Facts 1–3) are in `StatementB1.lean`. This file defines and states; it proves nothing.

## Source (formulas checked on rendered pages, 2026-12-08)

`Liu26`: Liu et al., arXiv:2610.18589v1, Appendix B2, proof of Lemma 6, pp. 15–16. Logarithms are
natural and `‖·‖` is the operator norm (p. 3).

* **Matrix Bernstein**, p. 15, cited to [42] = `Tro12` (J. A. Tropp, *User-friendly tail bounds for
  sums of random matrices*, arXiv:1004.4389v7) without a theorem number. For independent mean-zero
  Hermitian `Z_p ∈ ℂ^{N×N}` with `‖Z_p‖ ≤ R` almost surely and `v = ‖∑_p E Z_p²‖`, for every `t > 0`:
  `Pr(‖∑_p Z_p‖ > t) ≤ 2N exp(−t²/(2(v + Rt/3)))`. The matching theorem of `Tro12` is Theorem 1.6
  (p. 5) with `d₁ = d₂ = N` (event `≥ t`), which Tropp derives from Theorem 1.4 = Theorem 6.1(ii) by
  the self-adjoint dilation (Remark 6.3, pp. 24–25).
* **Its second form**, p. 15: for `u > 0`, `t = √(2vu) + (2/3)Ru` satisfies `t² ≥ 2u(v + Rt/3)`, hence
  `Pr(‖∑_p Z_p‖ > √(2vu) + (2/3)Ru) ≤ 2N e^{−u}`. This is the form used on p. 16.
* **Scalar Chernoff**, p. 16, named without a formula or a citation: a Binomial(`D`, `1/s`) variable is
  at most `m₀ = D/s + √(2Dℓ/s) + ℓ` except with probability `e^{−ℓ}`. It is the case `d = 1` of
  `Tro12` Theorem 6.1(ii) for the centered Bernoulli summands (R5).

## Modeling choices (reading choices in `ITEM.md`)

* **Expectation** (R2): `expect P X` is taken entry by entry.
* **Random matrices** (R3): `IsBernsteinFamily P Z R`, on any probability space and for any finite index
  set: each `Z_p` is measurable and Hermitian, the family is independent, has mean zero, and
  `‖Z_p‖ ≤ R` almost surely. `N = |n|`; `N = 0` is allowed (both sides are then `0`).
* **Degenerate cases** (R4): at `v + Rt/3 = 0` the printed bound divides by `0`; in Lean it then reads
  `Pr ≤ 2N`, which is trivial. The second form assumes `0 ≤ R`, implicit in the source because `R`
  bounds norms: with no summands and `R < 0` it is false (`Sanity.lean`). At `v = R = 0` the threshold
  of the second form is `0`, outside the printed derivation (`t > 0`); the claim is kept, and it holds
  because then every `Z_p` is `0` almost surely.
* **Binomial variable** (R5): `X` has the law `Bin(D, p)` of Mathlib with `p = 1/s`, for an integer
  `s ≥ 1` as in Lemma 6, every `D` and every real `ℓ ≥ 0` (in Lemma 6, `ℓ = log(8Ns/δ) > 0`).
-/

namespace QAlgLib.MATCONC2

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u₁ u₂ u₃

/-- The expectation `E X` of a random matrix, entry by entry. -/
def expect {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : Type*} (X : Ω → Matrix n n ℂ) :
    Matrix n n ℂ :=
  Matrix.of fun i j => ∫ ω, X ω i j ∂P

/-- The hypotheses of the matrix Bernstein inequality (`Liu26` p. 15): the `Z_p` are independent,
mean-zero random Hermitian matrices with `‖Z_p‖ ≤ R` almost surely. -/
structure IsBernsteinFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι n : Type*} [Fintype n]
    [DecidableEq n] (Z : ι → Ω → Matrix n n ℂ) (R : ℝ) : Prop where
  measurable : ∀ p, Measurable (Z p)
  indep : iIndepFun Z P
  hermitian : ∀ p ω, (Z p ω).IsHermitian
  mean_zero : ∀ p, expect P (Z p) = 0
  norm_le : ∀ p, ∀ᵐ ω ∂P, ‖Z p ω‖ ≤ R

/-- The variance parameter `v = ‖∑_p E Z_p²‖` (`Liu26` p. 15; `σ²` in `Tro12` Theorem 6.1). -/
def matVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι n : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] (Z : ι → Ω → Matrix n n ℂ) : ℝ :=
  ‖∑ p, expect P fun ω => Z p ω ^ 2‖

/-- **Matrix Bernstein inequality** (`Liu26` p. 15; `Tro12` Theorem 1.6 with `d₁ = d₂ = N`): for every
`t > 0`, `Pr(‖∑_p Z_p‖ > t) ≤ 2N exp(−t²/(2(v + Rt/3)))`. -/
def MatrixBernstein : Prop :=
  ∀ (Ω : Type u₁) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι : Type u₂) [Fintype ι] (n : Type u₃) [Fintype n] [DecidableEq n]
    (Z : ι → Ω → Matrix n n ℂ) (R : ℝ), IsBernsteinFamily P Z R →
    ∀ t : ℝ, 0 < t →
      P.real {ω | t < ‖∑ p, Z p ω‖} ≤
        2 * (Fintype.card n : ℝ) * Real.exp (-(t ^ 2 / (2 * (matVar P Z + R * t / 3))))

/-- **Second form of the matrix Bernstein inequality** (`Liu26` p. 15, used on p. 16): for every
`u > 0`, `Pr(‖∑_p Z_p‖ > √(2vu) + (2/3)Ru) ≤ 2N e^{−u}`. -/
def MatrixBernsteinTail : Prop :=
  ∀ (Ω : Type u₁) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι : Type u₂) [Fintype ι] (n : Type u₃) [Fintype n] [DecidableEq n]
    (Z : ι → Ω → Matrix n n ℂ) (R : ℝ), 0 ≤ R → IsBernsteinFamily P Z R →
    ∀ u : ℝ, 0 < u →
      P.real {ω | √(2 * matVar P Z * u) + 2 / 3 * R * u < ‖∑ p, Z p ω‖} ≤
        2 * (Fintype.card n : ℝ) * Real.exp (-u)

/-- **Scalar Chernoff bound** (`Liu26` p. 16): a Binomial(`D`, `1/s`) variable exceeds
`m₀ = D/s + √(2Dℓ/s) + ℓ` with probability at most `e^{−ℓ}`. -/
def BinomialChernoff : Prop :=
  ∀ (Ω : Type u₁) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D s : ℕ), 1 ≤ s → ∀ p : unitInterval, (p : ℝ) = 1 / s →
    ∀ X : Ω → ℕ, HasLaw X (binomial D p) P → ∀ ℓ : ℝ, 0 ≤ ℓ →
      P.real {ω | (D : ℝ) / s + √(2 * D * ℓ / s) + ℓ < X ω} ≤ Real.exp (-ℓ)

/-- **The target, Appendix B2**: matrix Bernstein in both printed forms, and the scalar Chernoff
bound. -/
structure StatementB2 : Prop where
  /-- Matrix Bernstein, first form (p. 15). -/
  bernstein : MatrixBernstein.{u₁, u₂, u₃}
  /-- Matrix Bernstein, second form (p. 15). -/
  bernsteinTail : MatrixBernsteinTail.{u₁, u₂, u₃}
  /-- The scalar Chernoff bound (p. 16). -/
  chernoff : BinomialChernoff.{u₁}

end

end QAlgLib.MATCONC2
