import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Independence.Basic

/-!
# MATCONC: the rectangular matrix Rademacher series, and Hoeffding for Rademacher sums (statement)

Item `MATCONC` (`items/MATCONC/ITEM.md`), parts (a) and (b) of library block `matconc` of family
`USYN` (wave 12). This file defines and states; it proves nothing. `QAlgLib.MATCONC.Main` proves
`statement : Statement`.

## Sources (formulas checked on rendered pages, 2026-12-08)

* `YZZ26`: P. Yuan, S. Zhang, W. Zi, *Quantum circuits for general unitaries: improved T-count via
  block flattening and dilation*, arXiv:2608.17846v2: **Lemma II.4** with **Eqs. (10)–(11)**, p. 3
  (cited there to `Tro12`), and **Eqs. (20)–(21)**, pp. 3–4, in the proof of Lemma III.1 (Hoeffding's
  inequality, used there without a citation). Notation, p. 2: "we denote its operator norm by
  `‖A‖ := max_{‖x‖₂=1} ‖Ax‖₂`. A Rademacher random variable `ζ` is a random variable such that
  `Pr{ζ = 1} = Pr{ζ = −1} = 1/2`."
* `Tro12`: J. A. Tropp, *User-friendly tail bounds for sums of random matrices*,
  arXiv:1004.4389v7, **Theorem 1.5** (p. 5) = **Corollary 4.2** (p. 15).

YZZ26 Lemma II.4, as printed: "(Rectangular matrix Rademacher series, [31]). Consider a finite
sequence `{B_ℓ}` of fixed matrices in `ℂ^{d₁×d₂}`, and let `{γ_ℓ}` be a finite sequence of
independent Rademacher random variables. Define the variance parameter
`σ² := max{‖∑_ℓ B_ℓ B_ℓ†‖, ‖∑_ℓ B_ℓ† B_ℓ‖}`. (10) Then, for every `t ≥ 0`,
`Pr{‖∑_ℓ γ_ℓ B_ℓ‖ ≥ t} ≤ (d₁ + d₂) · exp(−t²/(2σ²))`. (11)" Tropp's Corollary 4.2 has the same
bound, for standard normal and for Rademacher variables.

YZZ26, proof of Lemma III.1: for `(UD₂H_d)_{pq} = ∑_ℓ ξ_ℓ c_ℓ` with independent Rademacher `ξ_ℓ`,
`∑_ℓ |c_ℓ|² = 1/d` (17), `u_ℓ = Re c_ℓ` and `v_ℓ = Im c_ℓ`, "Combined with Hoeffding's inequality,
this implies `Pr{|Re(UD₂H_d)_{pq}| ≥ t} ≤ 2 exp(−dt²/2)`, (20)
`Pr{|Im(UD₂H_d)_{pq}| ≥ t} ≤ 2 exp(−dt²/2)`, (21) for all `t ≥ 0`."

## Modeling choices (reading choices R1–R7 in `ITEM.md`)

* **Scope** (R1): the block's parts (a) and (b). Part (c) is a later item. The standard normal half of
  Tropp's Corollary 4.2 is not stated: YZZ26's lemma is for Rademacher variables only.
* **Random variables** (R2): `IsRademacherFamily P γ` on any probability space `(Ω, P)`, for a finite
  index set `ι`: each `γ_ℓ` is measurable and equals `1` and `−1` with probability `1/2` each (YZZ26
  p. 2), and the family is independent (`iIndepFun`).
* **Matrices** (R3): `B_ℓ ∈ ℂ^{d₁×d₂}` has rows indexed by a finite type `m` with `d₁ = |m|` and
  columns by `n` with `d₂ = |n|`, both nonempty (`d₁, d₂ ≥ 1`). `‖·‖` is the operator norm
  `ℓ² → ℓ²` (YZZ26 p. 2; `Tro12` §2.1: "the associated operator norm").
* **`σ² = 0`** (R4): then every `B_ℓ` is `0` and the right side of (11) as printed divides by `0`. In
  Lean `t²/0 = 0`, so the claim reads `Pr ≤ d₁ + d₂` there, which is trivially true. No hypothesis
  `σ² > 0` is added.
* **Hoeffding** (R5): in the form of (20)–(21), where an upper bound `s` (there `1/d`) replaces the sum
  of the squared coefficients `∑_ℓ u_ℓ²`. At `s = ∑_ℓ u_ℓ²` it is the block's form (b), with the `t ≥ 0`
  that the block's text leaves out, and at `s = 1/d` the right side is `2 exp(−dt²/2)`. At `s = 0` (so
  `u = 0`) it reads `Pr ≤ 2`, as in R4.
-/

namespace QAlgLib.MATCONC

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u₁ u₂ u₃ u₄

/-- `γ` is a family of **independent Rademacher random variables** under `P`: each `γ ℓ` is
measurable and takes the values `1` and `−1` with probability `1/2` each, and the family is
independent. -/
structure IsRademacherFamily {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*}
    (γ : ι → Ω → ℝ) : Prop where
  measurable : ∀ ℓ, Measurable (γ ℓ)
  indep : iIndepFun γ P
  prob_one : ∀ ℓ, P.real {ω | γ ℓ ω = 1} = 1 / 2
  prob_neg_one : ∀ ℓ, P.real {ω | γ ℓ ω = -1} = 1 / 2

/-- **YZZ26 Eq. (10)**: the variance parameter `σ² = max{‖∑_ℓ B_ℓ B_ℓ†‖, ‖∑_ℓ B_ℓ† B_ℓ‖}`. -/
def varianceParam {ι m n : Type*} [Fintype ι] [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (B : ι → Matrix m n ℂ) : ℝ :=
  max ‖∑ ℓ, B ℓ * (B ℓ)ᴴ‖ ‖∑ ℓ, (B ℓ)ᴴ * B ℓ‖

/-- **YZZ26 Lemma II.4** (Eqs. (10)–(11); `Tro12` Theorem 1.5 = Corollary 4.2, Rademacher case): for
fixed `B_ℓ ∈ ℂ^{d₁×d₂}`, independent Rademacher `γ_ℓ` and every `t ≥ 0`,
`Pr{‖∑_ℓ γ_ℓ B_ℓ‖ ≥ t} ≤ (d₁ + d₂) exp(−t²/(2σ²))`. -/
def LemmaII4 : Prop :=
  ∀ (Ω : Type u₁) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι : Type u₂) [Fintype ι] (m : Type u₃) [Fintype m] [DecidableEq m] [Nonempty m]
    (n : Type u₄) [Fintype n] [DecidableEq n] [Nonempty n]
    (B : ι → Matrix m n ℂ) (γ : ι → Ω → ℝ), IsRademacherFamily P γ →
    ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ ‖∑ ℓ, γ ℓ ω • B ℓ‖} ≤
        ((Fintype.card m : ℝ) + Fintype.card n) * Real.exp (-(t ^ 2 / (2 * varianceParam B)))

/-- **Hoeffding's inequality for Rademacher sums**, in the form of YZZ26 Eqs. (20)–(21): for real
`u_ℓ` with `∑_ℓ u_ℓ² ≤ s`, independent Rademacher `ξ_ℓ` and every `t ≥ 0`,
`Pr{|∑_ℓ ξ_ℓ u_ℓ| ≥ t} ≤ 2 exp(−t²/(2s))`. -/
def RademacherHoeffding : Prop :=
  ∀ (Ω : Type u₁) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ι : Type u₂) [Fintype ι] (ξ : ι → Ω → ℝ), IsRademacherFamily P ξ →
    ∀ (u : ι → ℝ) (s : ℝ), ∑ ℓ, u ℓ ^ 2 ≤ s →
    ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |∑ ℓ, ξ ℓ ω * u ℓ|} ≤ 2 * Real.exp (-(t ^ 2 / (2 * s)))

/-- **The target**: parts (a) and (b) of block `matconc`. -/
structure Statement : Prop where
  /-- Part (a): YZZ26 Lemma II.4. -/
  lemmaII4 : LemmaII4.{u₁, u₂, u₃, u₄}
  /-- Part (b): Hoeffding's inequality as used for YZZ26 Eqs. (20)–(21). -/
  hoeffding : RademacherHoeffding.{u₁, u₂}

end

end QAlgLib.MATCONC
