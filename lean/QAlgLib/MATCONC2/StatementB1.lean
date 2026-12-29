import Mathlib.Probability.IdentDistrib
import QAlgLib.MATCONC.Statement

/-!
# MATCONC2: the concentration inequalities of Liu et al., Appendix B1 (statement)

Item `MATCONC2` (`items/MATCONC2/ITEM.md`), part (c) of library block `matconc` of family `USYN`
(wave 12). This file has Facts 1–3 of Appendix B1; the tools of Appendix B2 are in
`StatementB2.lean`. This file defines and states; it proves nothing.

## Source (formulas checked on rendered pages, 2026-12-08)

`Liu26`: Liu et al., arXiv:2610.18589v1, Appendix B1, p. 15. `‖·‖` is the operator norm and `‖·‖_F` the
unnormalized Frobenius norm (p. 3). The paper cites the three facts and does not prove them.

* **Fact 1** (Hanson–Wright, cited to Rudelson and Vershynin, arXiv:1306.2872v3, Theorem 1.1): for `σ`
  uniform on `{±1}^N`, `A ∈ ℝ^{N×N}` and all `t ≥ 0`,
  `Pr(|σᵀAσ − tr A| > t) ≤ 2 exp(−c min{t²/‖A‖_F², t/‖A‖})`.
* **Fact 2** (matrix Rademacher series, cited to Tropp's monograph arXiv:1501.01571, Theorem 4.1.1,
  numbered 5.1.1 in the arXiv HTML rendering): for
  fixed `B_y ∈ ℂ^{d₁×d₂}`, independent Rademacher signs `τ_y` and
  `v = max{‖∑_y B_yB_y†‖, ‖∑_y B_y†B_y‖}`, `Pr(‖∑_y τ_yB_y‖ ≥ t) ≤ (d₁ + d₂)e^{−t²/(2v)}`. It is the
  inequality of item MATCONC (Yuan–Zhang–Zi Lemma II.4).
* **Fact 3** (decoupling, cited to de la Peña and Montgomery-Smith, Ann. Probab. 23 (1995),
  arXiv:math/9309211, and to de la Peña and Giné's book, Theorem 3.4.1): let `τ` be a vector of independent
  random variables, `τ'` an independent copy of it, and `f_yz` measurable maps into a separable Banach
  space. There is an absolute constant `C_dec` such that for all `t > 0`,
  `Pr(‖∑_{y≠z} f_yz(τ_y, τ_z)‖ > t) ≤ C_dec Pr(C_dec ‖∑_{y≠z} f_yz(τ_y, τ'_z)‖ > t)`.

## Modeling choices (reading choices in `ITEM.md`)

* **Constants** (R6): `c > 0` and `C_dec > 0` are absolute: they are chosen before `N`, `A`, the index
  set, the variables, the maps, the Banach space and `t`. The paper does not introduce `c`; in the cited
  theorem it is an absolute constant.
* **`σ` uniform on `{±1}^N`** (R7) is a family of independent Rademacher variables
  (`MATCONC.IsRademacherFamily`) with `N = |ι|`. `‖A‖_F²` is `frobSq A = ∑_{i,j} A_ij²`, and `‖A‖` is the
  operator norm `ℓ² → ℓ²` of a real matrix. For `A = 0` the printed bound divides by `0`; in Lean it
  reads `Pr ≤ 2`, which is trivial.
* **Fact 2** (R8) is `MATCONC.LemmaII4`, for `t ≥ 0` and `d₁, d₂ ≥ 1`, as in that item. The paper prints
  no range of `t`, and for `t < 0` the bound can fail (one `1 × 1` matrix `(1)`, `t = −10`).
* **Fact 3** (R9): a finite index set; all `τ_y` take values in one measurable space `S`, as in the cited
  theorem, and need not have the same law. "An independent copy" is: `τ'` has the same joint law as `τ`
  and is independent of `τ`. A Banach space is a complete normed space over `ℝ`; separable is
  `SecondCountableTopology`. `∑_{y≠z}` runs over the ordered pairs with `y ≠ z`
  (`Finset.univ.offDiag`). The events are `> t`, as printed; the cited papers state them with `≥ t`
  and state neither the measurability of `f_yz` nor the separability, which come from Liu et al.
-/

namespace QAlgLib.MATCONC2

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

universe u₁ u₂ u₃ u₄

/-- The square `‖A‖_F² = ∑_{i,j} A_ij²` of the unnormalized Frobenius norm of a real matrix. -/
def frobSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- **`Liu26` Fact 1** (Hanson–Wright for signs): there is an absolute constant `c > 0` such that for `σ`
uniform on `{±1}^N`, every `A ∈ ℝ^{N×N}` and every `t ≥ 0`,
`Pr(|σᵀAσ − tr A| > t) ≤ 2 exp(−c min{t²/‖A‖_F², t/‖A‖})`. -/
def HansonWright : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type u₁) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι : Type u₂) [Fintype ι] [DecidableEq ι] (σ : ι → Ω → ℝ), MATCONC.IsRademacherFamily P σ →
      ∀ (A : Matrix ι ι ℝ) (t : ℝ), 0 ≤ t →
        P.real {ω | t < |(fun i => σ i ω) ⬝ᵥ (A *ᵥ fun i => σ i ω) - A.trace|} ≤
          2 * Real.exp (-(c * min (t ^ 2 / frobSq A) (t / ‖A‖)))

/-- **`Liu26` Fact 2** (matrix Rademacher series): the inequality of item MATCONC. -/
def RademacherSeries : Prop := MATCONC.LemmaII4.{u₁, u₂, u₃, u₄}

/-- **`Liu26` Fact 3** (decoupling): there is an absolute constant `C > 0` such that for every finite
vector `τ` of independent random variables with values in `S`, every independent copy `τ'` of `τ`, all
measurable `f_yz : S × S → E` into a separable Banach space and every `t > 0`,
`Pr(‖∑_{y≠z} f_yz(τ_y, τ_z)‖ > t) ≤ C · Pr(C ‖∑_{y≠z} f_yz(τ_y, τ'_z)‖ > t)`. -/
def Decoupling : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type u₁) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ι : Type u₂) [Fintype ι] [DecidableEq ι] (S : Type u₃) [MeasurableSpace S]
      (τ τ' : ι → Ω → S), (∀ y, Measurable (τ y)) → (∀ y, Measurable (τ' y)) →
      iIndepFun τ P → IdentDistrib (fun ω y => τ' y ω) (fun ω y => τ y ω) P P →
      IndepFun (fun ω y => τ y ω) (fun ω y => τ' y ω) P →
      ∀ (E : Type u₄) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
        (f : ι → ι → S × S → E), (∀ y z, Measurable (f y z)) →
        ∀ t : ℝ, 0 < t →
          P.real {ω | t < ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ q.2 ω)‖} ≤
            C * P.real {ω | t < C * ‖∑ q ∈ Finset.univ.offDiag, f q.1 q.2 (τ q.1 ω, τ' q.2 ω)‖}

/-- **The target, Appendix B1**: `Liu26` Facts 1–3. -/
structure StatementB1 : Prop where
  /-- Fact 1, Hanson–Wright. -/
  hansonWright : HansonWright.{u₁, u₂}
  /-- Fact 2, the matrix Rademacher series. -/
  rademacherSeries : RademacherSeries.{u₁, u₂, u₃, u₄}
  /-- Fact 3, decoupling. -/
  decoupling : Decoupling.{u₁, u₂, u₃, u₄}

end

end QAlgLib.MATCONC2
