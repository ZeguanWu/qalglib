import QCertBench.SSOTIME.Model

/-!
# SSOTIME: the evolution-time bounds of SSO19, Eqs. (9), (12), (26)–(35) (statement)

Item `SSOTIME` (`items/SSOTIME/ITEM.md`), library block `ssotime` (wave 10), family `SSOQLSP`. The definitions are in
`QCertBench.SSOTIME.Model` (and item `SSOHAM`'s frozen `QCertBench.SSOHAM.Model`), whose header quotes the source and
records the model. This file states; it proves nothing. `QCertBench.SSOTIME.Main` proves `statement : Statement`.

## Source

SSO19 = arXiv:1805.10549v2, p. 3 and Supp. p. 7 (quoted in `Model.lean`); the steps (27)–(28) follow "It is then
possible to show", and the integrals (30), (34) are given without their computation (issue SSO-8).

## What is stated (each point is a reading choice in `ITEM.md`)

`Statement := UniformTime ∧ Times ∧ RiemannParts ∧ UnimodalSum ∧ InvGapSum ∧ Integrals ∧ TimeBounds ∧ StepSize ∧
MainBounds`.
* `UniformTime` (p. 3): for `τ > 0`, `uniformTime τ` is a probability measure carried by `[0, τ]`, its averages are
  `τ⁻¹ ∫₀^τ` (item `RANDDEPHASE`'s form), and `⟨t⟩ = τ/2`.
* `Times`, the block's (1) (p. 3, Eqs. (26), (32)): `⟨t^j⟩ = π/Δ*(s^j)`, resp. `π/√Δ*(s^j)`;
  `T = π ∑_{j=1}^q 1/Δ*(s^j)`, resp. `π ∑ 1/√Δ*(s^j)`; `T` is the expected total time of the independent draws; almost
  every run has every `t^j ∈ [0, τ_j]`, every such run has total time at most `2T`, and `∑_j τ_j = 2T` is the largest.
* `RiemannParts`, Eqs. (27)–(28) for a general `f` on a grid `a + jδ` (monotone part, antitone part).
* `UnimodalSum`, Eq. (29) for a general nonnegative `f` that increases on `[a, m]` and decreases on `[m, b]`, any
  `q ≥ 1` (the index `r` of (27)–(28) may be `0` or `q`; issue SSO-8).
* `InvGapSum`, the block's (2): (29) and (33) for `1/Δ*(s(v))` and `1/√Δ*(s(v))`, with the second terms
  `2(κ² + 1)` and `2√(κ² + 1)`.
* `Integrals`, the block's (3): (30) and (34), both the change of variable and the value.
* `TimeBounds`, the block's (4): (31) and (35), for every `q ≥ 1` with the grid spacing `δ = (v_b − v_a)/q`
  (issue SSO-9).
* `StepSize`: SSO19's "`δ = Θ(ε/log(κ))` and `q = Θ(log²(κ)/ε)`" (Supp. p. 7) with explicit constants and
  `log(12κ)` (issue SSO-4), for `q = ⌈4(L*)²/ε⌉`.
* `MainBounds`, the block's (5): (9) `T₁ ≤ 200κ² log(12κ)/ε` and (12) `T₂ ≤ 200κ log(12κ)/ε` for every `κ ≥ 1`,
  `0 < ε < 1`, `q = ⌈4(L*)²/ε⌉`; `log(12κ)` in place of the printed `log κ`, which is `0` at `κ = 1` (issue SSO-4).
  The grid of these times is item `SSOHAM`'s (`sGridq κ (qSteps κ ε) = sGrid κ ε`).

Auto-approved (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.SSOTIME

open MeasureTheory Set
open QCertBench.SSOHAM (gapStar sNat va vb vM qSteps delta sGrid)

noncomputable section

/-- **p. 3, the uniform time**: for `τ > 0`, `uniformTime τ` is a probability measure, `[0, τ]` has full measure, the
average of any function is `τ⁻¹ ∫₀^τ` (item `RANDDEPHASE`'s `randEvol` averages this way), and the mean is
`⟨t⟩ = τ/2`. -/
def UniformTime : Prop :=
  ∀ τ : ℝ, 0 < τ →
    IsProbabilityMeasure (uniformTime τ) ∧
    uniformTime τ (Icc 0 τ)ᶜ = 0 ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E),
      ∫ t, f t ∂(uniformTime τ) = τ⁻¹ • ∫ t in (0 : ℝ)..τ, f t) ∧
    meanTime τ = τ / 2

/-- **The block's (1)** (p. 3; Eqs. (26), (32)): for `κ ≥ 1` and any `q`,
* `⟨t^j⟩ = π/Δ*(s^j)` for the first algorithm and `π/√Δ*(s^j)` for the second (p. 3);
* `T = π ∑_{j=1}^q 1/Δ*(s^j)` (26) and `T = π ∑_{j=1}^q 1/√Δ*(s^j)` (32);
* `T` is the expectation of the total evolution time `∑_j t^j` over the independent draws;
* almost every run has `t^j ∈ [0, τ_j]` for every `j`; every such run evolves for a total time at most `2T`
  ("in each run, the overall evolution time is always bounded by `2T`"), and `2T = ∑_j τ_j` is attained. -/
def Times : Prop :=
  ∀ (κ : ℝ) (q : ℕ), 1 ≤ κ →
    (∀ j, meanTime (tau1 κ q j) = Real.pi / gapStar κ (sGridq κ q j)) ∧
    (∀ j, meanTime (tau2 κ q j) = Real.pi / Real.sqrt (gapStar κ (sGridq κ q j))) ∧
    T1 κ q = Real.pi * ∑ j ∈ Finset.Icc 1 q, 1 / gapStar κ (sGridq κ q j) ∧
    T2 κ q = Real.pi * ∑ j ∈ Finset.Icc 1 q, 1 / Real.sqrt (gapStar κ (sGridq κ q j)) ∧
    ∫ t, ∑ j, t j ∂(timesLaw (tau1 κ q) q) = T1 κ q ∧
    ∫ t, ∑ j, t j ∂(timesLaw (tau2 κ q) q) = T2 κ q ∧
    (∀ᵐ t ∂(timesLaw (tau1 κ q) q), ∀ j : Finset.Icc 1 q, t j ∈ Icc 0 (tau1 κ q j)) ∧
    (∀ᵐ t ∂(timesLaw (tau2 κ q) q), ∀ j : Finset.Icc 1 q, t j ∈ Icc 0 (tau2 κ q j)) ∧
    (∀ t : Finset.Icc 1 q → ℝ, (∀ j : Finset.Icc 1 q, t j ∈ Icc 0 (tau1 κ q j)) → ∑ j, t j ≤ 2 * T1 κ q) ∧
    (∀ t : Finset.Icc 1 q → ℝ, (∀ j : Finset.Icc 1 q, t j ∈ Icc 0 (tau2 κ q j)) → ∑ j, t j ≤ 2 * T2 κ q) ∧
    ∑ j ∈ Finset.Icc 1 q, tau1 κ q j = 2 * T1 κ q ∧
    ∑ j ∈ Finset.Icc 1 q, tau2 κ q j = 2 * T2 κ q

/-- **Eqs. (27)–(28)** for a general `f` on the grid `x_j = a + jδ`, `δ > 0` (Supp. p. 7, asserted; issue SSO-8):
* (27) if `1 ≤ r` and `f` increases on `[a, x_r]`:
  `δ ∑_{j=1}^r f(x_j) ≤ ∫_a^{x_r − δ} f(x + δ) dx + δ f(x_r)`;
* (28) if `r + 1 ≤ q` and `f` decreases on `[x_{r+1}, x_q]`:
  `δ ∑_{j=r+1}^q f(x_j) ≤ δ f(x_{r+1}) + ∫_{x_{r+1}}^{x_q} f(x) dx`. -/
def RiemannParts : Prop :=
  ∀ (f : ℝ → ℝ) (a δ : ℝ) (r q : ℕ), 0 < δ →
    (1 ≤ r → MonotoneOn f (Icc a (a + r * δ)) →
      δ * ∑ j ∈ Finset.Icc 1 r, f (a + j * δ) ≤
        (∫ x in a..(a + r * δ) - δ, f (x + δ)) + δ * f (a + r * δ)) ∧
    (r + 1 ≤ q → AntitoneOn f (Icc (a + (r + 1 : ℕ) * δ) (a + q * δ)) →
      δ * ∑ j ∈ Finset.Icc (r + 1) q, f (a + j * δ) ≤
        δ * f (a + (r + 1 : ℕ) * δ) + ∫ x in (a + (r + 1 : ℕ) * δ)..(a + q * δ), f x)

/-- **Eq. (29)** for a general `f` (Supp. p. 7, asserted; issue SSO-8): for `q ≥ 1`, `a < b`, `δ = (b − a)/q`,
`m ∈ [a, b]` and `f ≥ 0` on `[a, b]` increasing on `[a, m]` and decreasing on `[m, b]`,
`∑_{j=1}^q f(a + jδ) ≤ (1/δ) ∫_a^b f + 2 f(m)`. -/
def UnimodalSum : Prop :=
  ∀ (f : ℝ → ℝ) (a m b : ℝ) (q : ℕ), 1 ≤ q → a < b → m ∈ Icc a b →
    (∀ x ∈ Icc a b, 0 ≤ f x) → MonotoneOn f (Icc a m) → AntitoneOn f (Icc m b) →
      ∑ j ∈ Finset.Icc 1 q, f (a + j * ((b - a) / q)) ≤ 1 / ((b - a) / q) * (∫ x in a..b, f x) + 2 * f m

/-- **The block's (2)**, Eqs. (29) and (33) (Supp. p. 7): for `κ ≥ 1`, `q ≥ 1` and `δ = (v_b − v_a)/q`,
`∑_{j=1}^q 1/Δ*(s^j) ≤ (1/δ) ∫_{v_a}^{v_b} dv/Δ*(s(v)) + 2/Δ*(s(v_M))`, whose second term is `2(κ² + 1)`, and the same
with `1/√Δ*`, whose second term is `2√(κ² + 1)`. -/
def InvGapSum : Prop :=
  ∀ (κ : ℝ) (q : ℕ), 1 ≤ κ → 1 ≤ q →
    ∑ j ∈ Finset.Icc 1 q, 1 / gapStar κ (sGridq κ q j) ≤
      1 / deltaq κ q * (∫ v in va κ..vb κ, 1 / gapStar κ (sNat κ v)) + 2 / gapStar κ (sNat κ (vM κ)) ∧
    2 / gapStar κ (sNat κ (vM κ)) = 2 * (κ ^ 2 + 1) ∧
    ∑ j ∈ Finset.Icc 1 q, 1 / Real.sqrt (gapStar κ (sGridq κ q j)) ≤
      1 / deltaq κ q * (∫ v in va κ..vb κ, 1 / Real.sqrt (gapStar κ (sNat κ v))) +
        2 / Real.sqrt (gapStar κ (sNat κ (vM κ))) ∧
    2 / Real.sqrt (gapStar κ (sNat κ (vM κ))) = 2 * Real.sqrt (κ ^ 2 + 1)

/-- **The block's (3)**, Eqs. (30) and (34) (Supp. p. 7): for `κ ≥ 1`,
`∫_{v_a}^{v_b} dv/Δ*(s(v)) = ∫_0^1 ds √2/[(1 − s)² + (s/κ)²]^{3/2} = √2κ(1 + κ)` and
`∫_{v_a}^{v_b} dv/√Δ*(s(v)) = ∫_0^1 ds √2/((1 − s)² + (s/κ)²) = πκ/√2`. -/
def Integrals : Prop :=
  ∀ κ : ℝ, 1 ≤ κ →
    ∫ v in va κ..vb κ, 1 / gapStar κ (sNat κ v) =
      ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s ^ ((3 : ℝ) / 2) ∧
    ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s ^ ((3 : ℝ) / 2) = Real.sqrt 2 * κ * (1 + κ) ∧
    ∫ v in va κ..vb κ, 1 / Real.sqrt (gapStar κ (sNat κ v)) =
      ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s ∧
    ∫ s in (0 : ℝ)..1, Real.sqrt 2 / gapStar κ s = Real.pi * κ / Real.sqrt 2

/-- **The block's (4)**, Eqs. (31) and (35) (Supp. p. 7): for `κ ≥ 1`, `q ≥ 1` and the grid spacing
`δ = (v_b − v_a)/q` (issue SSO-9), `T₁ ≤ π[√2κ(1 + κ)/δ + 2(κ² + 1)]` and `T₂ ≤ π[πκ/(√2δ) + 2√(κ² + 1)]`. -/
def TimeBounds : Prop :=
  ∀ (κ : ℝ) (q : ℕ), 1 ≤ κ → 1 ≤ q →
    T1 κ q ≤ Real.pi * (Real.sqrt 2 * κ * (1 + κ) / deltaq κ q + 2 * (κ ^ 2 + 1)) ∧
    T2 κ q ≤ Real.pi * (Real.pi * κ / (Real.sqrt 2 * deltaq κ q) + 2 * Real.sqrt (κ ^ 2 + 1))

/-- **"`δ = Θ(ε/log(κ))` and `q = Θ(log²(κ)/ε)`"** (Supp. p. 7; p. 3) with explicit constants, for
`q = ⌈4(L*)²/ε⌉`, `κ ≥ 1`, `0 < ε < 1` and `log(12κ)` in place of `log κ` (issue SSO-4):
`8 log²(12κ)/ε ≤ q ≤ 9 log²(12κ)/ε` and `ε/(18 log(12κ)) ≤ δ ≤ ε/(4√2 log(12κ))`. -/
def StepSize : Prop :=
  ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε → ε < 1 →
    8 * Real.log (12 * κ) ^ 2 / ε ≤ (qSteps κ ε : ℝ) ∧
    (qSteps κ ε : ℝ) ≤ 9 * Real.log (12 * κ) ^ 2 / ε ∧
    ε / (18 * Real.log (12 * κ)) ≤ deltaq κ (qSteps κ ε) ∧
    deltaq κ (qSteps κ ε) ≤ ε / (4 * Real.sqrt 2 * Real.log (12 * κ))

/-- **The block's (5)**, Eqs. (9) and (12) (p. 3; Supp. p. 7): for `κ ≥ 1`, `0 < ε < 1` and `q = ⌈4(L*)²/ε⌉`, on
item `SSOHAM`'s grid (`deltaq κ q = delta κ ε`, `sGridq κ q = sGrid κ ε`),
`T₁ ≤ 200 κ² log(12κ)/ε` and `T₂ ≤ 200 κ log(12κ)/ε` (the explicit constant and `log(12κ)` are ours, issue SSO-4). -/
def MainBounds : Prop :=
  ∀ κ ε : ℝ, 1 ≤ κ → 0 < ε → ε < 1 →
    deltaq κ (qSteps κ ε) = delta κ ε ∧
    (∀ j, sGridq κ (qSteps κ ε) j = sGrid κ ε j) ∧
    T1 κ (qSteps κ ε) ≤ 200 * κ ^ 2 * Real.log (12 * κ) / ε ∧
    T2 κ (qSteps κ ε) ≤ 200 * κ * Real.log (12 * κ) / ε

/-- The statement of item `SSOTIME` (library block `ssotime`). -/
def Statement : Prop :=
  UniformTime ∧ Times ∧ RiemannParts ∧ UnimodalSum ∧ InvGapSum ∧ Integrals ∧ TimeBounds ∧ StepSize ∧
    MainBounds

end

end QCertBench.SSOTIME
