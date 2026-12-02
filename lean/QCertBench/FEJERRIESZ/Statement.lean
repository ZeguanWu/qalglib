import Mathlib

/-!
# FEJERRIESZ: the Fejér–Riesz factorization (statement)

Item `FEJERRIESZ` (`items/FEJERRIESZ/ITEM.md`), library block `fejerriesz` (family QSP). This file
defines and states; it proves nothing. `QCertBench.FEJERRIESZ.Main` proves `statement : Statement`.

## Source

D. Motlagh, N. Wiebe, *Generalized quantum signal processing*, arXiv:2308.01501v2 (library source
`MW23`, registry key `arxiv:2308.01501`), **Theorem 4 and its proof**, pp. 6–7, checked on the
rendered pages (2026-11-10).

* **Theorem 4** (p. 6). `∀P ∈ ℂ[x]`: `∀x ∈ 𝕋, |P(x)|² ≤ 1` (29) `⟺`
  `∃Q ∈ ℂ[x] s.t. deg(P) = deg(Q) ∧ ∀x ∈ 𝕋, |P(x)|² + |Q(x)|² = 1` (30).
* **Proof of "⟹"** (pp. 6–7). `T(θ) = |P(e^{iθ})|²` (33); `H = 1 − T` is a nonnegative
  trigonometric polynomial "of degree `deg(P)`", and "it remains to show there exists `Q` a
  polynomial of degree `deg(P)` such that `H(θ) = |Q(e^{iθ})|²`". With `d = deg(P)`,
  `H(θ) = e^{−idθ}R(e^{iθ})` (34) for a polynomial `R` "of degree `2d`"; `H = H*` makes `R`
  self-inversive (35); its roots are on the unit circle or come in pairs `(wᵢ, 1/wᵢ*)`, and
  `(e^{iθ} − wᵢ)(e^{iθ} − 1/wᵢ*) = −(e^{iθ}/wᵢ*)|e^{iθ} − wᵢ|²` turns each pair into a factor
  `|e^{iθ} − wᵢ|²` (36)–(37); the roots on the circle have even multiplicity (the local form of an
  analytic function near a zero), so the rest is `|Ĝ(e^{iθ})|²` (38)–(40); `Q = GĜ` (41)–(42) and
  "`deg(Q) = m + d − m = d = deg(P)`" (44).

## Statement (each point is a reading choice in `ITEM.md`)

* `FejerRiesz` (block `fejerriesz`): a trigonometric polynomial
  `H(θ) = ∑_{|k| ≤ d} h_k e^{ikθ}` (`trigPoly`) that is real and `≥ 0` for every real `θ` is
  `|Q(e^{iθ})|²` for a polynomial `Q` of degree at most `d`. MW23's argument after "it remains to
  show" uses only that `H` is such a polynomial (R1).
* `Complement`: the case MW23 proves, `H = 1 − |P|²`: if `|P|² ≤ 1` on the unit circle, there is
  `Q` with `deg(Q) ≤ deg(P)` and `|P|² + |Q|² = 1` there (R2).
* `ComplementExact`: `deg(Q) = deg(P)` can be had exactly when `|P|² < 1` somewhere on the circle
  (R2).
* `¬ Theorem4FwdAsPrinted`: Theorem 4's "⟹" with `deg(P) = deg(Q)` is false as printed; `P = x`
  has `|P| = 1` on the circle, which forces `Q = 0` (R2). Degrees are Mathlib's `natDegree` in the
  three positive claims (the zero polynomial has `natDegree 0`) and `degree` in the printed form.

The unit circle `𝕋` is `{z : ℂ | ‖z‖ = 1}` and `e^{iθ}` is `cexp (θ * I)`.
-/

namespace QCertBench.FEJERRIESZ

open Complex Polynomial

noncomputable section

/-- The trigonometric polynomial `H(θ) = ∑_{|k| ≤ d} h_k e^{ikθ}`. -/
def trigPoly (d : ℕ) (h : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(d : ℤ)) d, h k * cexp (k * θ * I)

/-- **Fejér–Riesz** (block `fejerriesz`): a trigonometric polynomial of degree at most `d` that is
real and nonnegative on `ℝ` is `|Q(e^{iθ})|²` for some `Q ∈ ℂ[x]` of degree at most `d`. -/
def FejerRiesz : Prop :=
  ∀ (d : ℕ) (h : ℤ → ℂ), (∀ θ : ℝ, (trigPoly d h θ).im = 0 ∧ 0 ≤ (trigPoly d h θ).re) →
    ∃ Q : ℂ[X], Q.natDegree ≤ d ∧
      ∀ θ : ℝ, trigPoly d h θ = ((‖Q.eval (cexp (θ * I))‖ ^ 2 : ℝ) : ℂ)

/-- **MW23 Theorem 4, "⟹", as its proof supports it**: if `|P|² ≤ 1` on the unit circle, some
`Q` with `deg(Q) ≤ deg(P)` has `|P|² + |Q|² = 1` there. -/
def Complement : Prop :=
  ∀ P : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 ≤ 1) →
    ∃ Q : ℂ[X], Q.natDegree ≤ P.natDegree ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1

/-- **The equal-degree complement**: if moreover `|P|² < 1` somewhere on the unit circle, `Q` can
be taken with `deg(Q) = deg(P)`. -/
def ComplementExact : Prop :=
  ∀ P : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 ≤ 1) →
    (∃ z : ℂ, ‖z‖ = 1 ∧ ‖P.eval z‖ ^ 2 < 1) →
    ∃ Q : ℂ[X], Q.natDegree = P.natDegree ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1

/-- MW23 Theorem 4's "⟹" **as printed**, (29) ⟹ (30), with `deg` read as Mathlib's `degree`. It is
false (`P = x`); the statement asserts its negation. -/
def Theorem4FwdAsPrinted : Prop :=
  ∀ P : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 ≤ 1) →
    ∃ Q : ℂ[X], P.degree = Q.degree ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ^ 2 + ‖Q.eval z‖ ^ 2 = 1

/-- The statement of item `FEJERRIESZ`. -/
def Statement : Prop :=
  FejerRiesz ∧ Complement ∧ ComplementExact ∧ ¬ Theorem4FwdAsPrinted

end

end QCertBench.FEJERRIESZ
