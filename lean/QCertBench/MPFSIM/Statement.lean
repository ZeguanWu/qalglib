import QCertBench.MPFWELL.Statement

/-!
# MPFSIM: Hamiltonian simulation by well-conditioned multiproduct formulas (LKW19 Theorem 2), statement

Item `MPFSIM` (`items/MPFSIM/ITEM.md`), library block `mpfsim`, the target of family MPF. This file
states; it proves nothing. `QCertBench.MPFSIM.Main` states `statement : Statement`.

## Source

G. H. Low, V. Kliuchnikov, N. Wiebe, *Well-conditioned multiproduct Hamiltonian simulation*,
arXiv:1907.11679v2 (`LKW19`), p. 4: **Theorem 2** and its proof, Eqs. (13)–(16). Formulas checked on
rendered pages.

## What is stated (reading choices in `ITEM.md`)

* **(13)** (`Eq13`, proved here; LKW19 cite it from [3, 10]): the Taylor remainder of order `2m` of
  `U₂^j(Δ/j) − e^{−iHΔ}` is at most `2|Δλ|^{2m+1} e^{|Δλ|}/(2m+1)!`.
* **(14)** (`Eq14`), **conditional on `TaylorOrder`** (owner look, library issue MPF-2): for a
  multiproduct formula satisfying the order conditions (4), if `U_k(Δ) − e^{−iHΔ}` vanishes to Taylor
  order `2m` at `0`, then `‖U_k(Δ) − e^{−iHΔ}‖ ≤ ε_Δ = 2‖a‖₁|Δλ|^{2m+1}e^{|Δλ|}/(2m+1)!`.
* **(15)** (`Eq15`): `‖U^r − V^r‖ ≤ ε r (1 + ε)^{r−1}` for a unitary `V` with `‖U − V‖ ≤ ε`.
* **(16)** (`Eq16`): with `r` of (16), rounded up to an integer (`steps`), and `ε ≤ 1`,
  `ε_{t/r} r (1 + ε_{t/r})^{r−1} ≤ ε`.
* **The simulation error** (`Simulation`), conditional on `TaylorOrder`:
  `‖U_k^r(t/r) − e^{−iHt}‖ ≤ ε` with that `r`.

## Not stated (see `ITEM.md`)

* Theorem 2's success probability `1 − O(ε)`: it rests on robust oblivious amplitude
  amplification for a general `‖a‖₁` ("at a multiplicative cost of `O(‖a‖₁)`"), cited from [6, 24].
  The library's ROAA is the one-round case `s ≈ 2`. This is a scope exclusion with a cited dependency.
* The counts `O(tλ log²(tλ/ε))` controlled-`U₂` queries and `O(tλ log(tλ/ε))` gates: they need
  integer exponents with `‖a‖₁ = O(log m)`, item MPFWELL's unclaimed `Theorem1Printed` (MPF-1,
  rule 5).
* The choice of `m` through the Lambert-`W` function and Stirling's formula, which only feeds
  those counts.

## Model

* `H = ∑_γ h_γ` with Hermitian `h_γ` on a finite-dimensional space, `λ = ∑_γ ‖h_γ‖` (LKW19's
  `λ = ∑_j ‖h_j‖`), `‖·‖` the operator norm (item TROTTER's convention).
* `U₂` is item MPFWELL's `symmetricU2` ((1)); `U_k(Δ) = ∑_j a_j U₂^{k_j}(Δ/k_j)` is MPFWELL's
  `multiproduct` ((3)); the order conditions (4) are MPFWELL's `OrderConditions`.
* `e^{−iHΔ}` is `evolution h Δ = exp(Δ · (−iH))`, item TROTTER's `e^{tH}` with the generator `−iH`.
* The Taylor remainder `R_N[f](Δ) = f(Δ) − ∑_{n ≤ N} f^{(n)}(0)Δ^n/n!` is `taylorRem` (Mathlib's
  `taylorWithinEval` on `ℝ`).

Auto-approved 2026-11-11 (AGENTS.md §3 step 2), owner check pending.
-/

namespace QCertBench.MPFSIM

open Matrix Real
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : ℕ}

/-! ## Definitions -/

/-- `e^{−iHΔ}` for `H = ∑_γ h_γ`: `exp(Δ · (−iH))`. -/
def evolution (h : Fin Γ → Matrix ι ι ℂ) (Δ : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp (Δ • -(Complex.I • ∑ γ, h γ))

/-- `λ = ∑_γ ‖h_γ‖` (LKW19 Theorem 2). -/
def lam (h : Fin Γ → Matrix ι ι ℂ) : ℝ :=
  ∑ γ, ‖h γ‖

/-- The Taylor remainder of order `N` at `0`: `R_N[f](Δ) = f(Δ) − ∑_{n ≤ N} f^{(n)}(0) Δ^n / n!`
(LKW19's `ℛ_{2m}` in (13)). -/
def taylorRem (N : ℕ) (f : ℝ → Matrix ι ι ℂ) (Δ : ℝ) : Matrix ι ι ℂ :=
  f Δ - taylorWithinEval f N Set.univ 0 Δ

/-- LKW19 (14)'s one-step error `ε_Δ = 2‖a‖₁ |Δλ|^{2m+1} e^{|Δλ|} / (2m+1)!`, with `A = ‖a‖₁`. -/
def stepErr (A lam : ℝ) (m : ℕ) (Δ : ℝ) : ℝ :=
  2 * A * |Δ * lam| ^ (2 * m + 1) / (2 * m + 1)! * Real.exp |Δ * lam|

/-- LKW19 (16)'s number of steps `r = tλ max{(8tλ‖a‖₁/(ε(2m+1)!))^{1/(2m)}, 1/log 2}`, rounded
up to an integer. -/
def steps (t lam A ε : ℝ) (m : ℕ) : ℕ :=
  ⌈t * lam * max ((8 * t * lam * A / (ε * (2 * m + 1)!)) ^ (1 / (2 * m : ℝ))) (1 / Real.log 2)⌉₊

/-- **Owner look (library issue MPF-2): the Taylor-order consequence of the order conditions.**
The multiproduct formula agrees with `e^{−iHΔ}` to Taylor order `2m` at `Δ = 0`: the derivatives of
orders `0, …, 2m` of `Δ ↦ U_k(Δ) − e^{−iHΔ}` vanish at `0`. This is the step from the order
conditions (4) to the cancellation of the low-order terms in (14), which LKW19 take from the
odd-power BCH expansion of the symmetric formula `U₂` that they cite ([23]) and do not prove. Here it
is a hypothesis, not a claim. -/
def TaylorOrder (h : Fin Γ → Matrix ι ι ℂ) {M : ℕ} (a : Fin M → ℝ) (k : Fin M → ℕ) (m : ℕ) :
    Prop :=
  ∀ n ≤ 2 * m, iteratedDeriv n
    (fun Δ => MPFWELL.multiproduct (MPFWELL.symmetricU2 h) a k Δ - evolution h Δ) 0 = 0

end

/-! ## The claims -/

/-- **LKW19 (13)** (the remainder of a product formula, cited from [3, 10], proved here): for
Hermitian `h_γ`, every `j ≥ 1`, `m` and `Δ`,
`‖ℛ_{2m}[U₂^j(Δ/j) − e^{−iHΔ}]‖ ≤ 2|Δλ|^{2m+1} e^{|Δλ|} / (2m+1)!`. -/
def Eq13 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (h : Fin Γ → Matrix ι ι ℂ),
    (∀ γ, (h γ).IsHermitian) → ∀ (j : ℕ), 0 < j → ∀ (m : ℕ) (Δ : ℝ),
      ‖taylorRem (2 * m)
          (fun δ => MPFWELL.symmetricU2 h (δ / j) ^ j - evolution h δ) Δ‖ ≤
        2 * |Δ * lam h| ^ (2 * m + 1) / (2 * m + 1)! * Real.exp |Δ * lam h|

/-- **LKW19 (14)**, conditional on `TaylorOrder`: for a multiproduct formula with positive integer
exponents satisfying the order conditions (4) of order `2m`, if it agrees with `e^{−iHΔ}` to Taylor
order `2m`, then `‖U_k(Δ) − e^{−iHΔ}‖ ≤ ε_Δ` for every `Δ`. -/
def Eq14 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (h : Fin Γ → Matrix ι ι ℂ),
    (∀ γ, (h γ).IsHermitian) → ∀ (M : ℕ) (a : Fin M → ℝ) (k : Fin M → ℕ) (m : ℕ),
      (∀ j, 0 < k j) → MPFWELL.OrderConditions m (fun j => (k j : ℝ)) a →
      TaylorOrder h a k m → ∀ Δ : ℝ,
        ‖MPFWELL.multiproduct (MPFWELL.symmetricU2 h) a k Δ - evolution h Δ‖ ≤
          stepErr (∑ j, |a j|) (lam h) m Δ

/-- **LKW19 (15)**, the accumulation over `r` steps: for a unitary `V` and `‖U − V‖ ≤ ε`,
`‖U^r − V^r‖ ≤ ε r (1 + ε)^{r−1}`. -/
def Eq15 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U V : Matrix ι ι ℂ) (ε : ℝ) (r : ℕ),
    V ∈ unitaryGroup ι ℂ → ‖U - V‖ ≤ ε →
      ‖U ^ r - V ^ r‖ ≤ ε * r * (1 + ε) ^ (r - 1)

/-- **LKW19 (16)**: with `r = steps t λ ‖a‖₁ ε m` (the `r` of (16) rounded up), `ε ≤ 1` and
`m ≥ 1`, `ε_{t/r} r (1 + ε_{t/r})^{r−1} ≤ ε`. -/
def Eq16 : Prop :=
  ∀ (t lam A ε : ℝ) (m : ℕ), 0 ≤ t → 0 ≤ lam → 0 ≤ A → 0 < ε → ε ≤ 1 → 1 ≤ m →
    stepErr A lam m (t / steps t lam A ε m) * steps t lam A ε m *
        (1 + stepErr A lam m (t / steps t lam A ε m)) ^ (steps t lam A ε m - 1) ≤ ε

/-- **LKW19 Theorem 2's error bound**, conditional on `TaylorOrder`: for Hermitian `h_γ`, a
multiproduct formula with positive integer exponents satisfying the order conditions (4) of order
`2m ≥ 2` and agreeing with `e^{−iHΔ}` to Taylor order `2m`, every `t ≥ 0` and `0 < ε ≤ 1`, the `r`
of (16) gives `‖U_k^r(t/r) − e^{−itH}‖ ≤ ε`. -/
def Simulation : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : ℕ) (h : Fin Γ → Matrix ι ι ℂ),
    (∀ γ, (h γ).IsHermitian) → ∀ (M : ℕ) (a : Fin M → ℝ) (k : Fin M → ℕ) (m : ℕ),
      (∀ j, 0 < k j) → MPFWELL.OrderConditions m (fun j => (k j : ℝ)) a → 1 ≤ m →
      TaylorOrder h a k m → ∀ t ε : ℝ, 0 ≤ t → 0 < ε → ε ≤ 1 →
        ‖MPFWELL.multiproduct (MPFWELL.symmetricU2 h) a k
              (t / steps t (lam h) (∑ j, |a j|) ε m) ^ steps t (lam h) (∑ j, |a j|) ε m -
            evolution h t‖ ≤ ε

/-- **The statement of item MPFSIM**: LKW19 (13), (14) (conditional), (15), (16) and Theorem 2's
error bound (conditional); Theorem 2's success probability and counts are not stated. -/
def Statement : Prop :=
  Eq13 ∧ Eq14 ∧ Eq15 ∧ Eq16 ∧ Simulation

end QCertBench.MPFSIM
