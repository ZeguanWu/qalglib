import Mathlib
import QCertBench.QSPCHAR.Statement

/-!
# APPROXINV: polynomial approximations of 1/x (statement)

Item `APPROXINV` (`items/APPROXINV/ITEM.md`), library block `approxinv`. This file states; it proves
nothing. `QCertBench.APPROXINV.Main` states `statement : Statement`, which step 3 proves.

## The sources

A. M. Childs, R. Kothari, R. D. Somma, *Quantum algorithm for systems of linear equations with
exponentially improved dependence on precision*, arXiv:1511.02306v2 (`CKS`), p. 5 (`D_κ`) and pp. 19–21,
Lemmas 17–19 with their proofs.

Printed, `CKS` p. 5: "`D_κ := [−1, −1/κ] ∪ [1/κ, 1]`".

Printed, `CKS` Lemma 17: "The function `f(x) := (1 − (1 − x²)^b)/x` (74) is `ε`-close to `1/x` on the
domain `D_{κd}` for any integer `b ≥ (κd)² log(κd/ε)`."

Printed, `CKS` Lemma 18: "Over the domain `[−1, 1]`, the function `f(x)` defined in (74) can be exactly
represented by a linear combination of Chebyshev polynomials of order at most `2b − 1`:
`f(x) = (1 − (1 − x²)^b)/x = 4 ∑_{j=0}^{b−1} (−1)^j [∑_{i=j+1}^{b} binom(2b, b+i) / 2^{2b}] T_{2j+1}(x)`."
(77)

Printed, `CKS` Lemma 19: "The function `f(x)` in (74) can be `ε`-approximated by a linear combination of
Chebyshev polynomials of order `O(√(b log(b/ε)))` by truncating the series in (77) at
`j₀ = √(b log(4b/ε))`. In other words,
`g(x) := 4 ∑_{j=0}^{j₀} (−1)^j [∑_{i=j+1}^{b} binom(2b, b+i) / 2^{2b}] T_{2j+1}(x)` (88)
is `ε`-close to `f(x)` on `[−1, 1]`."

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond*,
arXiv:1806.01838v1 (`GSLW`), p. 37, Lemma 40 (stated without proof, "[CKS17, Lemmas 17-19]"), and p. 57,
Corollary 69 with its proof.

Printed, `GSLW` Lemma 40: "Let `κ > 1` and `ε ∈ (0, 1/2)`. For `b = ⌈κ² log(κ/ε)⌉` the odd function
`f(x) := (1 − (1 − x²)^b)/x` is `ε`-close to `1/x` on the domain `[−1, 1] \ (−1/κ, 1/κ)`. Let
`J := ⌈√(b log(4b/ε))⌉`, then the `O(κ log(κ/ε))`-degree odd real polynomial
`g(x) := 4 ∑_{j=0}^{J} (−1)^j [∑_{i=j+1}^{b} binom(2b, b+i) / 2^{2b}] T_{2j+1}(x)` is `ε`-close to `f(x)` on
the interval `[−1, 1]`, moreover `|P(x)| ≤ 4J = O(κ log(κ/ε))` on this interval."

Printed, `GSLW` Corollary 69: "Let `ε, δ ∈ (0, 1/2]`, then there is an odd polynomial `P ∈ ℝ[x]` of degree
`O((1/δ) log(1/ε))` that is `ε`-approximating `f(x) = (3/4)(δ/x)` on the domain `I = [−1, 1] \ [−δ, δ]`,
moreover it is bounded 1 in absolute value." Its proof: Theorem 68 with `J := 2`,
`(x₁ := −1, r₁ := 1 − δ, δ₁ := δ/2)`, `(x₂ := 1, r₂ := 1 − δ, δ₂ := δ/2)` and `B = 1`, "observing that
`f(1 + x) = (3δ/4) ∑_{k=0}^∞ −(1)^k x^k = −f(−1 + x)`. Define `P` as the odd real part of the polynomial
given by Theorem 68."

## Model (each point is a reading choice in `ITEM.md`)

* "`ε`-close on `S`" and "`ε`-approximating on `S`" are pointwise on `S` (R2, R4).
* `f` of (74) is `fCKS b`, a real function. At `x = 0` Lean's division gives `0`, the limit the source
  means by "well-defined as `x → 0`" (R5).
* `CKS` Lemma 17: `b` is a natural number (R4); `κ, d` are any positive reals, `ε > 0`.
* `T_n` is Mathlib's `Polynomial.Chebyshev.T ℝ n` (block `cheb`). The bracket of (77) is `coeffCKS b j`;
  `chebSum b n` is the sum (77) over `j < n`, so (77) is `chebSum b b`, (88) is
  `chebSum b (⌊j₀⌋ + 1)` (R7) and `GSLW`'s `g` is `chebSum b (J + 1)`.
* `j₀ = √(b log(4b/ε))` with Mathlib's `Real.sqrt`, which is `0` on a negative number (for `4b < ε`,
  where the printed formula has no value; R7).
* "Order" and "degree" are `natDegree`; each `O(·)` is a constant `C` chosen before every other quantity,
  uniform over the stated range; `log` is natural (R2, R7, R8). **`CKS` Lemma 19's `O(√(b log(b/ε)))` is
  read as `C √(b max(1, log(b/ε)))`** (R7, APPROXINV-3): with a uniform constant the printed form is
  false at `b = 1`, `ε = 1` (`Sanity.printed_lemma19_order_false`).
* `GSLW` Lemma 40 has no proof; it is stated as a local derivation from `CKS` Lemmas 17–19 (R8).
* "Odd polynomial" is `QSPCHAR.IsOddPoly`; `GSLW` Corollary 69's "bounded 1 in absolute value" is on
  `[−1, 1]` (R2).
* "Efficiently computable" does not appear in these results.
-/

namespace QCertBench.APPROXINV

open Polynomial QCertBench.QSPCHAR

noncomputable section

/-! ### Definitions -/

/-- `CKS` p. 5: `D_K = [−1, −1/K] ∪ [1/K, 1]`. -/
def domainD (K : ℝ) : Set ℝ :=
  Set.Icc (-1) (-(1 / K)) ∪ Set.Icc (1 / K) 1

/-- `CKS` (74): `f(x) = (1 − (1 − x²)^b)/x`, with Lean's `x/0 = 0` at `x = 0` (R5). -/
def fCKS (b : ℕ) (x : ℝ) : ℝ :=
  (1 - (1 - x ^ 2) ^ b) / x

/-- The bracket of `CKS` (77): `(∑_{i=j+1}^{b} binom(2b, b+i)) / 2^{2b}` (an empty sum for `j ≥ b`). -/
def coeffCKS (b j : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc (j + 1) b, ((2 * b).choose (b + i) : ℝ)) / 2 ^ (2 * b)

/-- `4 ∑_{j<n} (−1)^j [coeffCKS b j] T_{2j+1}`: the sum (77) for `n = b`, its truncation (88) for
`n = ⌊j₀⌋ + 1`, and `GSLW` Lemma 40's `g` for `n = J + 1`. -/
def chebSum (b n : ℕ) : ℝ[X] :=
  4 * ∑ j ∈ Finset.range n,
    Polynomial.C ((-1) ^ j * coeffCKS b j) * Chebyshev.T ℝ (2 * (j : ℤ) + 1)

/-- `CKS` Lemma 19: `j₀ = √(b log(4b/ε))` (Mathlib's `Real.sqrt`, `0` on a negative number). -/
def j0 (b : ℕ) (ε : ℝ) : ℝ :=
  Real.sqrt (b * Real.log (4 * b / ε))

/-- `GSLW` Lemma 40: `b = ⌈κ² log(κ/ε)⌉`. -/
def bOf (κ ε : ℝ) : ℕ :=
  ⌈κ ^ 2 * Real.log (κ / ε)⌉₊

/-- `GSLW` Lemma 40: `J = ⌈√(b log(4b/ε))⌉ = ⌈j₀⌉` at `b = bOf κ ε`. -/
def JOf (κ ε : ℝ) : ℕ :=
  ⌈j0 (bOf κ ε) ε⌉₊

/-- `GSLW` Lemma 40: `g = 4 ∑_{j=0}^{J} (−1)^j [coeffCKS b j] T_{2j+1}`. -/
def gOf (κ ε : ℝ) : ℝ[X] :=
  chebSum (bOf κ ε) (JOf κ ε + 1)

/-! ### `CKS` Lemmas 17–19 -/

/-- **`CKS` (arXiv:1511.02306v2) Lemma 17** (R4, R5): for `κ, d, ε > 0` and every natural number
`b ≥ (κd)² log(κd/ε)`, `|f(x) − 1/x| ≤ ε` on `D_{κd}`. -/
def Lemma17 : Prop :=
  ∀ κ d ε : ℝ, 0 < κ → 0 < d → 0 < ε →
    ∀ b : ℕ, (κ * d) ^ 2 * Real.log (κ * d / ε) ≤ b →
      ∀ x ∈ domainD (κ * d), |fCKS b x - 1 / x| ≤ ε

/-- **`CKS` Lemma 18** (77) (R5, R6): for every `b`, on `[−1, 1]`,
`f(x) = 4 ∑_{j=0}^{b−1} (−1)^j [∑_{i=j+1}^{b} binom(2b, b+i) / 2^{2b}] T_{2j+1}(x)`. -/
def Lemma18 : Prop :=
  ∀ b : ℕ, ∀ x ∈ Set.Icc (-1 : ℝ) 1, fCKS b x = (chebSum b b).eval x

/-- **`CKS` Lemma 19** (88) (R7): for every `b` and `ε > 0`, the truncation `g` of (77) at
`j₀ = √(b log(4b/ε))` (the terms `j ≤ ⌊j₀⌋`) has order (degree) at most `2⌊j₀⌋ + 1` and is `ε`-close to
`f` on `[−1, 1]`; and its order is `O(√(b max(1, log(b/ε))))` (APPROXINV-3). -/
def Lemma19 : Prop :=
  (∀ (b : ℕ) (ε : ℝ), 0 < ε →
    (chebSum b (⌊j0 b ε⌋₊ + 1)).natDegree ≤ 2 * ⌊j0 b ε⌋₊ + 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |fCKS b x - (chebSum b (⌊j0 b ε⌋₊ + 1)).eval x| ≤ ε) ∧
  ∃ C : ℝ, ∀ (b : ℕ) (ε : ℝ), 0 < ε →
    ((chebSum b (⌊j0 b ε⌋₊ + 1)).natDegree : ℝ) ≤ C * Real.sqrt (b * max 1 (Real.log (b / ε)))

/-! ### `GSLW` Lemma 40 and Corollary 69 -/

/-- **`GSLW` (arXiv:1806.01838v1) Lemma 40**, a local derivation from `CKS` Lemmas 17–19 (R8): for
`κ > 1`, `ε ∈ (0, 1/2)`, `b = ⌈κ² log(κ/ε)⌉` and `J = ⌈√(b log(4b/ε))⌉`: `f` is odd and `ε`-close to `1/x`
on `[−1, 1] \ (−1/κ, 1/κ)`; `g` is an odd real polynomial of degree `O(κ log(κ/ε))`, `ε`-close to `f` on
`[−1, 1]`, with `|g(x)| ≤ 4J` on `[−1, 1]` and `4J = O(κ log(κ/ε))`. -/
def Lemma40 : Prop :=
  ∃ C : ℝ, ∀ κ ε : ℝ, 1 < κ → 0 < ε → ε < 1 / 2 →
    (∀ x : ℝ, fCKS (bOf κ ε) (-x) = -fCKS (bOf κ ε) x) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Ioo (-(1 / κ)) (1 / κ), |fCKS (bOf κ ε) x - 1 / x| ≤ ε) ∧
    IsOddPoly (gOf κ ε) ∧
    ((gOf κ ε).natDegree : ℝ) ≤ C * (κ * Real.log (κ / ε)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |fCKS (bOf κ ε) x - (gOf κ ε).eval x| ≤ ε) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(gOf κ ε).eval x| ≤ 4 * (JOf κ ε : ℝ)) ∧
    4 * (JOf κ ε : ℝ) ≤ C * (κ * Real.log (κ / ε))

/-- **`GSLW` (arXiv:1806.01838v1) Corollary 69** (R2, R3): for `ε, δ ∈ (0, 1/2]` there is an odd
`P ∈ ℝ[x]` of degree `O((1/δ) log(1/ε))` with `|P(x) − (3/4)(δ/x)| ≤ ε` on `[−1, 1] \ [−δ, δ]` and
`|P(x)| ≤ 1` on `[−1, 1]`. -/
def Corollary69 : Prop :=
  ∃ C : ℝ, ∀ ε δ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ 1 / 2 →
    ∃ P : ℝ[X], IsOddPoly P ∧ (P.natDegree : ℝ) ≤ C * (1 / δ * Real.log (1 / ε)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1 \ Set.Icc (-δ) δ, |P.eval x - 3 / 4 * (δ / x)| ≤ ε) ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1

/-- **The target:** `CKS` Lemmas 17–19, `GSLW` Lemma 40 (derived from them) and `GSLW` Corollary 69. -/
structure Statement : Prop where
  lemma17 : Lemma17
  lemma18 : Lemma18
  lemma19 : Lemma19
  lemma40 : Lemma40
  corollary69 : Corollary69

end

end QCertBench.APPROXINV
