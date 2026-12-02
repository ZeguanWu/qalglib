import Mathlib

/-!
# JACOBIANGER: the Jacobi–Anger expansion and its truncation (statement)

Item `JACOBIANGER` (`items/JACOBIANGER/ITEM.md`), library block `jacobianger`, which uses block
`cheb` (Mathlib's `Polynomial.Chebyshev.T`). This file states; it proves nothing.
`QCertBench.JACOBIANGER.Main` proves `statement : Statement`.

## Sources

A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond*,
arXiv:1806.01838v1 (library source `GSLW`, registry key `arxiv:1806.01838`), §5.1, pp. 49–52:
* (52) "for `t ∈ ℝ₊` and `ε ∈ (0, 1)` the number `r(t, ε) ≥ t` [is] the solution to the equation
  `ε = (t/r)^r : r ∈ (t, ∞)`"; the function `(t/r)^r` is strictly decreasing on `[t, ∞)` and tends
  to `0`, so (52) has a unique solution, and "for any `r, R ∈ [t, ∞)` such that
  `(t/r)^r ≥ ε ≥ (t/R)^R` we have that `r ≤ r(t, ε) ≤ R`";
* **Lemma 57.** "Let `t ∈ ℝ \ {0}`, `ε ∈ (0, 1/e)`, and let `R = ⌊r(e|t|/2, 5ε/4)/2⌋`, then the
  following `2R` and `2R + 1` degree polynomials satisfy
  `‖cos(tx) − (J₀(t) + 2 ∑_{k=1}^{R} (−1)^k J_{2k}(t) T_{2k}(x))‖_{[−1,1]} ≤ ε` and
  `‖sin(tx) − 2 ∑_{k=0}^{R} (−1)^k J_{2k+1}(t) T_{2k+1}(x)‖_{[−1,1]} ≤ ε`,
  where `J_m(t) : m ∈ ℕ` denote Bessel functions of the first kind."
  Its proof uses the Jacobi–Anger expansion [AS74, 9.1.44–45]
  `cos(tx) = J₀(t) + 2 ∑_{k=1}^∞ (−1)^k J_{2k}(t) T_{2k}(x)`,
  `sin(tx) = 2 ∑_{k=0}^∞ (−1)^k J_{2k+1}(t) T_{2k+1}(x)`, the bound (55)
  `|J_m(t)| ≤ (1/m!) |t/2|^m` [AS74, 9.1.62] (`m ∈ ℕ₊`, `t ∈ ℝ`), and (56): "for any positive
  integer `q ≥ |t| − 1`", `2 ∑_{ℓ=0}^∞ |J_{q+2ℓ}(t)| ≤ (8/3) |t/2|^q / q! ≤ (1.07/√q) (e|t|/(2q))^q`.
* **Lemma 59.** "For `t ∈ ℝ₊` and `ε ∈ (0, 1)`, `r(t, ε) = Θ(t + ln(1/ε)/ln(e + ln(1/ε)/t))`.
  Moreover, for all `q ∈ ℝ₊` we have that `r(t, ε) < e^q t + ln(1/ε)/q`." Its proof shows (57)
  `r(t, ε) ≤ et` for `t ≥ ln(1/ε)/e`, and (60)
  `ln(1/ε)/ln(e + ln(1/ε)/t) ≤ r(t, ε) ≤ 4 ln(1/ε)/ln(e + ln(1/ε)/t)` for `t ≤ ln(1/ε)/e`.

L. Lin, *Lecture notes on quantum algorithms for scientific computation*, arXiv:2201.08309v1
(library source `LL`, registry key `arxiv:2201.08309`), §7.7, p. 115: (7.131) is the same
expansion as GSLW's display, "on [−1, 1]".

G. H. Low, I. L. Chuang, *Optimal Hamiltonian simulation by quantum signal processing*,
arXiv:1606.02685v2 (library source `LCqsp`, registry key `arxiv:1606.02685`), p. 4:
* (16) `cos(τ sin θ) = J₀(τ) + 2 ∑_{k even > 0} J_k(τ) cos(kθ)`,
  `sin(τ sin θ) = 2 ∑_{k odd > 0} J_k(τ) sin(kθ)`;
* (17) truncating (16) to `k ≤ q − 1` approximates `e^{−iτ sin θ}` "for `τ ≤ N/2 = q − 1`" with
  error `ε ≤ ∑_{k=q}^∞ 2|J_k(τ)| ≤ 4τ^q/(2^q q!) = O((eτ/(2q))^q)`.

The block `jacobianger`: the expansion "on `[−1, 1]`, with `J_m` the Bessel functions.
Truncating at degree `O(r(|t|, ε))`, `r(t, ε) = Θ(t + ln(1/ε)/ln(e + ln(1/ε)/t))`, gives error
`ε`."

Formulas checked against rendered PDF pages on 2026-10-28 (GSLW pp. 49–52, LL p. 115, LC p. 4).

## Model (each point is a reading choice listed in `ITEM.md`)

* `J m t` is Mathlib's Bessel function of the first kind `Complex.besselJ` (pinned Mathlib
  v4.35.0), of natural order `m`, at the real point `t`, read through its real part.
  `BesselReal` states that the real part loses nothing.
* `T_n` is Mathlib's `Polynomial.Chebyshev.T ℝ n` (block `cheb`), indexed by `ℤ`; only natural
  indices occur.
* `‖f‖_{[−1,1]} ≤ ε` is read pointwise: `|f x| ≤ ε` for every `x ∈ [−1, 1]`.
* GSLW's `r(t, ε)` is `r t ε`, a choice of a solution of (52); `Def52` states that the solution
  exists and is unique, so the choice is that solution. `ℝ₊` is read as `(0, ∞)`.
* The truncations of Lemma 57 are real polynomials (`cosPoly`, `sinPoly`); "a `2R` degree
  polynomial" is read as degree at most `2R`.
* Big-O and Θ are written with explicit constants `∃ c C`, chosen before every other quantity.
* An infinite sum `∑_{k ≥ k₀} a_k = s` is `HasSum`, which includes convergence.
-/

namespace QCertBench.JACOBIANGER

open Polynomial Polynomial.Chebyshev Real Filter Topology
open scoped Nat

/-- `J m t`: the Bessel function of the first kind `J_m(t)` of natural order `m` at the real point
`t`, as Mathlib's `Complex.besselJ m t` (real-valued there; see `BesselReal`). -/
noncomputable def J (m : ℕ) (t : ℝ) : ℝ := (Complex.besselJ (m : ℂ) (t : ℂ)).re

/-- GSLW (52): `r(t, ε)`, a solution `r ∈ (t, ∞)` of `ε = (t/r)^r` (`Def52`: there is exactly
one when `t > 0` and `ε ∈ (0, 1)`). -/
noncomputable def r (t ε : ℝ) : ℝ := Classical.epsilon fun ρ : ℝ => t < ρ ∧ (t / ρ) ^ ρ = ε

/-- GSLW Lemma 57: `J₀(t) + 2 ∑_{k=1}^{R} (−1)^k J_{2k}(t) T_{2k}`, as a real polynomial. -/
noncomputable def cosPoly (t : ℝ) (R : ℕ) : ℝ[X] :=
  C (J 0 t) + 2 * ∑ k ∈ Finset.Icc 1 R, C ((-1) ^ k * J (2 * k) t) * T ℝ (2 * k : ℕ)

/-- GSLW Lemma 57: `2 ∑_{k=0}^{R} (−1)^k J_{2k+1}(t) T_{2k+1}`, as a real polynomial. -/
noncomputable def sinPoly (t : ℝ) (R : ℕ) : ℝ[X] :=
  2 * ∑ k ∈ Finset.range (R + 1), C ((-1) ^ k * J (2 * k + 1) t) * T ℝ (2 * k + 1 : ℕ)

/-- GSLW Lemma 57: `R = ⌊r(e|t|/2, 5ε/4)/2⌋`. -/
noncomputable def R57 (t ε : ℝ) : ℕ := ⌊r (exp 1 * |t| / 2) (5 / 4 * ε) / 2⌋₊

/-- LC (17): the truncation of (16) to the orders `k ≤ q − 1`, as an approximation `A + iC` of
`e^{−iτ sin θ} = cos(τ sin θ) − i sin(τ sin θ)`: the order-`0` term `J₀(τ)`, the even orders
`2 J_k(τ) cos(kθ)` and the odd orders `−i · 2 J_k(τ) sin(kθ)`. -/
noncomputable def lcTrunc (τ : ℝ) (q : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range q,
    if k = 0 then ((J 0 τ : ℝ) : ℂ)
    else if Even k then ((2 * J k τ * cos (k * θ) : ℝ) : ℂ)
    else -Complex.I * ((2 * J k τ * sin (k * θ) : ℝ) : ℂ)

/-- `J_m(t)` is real for real `t`: the real part in `J` loses nothing. -/
def BesselReal : Prop :=
  ∀ (m : ℕ) (t : ℝ), ((J m t : ℝ) : ℂ) = Complex.besselJ (m : ℂ) (t : ℂ)

/-- The Jacobi–Anger expansion as GSLW (proof of Lemma 57, [AS74, 9.1.44–45]) and LL (7.131)
print it, on `[−1, 1]`: `cos(tx) − J₀(t) = ∑_{k ≥ 1} 2 (−1)^k J_{2k}(t) T_{2k}(x)` (the index
`k + 1` below runs over `k ≥ 1`) and `sin(tx) = ∑_{k ≥ 0} 2 (−1)^k J_{2k+1}(t) T_{2k+1}(x)`. -/
def JacobiAnger : Prop :=
  ∀ t x : ℝ, x ∈ Set.Icc (-1 : ℝ) 1 →
    HasSum (fun k : ℕ => 2 * (-1) ^ (k + 1) * J (2 * (k + 1)) t * (T ℝ (2 * (k + 1) : ℕ)).eval x)
        (cos (t * x) - J 0 t) ∧
      HasSum (fun k : ℕ => 2 * (-1) ^ k * J (2 * k + 1) t * (T ℝ (2 * k + 1 : ℕ)).eval x)
        (sin (t * x))

/-- LC (16): `cos(τ sin θ) − J₀(τ) = ∑_{k even > 0} 2 J_k(τ) cos(kθ)` (`k = 2(j + 1)`) and
`sin(τ sin θ) = ∑_{k odd > 0} 2 J_k(τ) sin(kθ)` (`k = 2j + 1`), for all real `τ, θ`. -/
def LC16 : Prop :=
  ∀ τ θ : ℝ,
    HasSum (fun j : ℕ => 2 * J (2 * (j + 1)) τ * cos ((2 * (j + 1) : ℕ) * θ))
        (cos (τ * sin θ) - J 0 τ) ∧
      HasSum (fun j : ℕ => 2 * J (2 * j + 1) τ * sin ((2 * j + 1 : ℕ) * θ)) (sin (τ * sin θ))

/-- GSLW (55) and LC p. 4 ([AS74, 9.1.62]): `|J_m(t)| ≤ (1/m!) |t/2|^m`, for every order
`m ∈ ℕ` and every real `t`. -/
def Eq55 : Prop :=
  ∀ (m : ℕ) (t : ℝ), |J m t| ≤ |t / 2| ^ m / m !

/-- GSLW (56): for every positive integer `q ≥ |t| − 1`,
`2 ∑_{ℓ ≥ 0} |J_{q+2ℓ}(t)| ≤ (8/3) |t/2|^q / q! ≤ (1.07/√q) (e|t|/(2q))^q`. -/
def Eq56 : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∀ t : ℝ, |t| - 1 ≤ q →
    Summable (fun ℓ : ℕ => |J (q + 2 * ℓ) t|) ∧
      2 * ∑' ℓ : ℕ, |J (q + 2 * ℓ) t| ≤ 8 / 3 * (|t / 2| ^ q / q !) ∧
      8 / 3 * (|t / 2| ^ q / q !) ≤ 1.07 / √q * (exp 1 * |t| / (2 * q)) ^ q

/-- LC (17), for every positive integer `q` and `0 ≤ τ ≤ q − 1`: the truncation `lcTrunc τ q`
approximates `e^{−iτ sin θ}` at every `θ` with error at most `∑_{k ≥ q} 2|J_k(τ)|`, and
`∑_{k ≥ q} 2|J_k(τ)| ≤ 4τ^q/(2^q q!)`; the `O((eτ/(2q))^q)` with an explicit constant. -/
def LC17 : Prop :=
  (∀ q : ℕ, 1 ≤ q → ∀ τ : ℝ, 0 ≤ τ → τ ≤ q - 1 →
      Summable (fun k : ℕ => |J (q + k) τ|) ∧
        (∀ θ : ℝ, ‖Complex.exp (-(Complex.I * ((τ * sin θ : ℝ) : ℂ))) - lcTrunc τ q θ‖ ≤
          ∑' k : ℕ, 2 * |J (q + k) τ|) ∧
        ∑' k : ℕ, 2 * |J (q + k) τ| ≤ 4 * τ ^ q / (2 ^ q * q !)) ∧
    ∃ C : ℝ, ∀ q : ℕ, 1 ≤ q → ∀ τ : ℝ, 0 ≤ τ → τ ≤ q - 1 →
      4 * τ ^ q / (2 ^ q * q !) ≤ C * (exp 1 * τ / (2 * q)) ^ q

/-- GSLW (52) and the sentences after it, for `t > 0` and `ε ∈ (0, 1)`: (52) has exactly one
solution, `r t ε` is it, `(t/r)^r` is strictly decreasing on `[t, ∞)` with limit `0`, and
`(t/ρ₁)^{ρ₁} ≥ ε ≥ (t/ρ₂)^{ρ₂}` with `ρ₁, ρ₂ ∈ [t, ∞)` gives `ρ₁ ≤ r(t, ε) ≤ ρ₂`. -/
def Def52 : Prop :=
  ∀ t ε : ℝ, 0 < t → 0 < ε → ε < 1 →
    (∃! ρ : ℝ, t < ρ ∧ (t / ρ) ^ ρ = ε) ∧
      (t < r t ε ∧ (t / r t ε) ^ r t ε = ε) ∧
      StrictAntiOn (fun ρ : ℝ => (t / ρ) ^ ρ) (Set.Ici t) ∧
      Tendsto (fun ρ : ℝ => (t / ρ) ^ ρ) atTop (𝓝 0) ∧
      ∀ ρ₁ ρ₂ : ℝ, t ≤ ρ₁ → t ≤ ρ₂ → ε ≤ (t / ρ₁) ^ ρ₁ → (t / ρ₂) ^ ρ₂ ≤ ε →
        ρ₁ ≤ r t ε ∧ r t ε ≤ ρ₂

/-- GSLW Lemma 57: the truncations at `R = ⌊r(e|t|/2, 5ε/4)/2⌋` have degree at most `2R` and
`2R + 1` and approximate `cos(tx)` and `sin(tx)` within `ε` on `[−1, 1]`. -/
def Lemma57 : Prop :=
  ∀ t : ℝ, t ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 / exp 1 →
    (cosPoly t (R57 t ε)).natDegree ≤ 2 * R57 t ε ∧
      (sinPoly t (R57 t ε)).natDegree ≤ 2 * R57 t ε + 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        |cos (t * x) - (cosPoly t (R57 t ε)).eval x| ≤ ε ∧
          |sin (t * x) - (sinPoly t (R57 t ε)).eval x| ≤ ε

/-- GSLW Lemma 59 with the explicit bounds of its proof, for `t > 0`, `ε ∈ (0, 1)`:
(57) `r(t, ε) ≤ et` when `t ≥ ln(1/ε)/e`; (60) `ln(1/ε)/ln(e + ln(1/ε)/t) ≤ r(t, ε) ≤
4 ln(1/ε)/ln(e + ln(1/ε)/t)` when `t ≤ ln(1/ε)/e`; (61) the Θ with explicit constants; and
`r(t, ε) < e^q t + ln(1/ε)/q` for every `q > 0`. -/
def Lemma59 : Prop :=
  (∀ t ε : ℝ, 0 < t → 0 < ε → ε < 1 → log (1 / ε) / exp 1 ≤ t → r t ε ≤ exp 1 * t) ∧
    (∀ t ε : ℝ, 0 < t → 0 < ε → ε < 1 → t ≤ log (1 / ε) / exp 1 →
      log (1 / ε) / log (exp 1 + log (1 / ε) / t) ≤ r t ε ∧
        r t ε ≤ 4 * log (1 / ε) / log (exp 1 + log (1 / ε) / t)) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ε : ℝ, 0 < t → 0 < ε → ε < 1 →
      c * (t + log (1 / ε) / log (exp 1 + log (1 / ε) / t)) ≤ r t ε ∧
        r t ε ≤ C * (t + log (1 / ε) / log (exp 1 + log (1 / ε) / t))) ∧
    (∀ t ε q : ℝ, 0 < t → 0 < ε → ε < 1 → 0 < q → r t ε < exp q * t + log (1 / ε) / q)

/-- The block `jacobianger`: truncating the expansion at degree `O(r(|t|, ε))` gives error `ε`.
One constant `C`, chosen first, serves every `t ≠ 0` and `ε ∈ (0, 1/e)`: the even truncation has
degree at most `C r(|t|, ε)`, the odd one at most `C r(|t|, ε) + 1`, and both are within `ε` on
`[−1, 1]`. -/
def BlockTruncation : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 / exp 1 →
    ∃ R : ℕ,
      ((cosPoly t R).natDegree : ℝ) ≤ C * r |t| ε ∧
        ((sinPoly t R).natDegree : ℝ) ≤ C * r |t| ε + 1 ∧
        ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          |cos (t * x) - (cosPoly t R).eval x| ≤ ε ∧ |sin (t * x) - (sinPoly t R).eval x| ≤ ε

/-- The statement of item `JACOBIANGER`. -/
def Statement : Prop :=
  BesselReal ∧ JacobiAnger ∧ LC16 ∧ Eq55 ∧ Eq56 ∧ LC17 ∧ Def52 ∧ Lemma57 ∧ Lemma59 ∧
    BlockTruncation

end QCertBench.JACOBIANGER
