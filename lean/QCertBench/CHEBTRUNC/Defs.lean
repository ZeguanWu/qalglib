import Mathlib

/-!
# CHEBTRUNC — definitions (frozen)

Source: `ATAP`, L. N. Trefethen, *Approximation Theory and Approximation Practice*, the author's
2010 sample draft of Chapters 1–8 (`people.maths.ox.ac.uk/trefethen/trefethen_sample.pdf`,
SHA-256 `6b1d0abdcad246e10442977dc1ebaf49ddf330d607e239c2ea75266821b85415`). The SIAM editions
(2013, 2019) were not read. Page numbers below are the draft's printed page numbers.

* **Chebyshev polynomials** `T_k` are Mathlib's `Polynomial.Chebyshev.T ℝ k`, evaluated at a real
  point and read in `ℂ` (Ch. 3, p. 12: `T_k(x) = (z^k + z^{-k})/2` with `x = (z + z^{-1})/2`;
  Mathlib's `T_real_cos`: `T_k(cos θ) = cos kθ`).
* **Chebyshev points** (Ch. 2, p. 5): `x_j = cos(jπ/n)`, `0 ≤ j ≤ n`.
* **Chebyshev coefficients** (Ch. 3, Theorem 3.1, p. 13): `a_k = (2/π) ∫_{-1}^{1} f(x) T_k(x) /
  √(1 - x²) dx`, with `2/π` replaced by `1/π` for `k = 0`. The functions here are complex-valued
  on `[-1, 1]`.
* **Chebyshev truncation** (Ch. 4, p. 19): `f_n(x) = Σ_{k=0}^{n} a_k T_k(x)`.
* **Bernstein ellipse** (Ch. 8, p. 41): for `ρ > 1`, the image of the circle `|z| = ρ` under the
  Joukowsky map `x = (z + z^{-1})/2` is the ellipse with foci `±1` and semi-axes `(ρ + ρ⁻¹)/2`
  and `(ρ - ρ⁻¹)/2`; `E_ρ` is "the open region bounded by this ellipse".
-/

namespace QCertBench.CHEBTRUNC

open Polynomial Polynomial.Chebyshev Real

/-- The Chebyshev points of the `(n + 1)`-point grid, `x_j = cos(jπ/n)` (ATAP Ch. 2, p. 5). -/
noncomputable def chebPt (n j : ℕ) : ℝ := Real.cos (j * π / n)

/-- The value `T_k(x)` of the Chebyshev polynomial at a real point, read in `ℂ`. -/
noncomputable def chebT (k : ℕ) (x : ℝ) : ℂ := (((T ℝ k).eval x : ℝ) : ℂ)

/-- The Chebyshev coefficient `a_k` of `f` on `[-1, 1]` (ATAP Theorem 3.1, p. 13):
`a_k = (2/π) ∫_{-1}^{1} f(x) T_k(x) / √(1 - x²) dx`, and `1/π` in place of `2/π` for `k = 0`. -/
noncomputable def chebCoeff (f : ℝ → ℂ) (k : ℕ) : ℂ :=
  ((if k = 0 then 1 / π else 2 / π : ℝ) : ℂ) *
    ∫ x in (-1 : ℝ)..1, f x * chebT k x / (√(1 - x ^ 2) : ℝ)

/-- The degree-`n` Chebyshev truncation `f_n(x) = Σ_{k=0}^{n} a_k T_k(x)` (ATAP Ch. 4, p. 19). -/
noncomputable def chebTrunc (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), chebCoeff f k * chebT k x

/-- The open Bernstein ellipse `E_ρ` (ATAP Ch. 8, p. 41): the open region bounded by the ellipse
with foci `±1` and semi-axes `(ρ + ρ⁻¹)/2` and `(ρ - ρ⁻¹)/2`, the image of `|z| = ρ` under
`z ↦ (z + z⁻¹)/2`. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ :=
  {w | (w.re / ((ρ + ρ⁻¹) / 2)) ^ 2 + (w.im / ((ρ - ρ⁻¹) / 2)) ^ 2 < 1}

/-- `p` is a degree-`n` Chebyshev interpolant of `f` (ATAP Ch. 2, p. 6): a polynomial of degree at
most `n` with `p(x_j) = f(x_j)` at the `n + 1` Chebyshev points. -/
def IsChebInterp (f : ℝ → ℂ) (n : ℕ) (p : ℂ[X]) : Prop :=
  p.natDegree ≤ n ∧ ∀ j ≤ n, p.eval (chebPt n j : ℂ) = f (chebPt n j)

end QCertBench.CHEBTRUNC
