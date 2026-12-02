import QCertBench.APPROXEXP.Statement
import QCertBench.QSPCHAR.Statement

/-!
# APPROXERF: the definitions (model)

Item `APPROXERF` (`items/APPROXERF/ITEM.md`), library block `approxerf`. This file defines the objects of
G. H. Low, I. L. Chuang, *Hamiltonian simulation by uniform spectral amplification*, arXiv:1707.05391v1
(`LC17a`), Appendix A, pp. 26–28: Eqs. (61)–(63) and (69)–(72). `QCertBench.APPROXERF.Statement` states the
claims about them. Both files are frozen.

Each point is a reading choice in `ITEM.md`:
* `besselI j β` is the modified Bessel function of the first kind `I_j(β)` of natural order, by its power
  series (DLMF 10.25.2); Mathlib v4.35.0 has none. `Statement.BesselIJ` ties it to Mathlib's
  `Complex.besselJ`: `I_j(β) = (−i)^j J_j(iβ)` (R2).
* `erf x = (2/√π) ∫₀ˣ e^{−t²} dt`, the standard error function; Mathlib v4.35.0 has none (R3).
* The polynomials are real polynomials in Mathlib's `Polynomial.Chebyshev.T ℝ` (block `cheb`), written as
  printed (R4): `pExp` is (62), `pGauss` the first form of (69), `pErf` is (70), `pErfShift` the
  polynomial of Corollary 5.
* `epsExp β n` is the right-hand side of (63), `2e^{−β} ∑_{j>n} |I_j(β)|`; the claim that it is the maximum
  error is `Statement.Eq63`. A maximum over `[−1, 1]` is `IsGreatest` of `errImage` (R5).
-/

namespace QCertBench.APPROXERF

open Polynomial

noncomputable section

/-- **`I_j(β)`**, the modified Bessel function of the first kind of natural order `j` (`LC17a`, after (61)),
by its power series `I_j(β) = ∑_{m ≥ 0} (β/2)^{j+2m} / (m! (j+m)!)`. -/
def besselI (j : ℕ) (β : ℝ) : ℝ :=
  ∑' m : ℕ, (β / 2) ^ (j + 2 * m) / ((m.factorial : ℝ) * ((j + m).factorial : ℝ))

/-- **`f_{exp,β}(x) = e^{−β(x+1)}`** (`LC17a` (61)). -/
def fExp (β x : ℝ) : ℝ := Real.exp (-β * (x + 1))

/-- **`p_{exp,β,n}`** (`LC17a` (62)): `e^{−β} (I_0(β) + 2 ∑_{j=1}^n I_j(β) T_j(−x))`. -/
def pExp (β : ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C (Real.exp (-β)) *
    (Polynomial.C (besselI 0 β) +
      2 * ∑ j ∈ Finset.Icc 1 n, Polynomial.C (besselI j β) * (Chebyshev.T ℝ j).comp (-X))

/-- **`ε_{exp,β,n}`**, the right-hand side of `LC17a` (63): `2e^{−β} ∑_{j=n+1}^∞ |I_j(β)|`. -/
def epsExp (β : ℝ) (n : ℕ) : ℝ :=
  2 * Real.exp (-β) * ∑' j : ℕ, |besselI (n + 1 + j) β|

/-- The set of errors `|p(x) − f(x)|` over `x ∈ [−1, 1]`; "`max_{x∈[−1,1]} |p(x) − f(x)| = v`" is
`IsGreatest (errImage p f) v`. -/
def errImage (p : ℝ[X]) (f : ℝ → ℝ) : Set ℝ :=
  (fun x => |p.eval x - f x|) '' Set.Icc (-1 : ℝ) 1

/-- **`p_{gauss,γ,n}`** (`LC17a` (69), the first form): `p_{exp,γ²/2,n/2}(2x² − 1)`. -/
def pGauss (γ : ℝ) (n : ℕ) : ℝ[X] :=
  (pExp (γ ^ 2 / 2) (n / 2)).comp (2 * X ^ 2 - 1)

/-- **The error function** `erf(x) = (2/√π) ∫₀ˣ e^{−t²} dt`. -/
def erf (x : ℝ) : ℝ :=
  2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)

/-- **`p_{erf,k,n}`** (`LC17a` (70)):
`(2k e^{−k²/2}/√π) (I_0(k²/2) x + ∑_{j=1}^{(n−1)/2} I_j(k²/2) (−1)^j (T_{2j+1}(x)/(2j+1) − T_{2j−1}(x)/(2j−1)))`. -/
def pErf (k : ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C (2 * k * Real.exp (-k ^ 2 / 2) / Real.sqrt Real.pi) *
    (Polynomial.C (besselI 0 (k ^ 2 / 2)) * X +
      ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), Polynomial.C (besselI j (k ^ 2 / 2) * (-1) ^ j) *
        (Polynomial.C (1 / (2 * (j : ℝ) + 1)) * Chebyshev.T ℝ (2 * (j : ℤ) + 1) -
          Polynomial.C (1 / (2 * (j : ℝ) - 1)) * Chebyshev.T ℝ (2 * (j : ℤ) - 1)))

/-- **`p_{erf,k,δ,n}`** (`LC17a` Corollary 5): `p_{erf,2k,n}((x − δ)/2)`. -/
def pErfShift (k δ : ℝ) (n : ℕ) : ℝ[X] :=
  (pErf (2 * k) n).comp (Polynomial.C (1 / 2 : ℝ) * (X - Polynomial.C δ))

end

end QCertBench.APPROXERF
