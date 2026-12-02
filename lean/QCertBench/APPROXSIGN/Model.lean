import QCertBench.APPROXERF.Model

/-!
# APPROXSIGN: the definitions (model)

Item `APPROXSIGN` (`items/APPROXSIGN/ITEM.md`), library block `approxsign`. This file defines the objects of
G. H. Low, I. L. Chuang, *Hamiltonian simulation by uniform spectral amplification*, arXiv:1707.05391v1
(`LC17a`), Lemma 10 (p. 25) and Corollaries 6–7 (p. 29), on top of the frozen definitions of `APPROXERF`
(`erf`, `pErf`, `pErfShift`). `QCertBench.APPROXSIGN.Statement` states the claims about them, together with
A. Gilyén, Y. Su, G. H. Low, N. Wiebe, arXiv:1806.01838v1 (`GSLW`), Lemmas 25 and 29. Both files are frozen.

Each point is a reading choice in `ITEM.md`:
* `kSgn κ ε` is the `k` of `LC17a` (58) and Corollary 6, `k = (√2/κ) log^{1/2}(2/(πε²))`, with the natural
  logarithm (R6).
* `pSgn κ δ ε₁ n` is `p_{sgn,κ,δ,n} = p_{erf,k,δ,n}` of Corollary 6 with `k = kSgn κ ε₁`; the source leaves
  `ε₁` implicit in `k`, so it is a parameter here (R9).
* `pRect κ w ε₁ n` is the polynomial of Corollary 7 with the shift of Lemma 11, `−(w + κ)/2`, in place of
  the printed `+(w + κ)/2`, which gives `−rect` (R10, issue APPROXSIGN-3).
* `sgn` is Mathlib's `Real.sign` (`sign 0 = 0`); no claim evaluates it at its jump (R5).
-/

namespace QCertBench.APPROXSIGN

open Polynomial QCertBench.APPROXERF

noncomputable section

/-- **`k = (√2/κ) log^{1/2}(2/(πε²))`** (`LC17a` (58), Lemma 10; Corollary 6 with `ε₁`). -/
def kSgn (κ ε : ℝ) : ℝ :=
  Real.sqrt 2 / κ * Real.sqrt (Real.log (2 / (Real.pi * ε ^ 2)))

/-- **`p_{sgn,κ,δ,n} = p_{erf,k,δ,n}`** (`LC17a` Corollary 6), with `k = kSgn κ ε₁`. -/
def pSgn (κ δ ε₁ : ℝ) (n : ℕ) : ℝ[X] :=
  pErfShift (kSgn κ ε₁) δ n

/-- **`p_{rect,w,κ,n}`** (`LC17a` Corollary 7, with the shift of Lemma 11; R10):
`½ (p_{sgn,κ,−(w+κ)/2,n+1}(x) + p_{sgn,κ,−(w+κ)/2,n+1}(−x))`. -/
def pRect (κ w ε₁ : ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) *
    (pSgn κ (-(w + κ) / 2) ε₁ (n + 1) + (pSgn κ (-(w + κ) / 2) ε₁ (n + 1)).comp (-X))

end

end QCertBench.APPROXSIGN
