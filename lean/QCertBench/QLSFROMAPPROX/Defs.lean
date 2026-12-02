import QCertBench.CAUCHY.Statement

/-!
# QLSFROMAPPROX: definitions

Item `QLSFROMAPPROX` (`items/QLSFROMAPPROX/ITEM.md`), library block `qlsfromapprox` (family CKS). Source:
A. M. Childs, R. Kothari, R. D. Somma, *Quantum algorithm for systems of linear equations with exponentially
improved dependence on precision*, SIAM J. Comput. 46, 1920 (2017), arXiv:1511.02306**v2** (`CKS`), §2.2,
Proposition 9 and Corollary 10 (pp. 9–10).

Two definitions, both small:
* `funOf hA g`, the operator `g(A)` of a Hermitian `A` and a function `g` on the reals (Corollary 10's `f(A)` and
  `T_i(A)`): item CAUCHY's frozen `hermFun` (accepted), which applies a function to the eigenvalues in Mathlib's
  eigenbasis, with `g` evaluated at the real eigenvalues (R4 in `ITEM.md`);
* `unitOf v = v/‖v‖`, the normalized state of Proposition 9 and Corollary 10 (`|x⟩ = C|ψ⟩/‖C|ψ⟩‖`); for `v = 0`
  it is `0` (Lean's `0⁻¹ = 0`), a case the claims exclude or prove impossible.
-/

namespace QCertBench.QLSFROMAPPROX

noncomputable section

/-- **`g(A)`** for a Hermitian `A` and `g : ℝ → ℂ` (CKS Corollary 10's `f(A)`, `T_i(A)`): item CAUCHY's
`hermFun`, `U diag(g(λ_j)) U†` in Mathlib's eigenbasis, with `g` applied to the real eigenvalues `λ_j`. -/
def funOf {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (g : ℝ → ℂ) : Matrix ι ι ℂ :=
  CAUCHY.hermFun hA fun z => g z.re

/-- **The normalized vector** `v/‖v‖` (CKS Proposition 9: `|x⟩ := C|ψ⟩/‖C|ψ⟩‖`). -/
def unitOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (v : E) : E :=
  ((‖v‖ : ℂ))⁻¹ • v

end

end QCertBench.QLSFROMAPPROX
