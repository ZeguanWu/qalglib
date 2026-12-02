import QCertBench.APPROXINV.Statement

/-!
# FOURIER1X: definitions

Item `FOURIER1X` (`items/FOURIER1X/ITEM.md`), library block `fourier1x` (family CKS). Source: A. M. Childs,
R. Kothari, R. D. Somma, *Quantum algorithm for systems of linear equations with exponentially improved dependence
on precision*, SIAM J. Comput. 46, 1920 (2017), arXiv:1511.02306**v2** (`CKS`), §3, Lemmas 11–13 (pp. 10–14), and
the coefficient sum (29) of Theorem 3's proof (p. 12).

The domain `D_κ = [−1, −1/κ] ∪ [1/κ, 1]` (p. 10) is item APPROXINV's `domainD` (accepted), reused by name.

Modeling choices (reading choices in `ITEM.md`):
* the grid points `y_j = jΔ_y` (`0 ≤ j < J`) and `z_k = kΔ_z` (`−K ≤ k ≤ K`) of Lemma 11 (R5);
* `h` (18) and `g` (21) are complex valued; `g`'s integrals are iterated interval integrals in the printed order,
  `y` outside (R6);
* the coefficient sum `α` of (29) is the `L¹` norm of the coefficients of `h` (R8).
-/

namespace QCertBench.FOURIER1X

noncomputable section

/-- `CKS` Lemma 11: `y_j = jΔ_y`. -/
def gridY (Δy : ℝ) (j : ℕ) : ℝ :=
  j * Δy

/-- `CKS` Lemma 11: `z_k = kΔ_z`. -/
def gridZ (Δz : ℝ) (k : ℤ) : ℝ :=
  k * Δz

/-- **`CKS` (18)**: `h(x) = (i/√(2π)) Σ_{j=0}^{J−1} Δ_y Σ_{k=−K}^{K} Δ_z z_k e^{−z_k²/2} e^{−ixy_jz_k}`. -/
def hFun (J K : ℕ) (Δy Δz x : ℝ) : ℂ :=
  Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
    ∑ j ∈ Finset.range J, (Δy : ℂ) *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K,
        (Δz : ℂ) * (gridZ Δz k : ℂ) * (Real.exp (-(gridZ Δz k) ^ 2 / 2) : ℂ) *
          Complex.exp (-Complex.I * ((x * gridY Δy j * gridZ Δz k : ℝ) : ℂ))

/-- **`CKS` (21)**: `g(x) = (i/√(2π)) ∫_0^{y_J} dy ∫_{−z_K}^{z_K} dz z e^{−z²/2} e^{−ixyz}`. -/
def gFun (yJ zK x : ℝ) : ℂ :=
  Complex.I / (Real.sqrt (2 * Real.pi) : ℂ) *
    ∫ y in (0 : ℝ)..yJ, ∫ z in (-zK)..zK,
      (z : ℂ) * (Real.exp (-z ^ 2 / 2) : ℂ) * Complex.exp (-Complex.I * ((x * y * z : ℝ) : ℂ))

/-- **`CKS` (29)**: the sum of the absolute values of `h`'s coefficients,
`α = (1/√(2π)) Σ_{j=0}^{J−1} Δ_y Σ_{k=−K}^{K} Δ_z |z_k| e^{−z_k²/2}`. -/
def coeffSum (J K : ℕ) (Δy Δz : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi) *
    ∑ _j ∈ Finset.range J, Δy *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, Δz * |gridZ Δz k| * Real.exp (-(gridZ Δz k) ^ 2 / 2)

end

end QCertBench.FOURIER1X
