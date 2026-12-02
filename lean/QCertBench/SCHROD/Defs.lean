import QCertBench.TROTTER.ExpPath
import QCertBench.DUHAMEL.Basic
import QCertBench.DFT.Defs
import QCertBench.HAMSIM.Sparse
import QCertBench.CIRCUIT.Model

/-!
# SCHROD: Schrödingerisation by the warped phase transformation (definitions)

Item `SCHROD` (`items/SCHROD/ITEM.md`), library block `schrod`, the target of family `SCHR`. This
file only defines; it states and proves nothing. `QCertBench.SCHROD.Statement` states the item's
claims about these definitions.

## Source

S. Jin, N. Liu, Y. Yu, *Quantum simulation of partial differential equations via
Schrödingerisation*, arXiv:2212.13969v1 (library source `JLY22`): Eqs. (3)–(6) (pp. 2–3), Theorem 3
(p. 3), Appendix A, Eqs. (11)–(15) (p. 6), Appendix B with Eq. (16) (p. 7). Formulas checked against
rendered pages 3, 6 and 7 on 2026-11-09.

## Model (each point is a reading choice listed in `ITEM.md`)

* **The matrix.** `H : Matrix ι ι ℂ` over a finite index type `ι` (the source's `D × D` Hermitian
  matrix, or the discretisation of `−∇² + V` on the `M^d` points of the `x` grid). Vectors are
  `EuclideanSpace ℂ ι`; a matrix acts on them by `mv` (Mathlib's `Matrix.toEuclideanCLM`).
* **Eq. (3)** `∂ₜu = −Hu`: `heatSol H u₀ t = e^{−tH} u₀`, with item TROTTER's `expPath (−H) t`, which
  is Mathlib's `NormedSpace.exp (t • (−H))`.
* **Eq. (4)** `w(t, p) = e^{−p} u(t)` for `p > 0`: `warp`.
* **Eq. (14), the even extension.** The source names "the solution" of `∂ₜw = H∂ₚw` (that is,
  `∂ₜw + (∇²ₓ − V)∂ₚw = 0`) with `w(0, p) = e^{−|p|}u₀` without defining it. On an eigenvector of `H`
  with eigenvalue `λ` the equation is the transport equation `∂ₜw = λ∂ₚw`, whose solution along the
  characteristics is `w(t, p) = w(0, p + λt)`. So `evenSol v λ u₀ t p = ∑_a e^{−|p + λ_a t|}⟨v_a, u₀⟩ v_a`
  for an orthonormal eigenbasis `v` of `H` with eigenvalues `λ` (`IsEigenbasis`). It is not
  differentiable on the lines `p = −λ_a t`; `Statement.EvenExtension` states the equation off them.
* **The Fourier transform in `p`**, `fourierP W η = ∫ e^{ipη} W(p) dp`. The source fixes no
  convention; this is the one for which its (15), `i∂ₜw̃ = −η∇²ₓw̃ = ηHw̃`, has the printed sign.
* **Eq. (6).** `μ_j = π(j − N/2)` for `j = 1, …, N` (the label `j : Fin N` stands for `j + 1`),
  `D = diag(μ_1, …, μ_N)`, `H_total = H ⊗ D` (Mathlib's Kronecker product, `x` index first), and
  `w̃(t) = e^{−iH_total t} w̃(0)` with item DUHAMEL's `evol`. The inverse transform in `p` is
  `𝟏 ⊗ F_p⁻¹` with item DFT's `dft N` and `F_p⁻¹ = F_pᴴ`.
* **The max-norm** `‖A‖_max` is the largest entry in absolute value (`entryMax`; JLY22 p. 2);
  sparsity is item HAMSIM's `Sparse.IsRowSparse` ("maximum number of non-zero entries in each
  row").
* **Eq. (16), the projection.** `P̂ = 𝟏 ⊗ ∑_{k ∈ R}|k⟩⟨k|` on the `x` register and the register of
  `p` labels `K`, for a set `R` of labels (`projP`); the measurement `{P̂, 𝟏 − P̂}` (`recoverMeas`) is
  read with CIRCUIT's Born rule `prob` and post-measurement state `post`. It is applied to the
  samples `w(t, p_k)` of the exact solution (`sampled`), at any sample points `p : K → ℝ`.
-/

namespace QCertBench.SCHROD

open Matrix
open scoped Kronecker InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Vectors and matrices -/

/-- A square matrix acting on vectors: Mathlib's `Matrix.toEuclideanCLM`, `x ↦ A x`. -/
abbrev mv {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ) :
    EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := κ) A

/-- `v / ‖v‖`, the quantum state `|v⟩` of a vector `v` (the zero vector for `v = 0`). -/
def normalize {κ : Type*} [Fintype κ] (v : EuclideanSpace ℂ κ) : EuclideanSpace ℂ κ :=
  ((‖v‖ : ℂ))⁻¹ • v

/-- The largest entry in absolute value, `‖A‖_max = max_{j,k} |A_{jk}|` (JLY22 p. 2); `0` for an
empty matrix. -/
def entryMax {α β : Type*} (A : Matrix α β ℂ) : ℝ :=
  ⨆ q : α × β, ‖A q.1 q.2‖

/-! ## The heat equation and the warped phase transformation (Eqs. (3)–(4), (11)–(13)) -/

/-- **Eq. (3)**: the solution `u(t) = e^{−tH} u₀` of `∂ₜu = −Hu`, `u(0) = u₀`. -/
def heatSol (H : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) (t : ℝ) : EuclideanSpace ℂ ι :=
  mv (TROTTER.expPath (-H) t) u₀

/-- **Eq. (4)**, the warped phase transformation: `w(t, p) = e^{−p} u(t)`. -/
def warp (H : Matrix ι ι ℂ) (u₀ : EuclideanSpace ℂ ι) (t p : ℝ) : EuclideanSpace ℂ ι :=
  ((Real.exp (-p) : ℝ) : ℂ) • heatSol H u₀ t

/-! ## The even extension (Eq. (14)) -/

/-- `v` is an orthonormal eigenbasis of `H`, `H v_a = λ_a v_a`. -/
def IsEigenbasis (H : Matrix ι ι ℂ) (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (lam : ι → ℝ) : Prop :=
  ∀ a, mv H (v a) = ((lam a : ℝ) : ℂ) • v a

/-- **Eq. (14)** solved along characteristics: `w(t, p) = ∑_a e^{−|p + λ_a t|}⟨v_a, u₀⟩ v_a`, the
evenly extended initial data `e^{−|p|}u₀` transported by `∂ₜw = λ_a ∂ₚw` on each eigenvector. -/
def evenSol (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι) (t p : ℝ) : EuclideanSpace ℂ ι :=
  ∑ a, (((Real.exp (-|p + lam a * t|) : ℝ) : ℂ) * ⟪v a, u₀⟫_ℂ) • v a

/-- The Fourier transform in `p`, `w̃(η) = ∫ e^{ipη} w(p) dp`. -/
def fourierP (W : ℝ → EuclideanSpace ℂ ι) (η : ℝ) : EuclideanSpace ℂ ι :=
  ∫ p, Complex.exp (Complex.I * ((p * η : ℝ) : ℂ)) • W p

/-! ## The discretisation in `p` (Eq. (6)) -/

/-- `μ_j = π(j − N/2)`, `j = 1, …, N`; the label `j : Fin N` stands for `j + 1`. -/
def mu (N : ℕ) (j : Fin N) : ℝ :=
  Real.pi * (((j : ℕ) : ℝ) + 1 - (N : ℝ) / 2)

/-- `D = diag(μ_1, …, μ_N)`. -/
def Dmat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  diagonal fun j => ((mu N j : ℝ) : ℂ)

/-- **Eq. (6)**: `H_total = H ⊗ D`, the `x` index first. -/
def Htot (H : Matrix ι ι ℂ) (N : ℕ) : Matrix (ι × Fin N) (ι × Fin N) ℂ :=
  H ⊗ₖ Dmat N

/-- **Eq. (6)**: `w̃(t) = e^{−iH_total t} w̃(0)`. -/
def wTilde (H : Matrix ι ι ℂ) (N : ℕ) (w₀ : EuclideanSpace ℂ (ι × Fin N)) (t : ℝ) :
    EuclideanSpace ℂ (ι × Fin N) :=
  mv (DUHAMEL.evol (Htot H N) t) w₀

/-- The inverse transform in `p` on the second register, `𝟏 ⊗ F_p⁻¹`, with `F_p⁻¹ = F_pᴴ`. -/
def backP (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Matrix (ι × Fin N) (ι × Fin N) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ (DFT.dft N)ᴴ

/-! ## Recovering `u(t)` by projection (Eq. (16)) -/

/-- The samples `w(t, p_k)` of the evenly extended solution at the points `p : K → ℝ`, as a vector on
the `x` register and the register of `p` labels: entry `(i, k)` is `w(t, p_k)_i`. -/
def sampled {K : Type*} [Fintype K] (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι) (t : ℝ) (pk : K → ℝ) : EuclideanSpace ℂ (ι × K) :=
  WithLp.toLp 2 fun q => evenSol v lam u₀ t (pk q.2) q.1

/-- `P̂ = 𝟏 ⊗ ∑_{k ∈ R}|k⟩⟨k|`. -/
def projP {K : Type*} [Fintype K] [DecidableEq K] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : Finset K) : EuclideanSpace ℂ (ι × K) →L[ℂ] EuclideanSpace ℂ (ι × K) :=
  mv (diagonal fun q : ι × K => if q.2 ∈ R then (1 : ℂ) else 0)

/-- The two-outcome measurement `{P̂, 𝟏 − P̂}`; outcome `true` is "the `p` label is in `R`". -/
def recoverMeas {K : Type*} [Fintype K] [DecidableEq K] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (R : Finset K) : Bool → (EuclideanSpace ℂ (ι × K) →L[ℂ] EuclideanSpace ℂ (ι × K)) :=
  fun b => if b then projP ι R else 1 - projP ι R

/-- The vector `∑_{k ∈ R} e^{−p_k}|k⟩` on the register of `p` labels. -/
def expVec {K : Type*} [Fintype K] [DecidableEq K] (pk : K → ℝ) (R : Finset K) :
    EuclideanSpace ℂ K :=
  WithLp.toLp 2 fun k => if k ∈ R then ((Real.exp (-pk k) : ℝ) : ℂ) else 0

/-- `|a⟩|b⟩` with the `x` register first: entry `(i, k)` is `b_i a_k`. -/
def prodState {K : Type*} (a : EuclideanSpace ℂ K) (b : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (ι × K) :=
  WithLp.toLp 2 fun q => b q.1 * a q.2

end

end QCertBench.SCHROD
