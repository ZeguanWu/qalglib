import QCertBench.ODETAYLORLS.Defs

/-!
# KROVIODE: Krovi's linear-ODE algorithm without diagonalizability (definitions)

Item `KROVIODE` (`items/KROVIODE/ITEM.md`), library block `kroviode` (family ODE). This file only defines;
`QCertBench.KROVIODE.Statement` states the item's claims. It builds on item ODETAYLORLS's frozen definitions of the
solution `x(t)` (`odeSol`, with the series `phiInt` for `∫₀ᵗ exp(As) ds`, valid for singular `A`) and of
`g = max_{t∈[0,T]} ‖x(t)‖/‖x(T)‖` (`gRatio`).

## Source

H. Krovi, *Improved quantum algorithms for linear and nonlinear differential equations*, Quantum 7, 913 (2023),
arXiv:2202.01054**v5** (`Kro22`): Problem 1 (p. 4), Definition 5 (p. 10), §4 Eqs. (4.1)–(4.22) (pp. 10–12), §5
Lemmas 7–13 and Theorems 3–5 (pp. 12–19), Theorem 7 and its proof (p. 22). Formulas checked against rendered
pages on 2026-11-13.

## Model (each point is a reading choice listed in `ITEM.md`)

* **Matrices and norms.** `A` is any `N × N` complex matrix, vectors are in `EuclideanSpace ℂ (Fin N)`, and `‖·‖` is
  the Euclidean norm and the spectral norm (Mathlib's `L2` operator norm), as in item ODETAYLORLS ("`∥·∥` denotes `l2`
  norm of a vector or a matrix", p. 4).
* **The truncated Taylor step** (Eqs. (4.5)–(4.7), (4.19)): `T_k`, `S_k`, `T_{ℓ,k}` as matrix polynomials, and the
  iterates `y_{i+1} = T_k(Ah) y_i + S_k(Ah) h b`, `y_0 = x_0`.
* **`C(A) = sup_{t∈[0,T]} ‖exp(At)‖`** (Definition 5).
* **The linear system** (Eqs. (4.8)–(4.14)): the registers time `Fin (m+p)`, Taylor `Fin (k+1)` and space `Fin N`;
  `M₁`, `M₂` as printed, `(I − M₁)⁻¹` Mathlib's inverse, and `N` with the Taylor step `M₂(I − M₁)⁻¹` on the time
  steps `i < m` and the identity on the steps `m ≤ i ≤ m+p−2` (reading (c): the printed sums `Σ_{i=0}^{m}` and
  `Σ_{i=m+1}^{m+p−1}` in (4.9) are off by one against (4.22)). `L = I − N`, and `|ψ_in⟩` of Eq. (4.14).
* **The solution state** (reading (f)): `Σ_{i≤m} |i,0,y_i⟩ + Σ_{m<i<m+p} |i,0,y_m⟩ + h Σ_{i<m} |i,1,b⟩`. Eq. (4.22)
  omits the last sum, the `j = 0` term `|ψ_in⟩` of Eq. (4.15) itself.
* **The success probability** (Eq. (5.80)): measuring the time register of `v/‖v‖` gives an outcome in
  `{m, …, m+p−1}` with probability `Σ_{i≥m} ‖v_i‖²/‖v‖²`.
* **The condition number** `κ_L = ‖L‖ ‖L⁻¹‖` (proof of Theorem 4).
-/

namespace QCertBench.KROVIODE

open Matrix QCertBench.ODETAYLORLS
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {N : ℕ}

/-! ## The truncated Taylor step (Eqs. (4.5)–(4.7), (4.19)) -/

/-- **`T_k(M) = Σ_{j=0}^k M^j/j!`** (Eq. (4.6)). -/
def tayT (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ Finset.range (k + 1), ((j ! : ℂ)⁻¹) • M ^ j

/-- **`S_k(M) = Σ_{j=1}^k M^{j−1}/j!`** (Eq. (4.7)). -/
def tayS (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ Finset.Icc 1 k, ((j ! : ℂ)⁻¹) • M ^ (j - 1)

/-- **`T_{ℓ,k}(M) = Σ_{j=0}^{k−ℓ} ℓ! M^j/(ℓ+j)!`** (Eq. (4.19)). -/
def tayTl (l k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ j ∈ Finset.range (k - l + 1), ((l ! : ℂ) / ((l + j) ! : ℂ)) • M ^ j

/-- **The iterates of the truncated Taylor series** (Eq. (4.5)): `y_0 = x_0` and
`y_{i+1} = T_k(Ah) y_i + S_k(Ah) h b`. -/
def ySeq (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (k : ℕ) (x0 b : EuclideanSpace ℂ (Fin N)) :
    ℕ → EuclideanSpace ℂ (Fin N)
  | 0 => x0
  | i + 1 => toEuclideanCLM (𝕜 := ℂ) (tayT k ((h : ℂ) • A)) (ySeq A h k x0 b i) +
      toEuclideanCLM (𝕜 := ℂ) (tayS k ((h : ℂ) • A)) ((h : ℂ) • b)

/-- **`C(A) = sup_{t∈[0,T]} ‖exp(At)‖`** (Definition 5, Eq. (3.18)). -/
def expSup (A : Matrix (Fin N) (Fin N) ℂ) (T : ℝ) : ℝ :=
  sSup ((fun t : ℝ => ‖NormedSpace.exp ((t : ℂ) • A)‖) '' Set.Icc 0 T)

/-! ## The linear system (Eqs. (4.8)–(4.14)) -/

/-- **`M₁ = Σ_{j=0}^{k−1} |j+1⟩⟨j| ⊗ M/(j+1)`** (Eq. (4.10), with `M = Ah`), on the Taylor register `Fin (k+1)`
and the space `Fin N`. -/
def mOne (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (k + 1) × Fin N) (Fin (k + 1) × Fin N) ℂ :=
  Matrix.of fun x y => if (x.1 : ℕ) = y.1 + 1 then (((y.1 : ℕ) + 1 : ℕ) : ℂ)⁻¹ * M x.2 y.2 else 0

/-- **`M₂ = Σ_{j=0}^{k} |0⟩⟨j| ⊗ I`** (Eq. (4.11)). -/
def mTwo (k : ℕ) : Matrix (Fin (k + 1) × Fin N) (Fin (k + 1) × Fin N) ℂ :=
  Matrix.of fun x y => if (x.1 : ℕ) = 0 ∧ x.2 = y.2 then 1 else 0

/-- **The Taylor step `M₂(I − M₁)⁻¹`** (Eqs. (4.9), (4.16)–(4.18)). -/
def stepMat (k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (k + 1) × Fin N) (Fin (k + 1) × Fin N) ℂ :=
  mTwo k * (1 - mOne k M)⁻¹

/-- **`N`** (Eq. (4.9), reading (c)): `Σ_{i<m} |i+1⟩⟨i| ⊗ M₂(I − M₁)⁻¹ + Σ_{m≤i≤m+p−2} |i+1⟩⟨i| ⊗ I` on the time
register `Fin (m+p)`. -/
def nMat (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (m + p) × (Fin (k + 1) × Fin N)) (Fin (m + p) × (Fin (k + 1) × Fin N)) ℂ :=
  Matrix.of fun x y =>
    if (x.1 : ℕ) = y.1 + 1 then
      (if (y.1 : ℕ) < m then stepMat k M x.2 y.2
        else (1 : Matrix (Fin (k + 1) × Fin N) (Fin (k + 1) × Fin N) ℂ) x.2 y.2)
    else 0

/-- **`L = I − N`** (Eq. (4.8)). -/
def lMat (m p k : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (m + p) × (Fin (k + 1) × Fin N)) (Fin (m + p) × (Fin (k + 1) × Fin N)) ℂ :=
  1 - nMat m p k M

/-- **`|ψ_in⟩ = |0,0,x₀⟩ + h Σ_{i=0}^{m−1} |i,1,b⟩`** (Eq. (4.14), unnormalized). -/
def psiIn (m p k : ℕ) (h : ℝ) (x0 b : EuclideanSpace ℂ (Fin N)) :
    Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ :=
  fun x => (if (x.1 : ℕ) = 0 ∧ (x.2.1 : ℕ) = 0 then x0 x.2.2 else 0) +
    (h : ℂ) * (if (x.1 : ℕ) < m ∧ (x.2.1 : ℕ) = 1 then b x.2.2 else 0)

/-- **The solution of `L|y⟩ = |ψ_in⟩`** (Eqs. (4.15)–(4.22), reading (f)):
`Σ_{i≤m} |i,0,y_i⟩ + Σ_{m<i<m+p} |i,0,y_m⟩ + h Σ_{i<m} |i,1,b⟩`. -/
def solState (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (m p k : ℕ) (x0 b : EuclideanSpace ℂ (Fin N)) :
    Fin (m + p) × (Fin (k + 1) × Fin N) → ℂ :=
  fun x => (if (x.2.1 : ℕ) = 0 then ySeq A h k x0 b (min (x.1 : ℕ) m) x.2.2 else 0) +
    (h : ℂ) * (if (x.1 : ℕ) < m ∧ (x.2.1 : ℕ) = 1 then b x.2.2 else 0)

/-- **The condition number `κ_L = ‖L‖ ‖L⁻¹‖`** (proof of Theorem 4, spectral norms). -/
def condNum {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℂ) : ℝ :=
  ‖L‖ * ‖L⁻¹‖

/-- **The success probability** (Eq. (5.80)): measuring the time register of `v/‖v‖` gives an outcome in
`{m, …, m+p−1}` with probability `Σ_{i≥m} ‖v_i‖²/‖v‖²`. -/
def succProb (m p : ℕ) {β : Type*} [Fintype β] (v : Fin (m + p) × β → ℂ) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : Fin (m + p) × β => m ≤ (x.1 : ℕ)), ‖v x‖ ^ 2) /
    ∑ x, ‖v x‖ ^ 2

end

end QCertBench.KROVIODE
