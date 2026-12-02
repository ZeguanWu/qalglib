import QCertBench.CIRCUIT.Model

/-!
# ODETAYLORLS: a linear ODE encoded as a linear system by truncated Taylor series (definitions)

Item `ODETAYLORLS` (`items/ODETAYLORLS/ITEM.md`), library block `odetaylorls` (family ODE). This
file only defines; `QCertBench.ODETAYLORLS.Statement` states the item's claims. Every definition
below is part of the frozen statement. Mathlib comes in through item CIRCUIT's model, none of whose
definitions is used.

## Source

D. W. Berry, A. M. Childs, A. Ostrander, G. Wang, *Quantum algorithm for linear differential
equations with exponentially improved dependence on precision*, arXiv:1701.03684v2 (`BCOW17`):
§2 (Eqs. (1)–(15), Definition 1), §3 (Lemmas 2–4, Theorem 5), §4 (Theorem 6), §5 (Theorem 7 and the
remark after it), Appendix A (Lemmas 10–12). Formulas checked against rendered pages on 2026-11-12
(pp. 2–13, 17–19).

## Model (each point is a reading choice listed in `ITEM.md`)

* **Matrices and norms.** `A` is an `N × N` complex matrix; `‖·‖` on matrices is the spectral norm
  (BCOW17 p. 2: "`‖·‖` denotes the spectral norm"), Mathlib's `L2` operator norm
  (`Matrix.Norms.L2Operator`), and on vectors the Euclidean norm (`EuclideanSpace`).
* **The matrix `C_{m,k,p}(M)`** (Definition 1, Eq. (6)) acts on `ℂ^{d+1} ⊗ ℂ^N`, `d = m(k+1)+p`,
  the first register labelling the blocks `0, …, d` (`cMat`); its block `⟨l|C|l'⟩` is the sum of
  the four terms of Eq. (6), each term a Kronecker delta in `l, l'` times `I` or `M/j` (`cBlock`).
* **The linear system** (Eqs. (7), (9), (10)): the right-hand side `|0⟩|x_in⟩ + h Σ_{i<m}
  |i(k+1)+1⟩|b⟩` (`rhs`), the solution `|x⟩ = C_{m,k,p}(Ah)⁻¹ (…)` (`sol`, Mathlib's matrix
  inverse), and its blocks `|x_{i,j}⟩` at the position `i(k+1)+j` (`blk`).
* **The solution of the differential equation** (Eq. (26)): `x(t) = exp(At) x_in + (exp(At) −
  I)A⁻¹ b` with `(exp(At) − I)A⁻¹` read as its series `Σ_n t^{n+1}/(n+1)! Aⁿ`, which needs no inverse
  (`phiInt`, `odeSol`; the block's edge `odetaylorls → matexp`).
* **The final-time weight** (Theorem 7): `g = max_{t∈[0,mh]} ‖x(t)‖/‖x(mh)‖` (`gRatio`), and the
  probability of obtaining one of the final-time blocks `|x_{m,j}⟩`, `j = 0, …, p`, when the first
  register of `|x⟩/‖|x⟩‖` is measured in the standard basis (`finalProb`).
-/

namespace QCertBench.ODETAYLORLS

open Matrix
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

/-- The number of blocks of the linear system: `d + 1` with `d = m(k+1)+p` (Definition 1). -/
def dim (m k p : ℕ) : ℕ :=
  m * (k + 1) + p + 1

variable {N : ℕ}

/-- **The block `⟨l|C_{m,k,p}(M)|l'⟩`** of Definition 1, Eq. (6), term by term:
`Σ_{j=0}^d |j⟩⟨j| ⊗ I − Σ_{i=0}^{m-1} Σ_{j=1}^k |i(k+1)+j⟩⟨i(k+1)+j−1| ⊗ M/j
− Σ_{i=0}^{m-1} Σ_{j=0}^k |(i+1)(k+1)⟩⟨i(k+1)+j| ⊗ I − Σ_{j=d−p+1}^d |j⟩⟨j−1| ⊗ I`, with
`d − p + 1 = m(k+1)+1`. -/
def cBlock (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) (l l' : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (if l = l' then (1 : Matrix (Fin N) (Fin N) ℂ) else 0)
    - ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Icc 1 k,
        (if l = i * (k + 1) + j ∧ l' = i * (k + 1) + j - 1 then (j : ℂ)⁻¹ • M else 0)
    - ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (k + 1),
        (if l = (i + 1) * (k + 1) ∧ l' = i * (k + 1) + j then (1 : Matrix (Fin N) (Fin N) ℂ)
          else 0)
    - ∑ j ∈ Finset.Icc (m * (k + 1) + 1) (m * (k + 1) + p),
        (if l = j ∧ l' = j - 1 then (1 : Matrix (Fin N) (Fin N) ℂ) else 0)

/-- **`C_{m,k,p}(M)`** (BCOW17 Definition 1, Eq. (6)): the `(d+1)N × (d+1)N` matrix with the blocks
`cBlock`, the first register (`Fin (d+1)`) the block label. -/
def cMat (m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (dim m k p) × Fin N) (Fin (dim m k p) × Fin N) ℂ :=
  Matrix.of fun x y => cBlock m k p M x.1 y.1 x.2 y.2

/-- **The right-hand side of the linear system** (Eq. (7)): `|0⟩|x_in⟩ + h Σ_{i=0}^{m-1}
|i(k+1)+1⟩|b⟩`. -/
def rhs (m k p : ℕ) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin (dim m k p) × Fin N) :=
  WithLp.toLp 2 fun y =>
    (if (y.1 : ℕ) = 0 then xin y.2 else 0) +
      (h : ℂ) * ∑ i ∈ Finset.range m, (if (y.1 : ℕ) = i * (k + 1) + 1 then b y.2 else 0)

/-- **The solution of the linear system** (Eq. (9)): `|x⟩ = C_{m,k,p}(Ah)⁻¹ (|0⟩|x_in⟩ + h Σ_i
|i(k+1)+1⟩|b⟩)`, with Mathlib's matrix inverse. -/
def sol (m k p : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (h : ℝ) (xin b : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin (dim m k p) × Fin N) :=
  toEuclideanCLM (𝕜 := ℂ) (cMat m k p ((h : ℂ) • A))⁻¹ (rhs m k p h xin b)

/-- **The block at the position `l`** of a vector of `ℂ^{D} ⊗ ℂ^N` (Eq. (10): `|x_{i,j}⟩` is the block
at `l = i(k+1)+j`, and `|x_{m,j}⟩` at `l = m(k+1)+j`); `0` when `l ≥ D`. -/
def blk {D : ℕ} (v : EuclideanSpace ℂ (Fin D × Fin N)) (l : ℕ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun a => if hl : l < D then v (⟨l, hl⟩, a) else 0

/-- **`(exp(At) − I)A⁻¹` as a series** (Eq. (26) and the block's edge to `matexp`):
`Σ_{n≥0} t^{n+1}/(n+1)! Aⁿ`, which needs no inverse, so `A` may be singular. -/
def phiInt (A : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑' n : ℕ, ((t : ℂ) ^ (n + 1) / ((n + 1)! : ℂ)) • A ^ n

/-- **The solution of `dx/dt = Ax + b`, `x(0) = x_in`** (Eq. (26)): `x(t) = exp(At) x_in +
(exp(At) − I)A⁻¹ b`, the second term as `phiInt`. -/
def odeSol (A : Matrix (Fin N) (Fin N) ℂ) (xin b : EuclideanSpace ℂ (Fin N)) (t : ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) xin +
    toEuclideanCLM (𝕜 := ℂ) (phiInt A t) b

/-- **`g = max_{t ∈ [0, T]} ‖x(t)‖ / ‖x(T)‖`** (Theorem 7, with `T = mh`). -/
def gRatio (A : Matrix (Fin N) (Fin N) ℂ) (xin b : EuclideanSpace ℂ (Fin N)) (T : ℝ) : ℝ :=
  sSup ((fun t => ‖odeSol A xin b t‖ / ‖odeSol A xin b T‖) '' Set.Icc 0 T)

/-! ## The scalar system and the Taylor series (Lemma 2, Appendix A) -/

/-- **`C_{m,k,p}(λ)` for `λ ∈ ℂ`** (Lemma 2): the `(d+1) × (d+1)` matrix of Eq. (6) with `N = 1`. -/
def cScalar (m k p : ℕ) (z : ℂ) : Matrix (Fin (dim m k p)) (Fin (dim m k p)) ℂ :=
  Matrix.of fun l l' => cBlock (N := 1) m k p (fun _ _ => z) l l' 0 0

/-- **`T_k(z) = Σ_{j=0}^k z^j/j!`** (Eq. (3); Lemma 10). -/
def taylorT (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), z ^ j / (j ! : ℂ)

/-- **`T_{b,k}(z) = Σ_{j=b}^k b! z^{j−b}/j!`** (Eq. (29); Lemma 11). -/
def taylorTb (b k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc b k, (b ! : ℂ) * z ^ (j - b) / (j ! : ℂ)

/-- **`S_k(z) = Σ_{j=1}^k z^{j−1}/j!`** (Eq. (4); Lemma 12). -/
def taylorS (k : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 k, z ^ (j - 1) / (j ! : ℂ)

/-- **`I_0(2) = Σ_{j≥0} (1/j!)²`** (Lemma 2 and Eq. (50): the modified Bessel function of the first kind
`I_0(x) = Σ_j (x/2)^{2j}/(j!)²` at `x = 2`). -/
def I0two : ℝ :=
  ∑' j : ℕ, (1 / (j ! : ℝ)) ^ 2

/-- **The probability of the final-time blocks** (the remark after Theorem 7): measuring the first
register of `|x⟩/‖|x⟩‖` in the standard basis gives a label `m(k+1)+j`, `j ∈ {0, …, p}`, with
probability `Σ_j ‖|x_{m,j}⟩‖² / ‖|x⟩‖²`. -/
def finalProb (m k p : ℕ) (x : EuclideanSpace ℂ (Fin (dim m k p) × Fin N)) : ℝ :=
  (∑ j ∈ Finset.range (p + 1), ‖blk x (m * (k + 1) + j)‖ ^ 2) / ‖x‖ ^ 2

end

end QCertBench.ODETAYLORLS
