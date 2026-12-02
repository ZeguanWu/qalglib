import Mathlib

/-!
# PDEFDM: the high-order finite-difference Laplacian of Childs–Liu–Ostrander §3 (statement)

Item `PDEFDM` (`items/PDEFDM/ITEM.md`), library block `pdefdm` (family PDE). This file states; it
proves nothing. `QCertBench.PDEFDM.Main` proves `statement : Statement`.

## Source

A. M. Childs, J.-P. Liu, A. Ostrander, *High-precision quantum algorithms for partial differential
equations*, arXiv:2002.07868v2 (library source `CLO20`, registry key `arxiv:2002.07868`), §3,
pp. 6–13. Formulas checked on rendered pages 6–14.
* (3.3)–(3.4), p. 7: `f″(0) ≈ h⁻² ∑_{j=−k}^k r_j f(jh)` with
  `r_j := 2(−1)^{j+1}(k!)²/(j²(k−j)!(k+j)!)` for `j ∈ [k]`, `r_0 := −2∑_{j=1}^k r_j`, `r_{−j} := r_j`.
* (3.7), p. 7: "Define the `2n × 2n` matrix `S` to have entries `S_{i,j} = δ_{i,j+1 mod 2n}`";
  `L = r_0 I + ∑_{j=1}^k r_j (S^j + S^{−j})`, the grid `x_j = πj/n` (`h = π/n`).
* **Lemma 2** (pp. 8–9): "For `k < (6/π²)^{1/3} n^{2/3}`, the matrix `L` … has condition number
  `κ(L) = O(n²)`." Its proof: (3.8) `|r_j| ≤ 2/j²`, by (3.9); (3.10)–(3.11) and `‖L‖ ≤ 4π²/3`; "the
  all-ones vector is a zero eigenvector"; (3.12)–(3.13) the eigenvalues
  `λ_l = r_0 + ∑_{j=1}^k r_j(ω^{lj} + ω^{−lj}) = r_0 + ∑_{j=1}^k 2r_j cos(πlj/n)`, `ω := exp(πi/n)`;
  (3.16) `|λ_1 + (π²/n²)∑_{j=1}^k r_j j²| ≤ π⁴k³/(6n⁴)`; (3.17)–(3.23) `−∑_{j=1}^k r_j j² = −1`;
  (3.24) `λ_1 ≤ −π²/n² + π⁴k³/(6n⁴)`; (3.26)–(3.27).
* **Lemma 3** (p. 9): "The matrix `L′ := L ⊗ I^{⊗d−1} + I ⊗ L ⊗ I^{⊗d−2} + ⋯ + I^{⊗d−1} ⊗ L` has
  condition number `κ(L′) = O(dn²)`." Its proof: "By the triangle inequality for spectral norms,
  `‖L′‖ ≤ d‖L‖`"; the all-ones vector lies in the kernel.

**Not stated** (issues in `ITEM.md`): the condition-number claims of Lemmas 2–3 (`L` is singular,
and the proof bounds only `λ_1`: PDEFDM-1); Lemma 1 (quoted from [18], PDE-1), Lemma 4 and Theorem 1
(a scope exclusion with a cited dependency; PDEFDM-2); §3.5 (rule 5, PDEFDM-4).

## Model (each point is a reading choice in `ITEM.md`)

* The grid has `2n` points, indices `Fin (2 * n)`, and `(Fin d → Fin (2 * n))` in `d` dimensions.
  Matrices are complex, with Mathlib's L2 operator norm (`open scoped Matrix.Norms.L2Operator`),
  the spectral norm of CLO20.
* `coeff k j` is `r_j` for `1 ≤ j ≤ k` and `coeff0 k` is `r_0`; `r_{−j} = r_j` enters through
  `S^{−j}`, Mathlib's `zpow` of the invertible matrix `S`.
* `lapD d n k` is `L′`, written as the sum over the directions `i` of the operator that applies `L`
  to the `i`-th index and the identity to the others (the printed sum of Kronecker products).
* `fourierVec n l` is `m ↦ ω^{lm}`, the eigenvector of the circulant `L` for `λ_l`.
-/

namespace QCertBench.PDEFDM

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-- **CLO20 (3.4)**, `r_j = 2(−1)^{j+1}(k!)²/(j²(k−j)!(k+j)!)` for `j ∈ [k] = {1, …, k}`. -/
noncomputable def coeff (k j : ℕ) : ℝ :=
  2 * (-1) ^ (j + 1) * (k.factorial : ℝ) ^ 2 /
    ((j : ℝ) ^ 2 * ((k - j).factorial : ℝ) * ((k + j).factorial : ℝ))

/-- **CLO20 (3.4)**, `r_0 = −2∑_{j=1}^k r_j`. -/
noncomputable def coeff0 (k : ℕ) : ℝ :=
  -2 * ∑ j ∈ Icc 1 k, coeff k j

/-- **CLO20 (3.7)**, the `2n × 2n` cyclic shift `S_{i,j} = δ_{i, j+1 mod 2n}`. -/
def shift (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  Matrix.of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % (2 * n) then 1 else 0

/-- **CLO20 (3.7)**, the order-`2k` central-difference Laplacian on `2n` periodic grid points,
`L = r_0 I + ∑_{j=1}^k r_j (S^j + S^{−j})`. -/
noncomputable def lap (n k : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  (coeff0 k : ℂ) • 1 +
    ∑ j ∈ Icc 1 k, (coeff k j : ℂ) • (shift n ^ (j : ℤ) + shift n ^ (-(j : ℤ)))

/-- **CLO20 Lemma 3**, `L′ = L ⊗ I^{⊗d−1} + I ⊗ L ⊗ I^{⊗d−2} + ⋯ + I^{⊗d−1} ⊗ L` on
`(2n)^d` grid points: its term `i` applies `L` to index `i` and the identity to the others. -/
noncomputable def lapD (d n k : ℕ) : Matrix (Fin d → Fin (2 * n)) (Fin d → Fin (2 * n)) ℂ :=
  ∑ i : Fin d, Matrix.of fun a b => if ∀ i' ≠ i, a i' = b i' then lap n k (a i) (b i) else 0

/-- `ω = exp(πi/n)` (CLO20 p. 8). -/
noncomputable def omega (n : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / n)

/-- The Fourier vector `m ↦ ω^{lm}` on the `2n` grid points. -/
noncomputable def fourierVec (n l : ℕ) : Fin (2 * n) → ℂ :=
  fun m => omega n ^ (l * (m : ℕ))

/-- The product Fourier vector `m ↦ ∏_i ω^{l_i m_i}` on the `(2n)^d` grid points. -/
noncomputable def fourierVecD {d : ℕ} (n : ℕ) (l : Fin d → ℕ) : (Fin d → Fin (2 * n)) → ℂ :=
  fun m => ∏ i, fourierVec n (l i) (m i)

/-- **CLO20 (3.13)**, `λ_l = r_0 + ∑_{j=1}^k 2r_j cos(πlj/n)`. -/
noncomputable def eigval (n k l : ℕ) : ℝ :=
  coeff0 k + ∑ j ∈ Icc 1 k, 2 * coeff k j * Real.cos (Real.pi * l * j / n)

/-- **CLO20 (3.8)**: `|r_j| ≤ 2/j²` for `j ∈ [k]`. -/
def Eq38 : Prop :=
  ∀ k j : ℕ, 1 ≤ j → j ≤ k → |coeff k j| ≤ 2 / (j : ℝ) ^ 2

/-- **CLO20 (3.17)–(3.23)**: `−∑_{j=1}^k r_j j² = −1`, for `k ≥ 1`. -/
def Eq323 : Prop :=
  ∀ k : ℕ, 1 ≤ k → -∑ j ∈ Icc 1 k, coeff k j * (j : ℝ) ^ 2 = -1

/-- **CLO20 (3.10)–(3.11)**: `‖L‖ ≤ 4π²/3`. -/
def NormBound : Prop :=
  ∀ n k : ℕ, 1 ≤ n → ‖lap n k‖ ≤ 4 * Real.pi ^ 2 / 3

/-- **CLO20 p. 8**: "the all-ones vector is a zero eigenvector" of `L`. -/
def ZeroRowSums : Prop :=
  ∀ n k : ℕ, 1 ≤ n → (lap n k).mulVec (fun _ => 1) = 0

/-- **CLO20 (3.12)–(3.13)**: `L` is circulant with eigenvectors `m ↦ ω^{lm}` and eigenvalues
`λ_l = r_0 + ∑_{j=1}^k r_j(ω^{lj} + ω^{−lj}) = r_0 + ∑_{j=1}^k 2r_j cos(πlj/n)`. -/
def Eigenpairs : Prop :=
  ∀ n k l : ℕ, 1 ≤ n →
    (lap n k).mulVec (fourierVec n l) = (eigval n k l : ℂ) • fourierVec n l ∧
    (eigval n k l : ℂ) = (coeff0 k : ℂ) +
      ∑ j ∈ Icc 1 k, (coeff k j : ℂ) * (omega n ^ ((l * j : ℕ) : ℤ) + omega n ^ (-((l * j : ℕ) : ℤ)))

/-- **CLO20 (3.16), (3.24) and (3.26)–(3.27)**: for `k ≥ 1`,
`|λ_1 + (π²/n²)∑_{j=1}^k r_j j²| ≤ π⁴k³/(6n⁴)` and `λ_1 ≤ −π²/n² + π⁴k³/(6n⁴)`; and if
`k < (6/π²)^{1/3} n^{2/3}`, then `λ_1 ≤ −(π²/n²)(1 − π²k³/(6n²)) < 0`. -/
def Lambda1 : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    |eigval n k 1 + Real.pi ^ 2 / (n : ℝ) ^ 2 * ∑ j ∈ Icc 1 k, coeff k j * (j : ℝ) ^ 2| ≤
        Real.pi ^ 4 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 4) ∧
      eigval n k 1 ≤ -(Real.pi ^ 2 / (n : ℝ) ^ 2) + Real.pi ^ 4 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 4) ∧
      ((k : ℝ) < (6 / Real.pi ^ 2) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) →
        eigval n k 1 ≤ -(Real.pi ^ 2 / (n : ℝ) ^ 2) *
            (1 - Real.pi ^ 2 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) ∧
          -(Real.pi ^ 2 / (n : ℝ) ^ 2) * (1 - Real.pi ^ 2 * (k : ℝ) ^ 3 / (6 * (n : ℝ) ^ 2)) < 0)

/-- **CLO20 Lemma 3's proof**: `‖L′‖ ≤ d‖L‖`, and the all-ones vector is in the kernel of `L′`. -/
def KronNorm : Prop :=
  ∀ d n k : ℕ, 1 ≤ n →
    ‖lapD d n k‖ ≤ d * ‖lap n k‖ ∧ (lapD d n k).mulVec (fun _ => 1) = 0

/-- **The eigenpairs of `L′`**: `m ↦ ∏_i ω^{l_i m_i}` is an eigenvector with eigenvalue
`λ_{l_1} + ⋯ + λ_{l_d}` (the spectrum of `L′` that Lemma 3's proof uses). -/
def KronEigen : Prop :=
  ∀ d n k : ℕ, 1 ≤ n → ∀ l : Fin d → ℕ,
    (lapD d n k).mulVec (fourierVecD n l) = ((∑ i, eigval n k (l i) : ℝ) : ℂ) • fourierVecD n l

/-- The statement of item `PDEFDM`: the facts about the difference operators of CLO20 §3.1–3.2
that the proofs of Lemmas 2–3 establish. -/
def Statement : Prop :=
  Eq38 ∧ Eq323 ∧ NormBound ∧ ZeroRowSums ∧ Eigenpairs ∧ Lambda1 ∧ KronNorm ∧ KronEigen

end QCertBench.PDEFDM
