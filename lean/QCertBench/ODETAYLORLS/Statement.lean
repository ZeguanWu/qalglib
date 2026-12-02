import QCertBench.ODETAYLORLS.Defs

/-!
# ODETAYLORLS: a linear ODE encoded as a linear system by truncated Taylor series (statement)

Item `ODETAYLORLS` (`items/ODETAYLORLS/ITEM.md`), library block `odetaylorls`. The definitions are in
`QCertBench.ODETAYLORLS.Defs`; this file states the item's claims and proves nothing.
`QCertBench.ODETAYLORLS.Main` proves `statement : Statement`.

## What is claimed (reading choices in `ITEM.md`)

* `Nonsingular` (BCOW17 p. 3): `C_{m,k,p}(M)` is invertible ("a lower-triangular matrix with nonzero
  diagonal entries").
* `Lemma10`, `Lemma11`, `Lemma12` (pp. 17–19): the truncated Taylor series `T_k`, `T_{b,k}`, `S_k` for
  `|z| ≤ 1`, `Re(z) ≤ 0`; Lemma 12 with `Re(z) ≤ 0`, which its proof uses and its print omits.
* `Lemma2` (p. 5): `I_0(2) < 2.28` and the columns and entries of `C_{m,k,p}(λ)⁻¹`.
* `Lemma3`, `Lemma4` (pp. 7–8): `‖C_{m,k,p}(A)⁻¹‖ ≤ 3κ_V√k(m+p)` and `‖C_{m,k,p}(A)‖ ≤ 2√k`.
* `Theorem5` (p. 8): the condition number of `C_{m,k,p}(A)` is at most `6κ_V k(m+p)`.
* `Theorem6` (p. 9): `‖x(jh) − |x_{j,0}⟩‖ ≤ 2.8κ_V j(‖x_in‖ + mh‖b‖)/(k+1)!` for `j = 0, …, m`.
* `Theorem7` (p. 11): `‖|x_{m,j}⟩‖/‖|x⟩‖ ≥ 1/√(p + 77mg²)` for `j = 0, …, p`, and, for `p = m`, the
  probability of the final-time blocks is at least `1/(78g²)` (the remark after Theorem 7, p. 13).

`A = VDV⁻¹` with `D = diag(λ_0, …, λ_{N−1})` is the source's hypothesis, with `κ_V = ‖V‖‖V⁻¹‖`.
-/

namespace QCertBench.ODETAYLORLS

open Matrix
open scoped Matrix.Norms.L2Operator Nat

/-- **`C_{m,k,p}(M)` is nonsingular** (BCOW17 p. 3: "Note that `C_{m,k,p}(Ah)` is nonsingular, since it
is a lower-triangular matrix with nonzero diagonal entries"), for every `N × N` matrix `M`. -/
def Nonsingular : Prop :=
  ∀ (N m k p : ℕ) (M : Matrix (Fin N) (Fin N) ℂ), IsUnit (cMat m k p M)

/-- **Lemma 10** (p. 17): for `k ∈ ℤ⁺`, `z ∈ ℂ`, `|z| ≤ 1`, `Re(z) ≤ 0`: `|T_k(z) − exp(z)| ≤ 1/(k+1)!` and
`|T_k(z)| ≤ 1 + 1/(k+1)!`. -/
def Lemma10 : Prop :=
  ∀ (k : ℕ) (z : ℂ), 0 < k → ‖z‖ ≤ 1 → z.re ≤ 0 →
    ‖taylorT k z - Complex.exp z‖ ≤ 1 / (k + 1)! ∧ ‖taylorT k z‖ ≤ 1 + 1 / (k + 1)!

/-- **Lemma 11** (p. 18): for `b ∈ ℤ*`, `k ∈ ℤ⁺`, `k ≥ 5`, `b ≤ k`, `z ∈ ℂ`, `|z| ≤ 1`, `Re(z) ≤ 0`:
`|T_{b,k}(z)| ≤ √1.04`. -/
def Lemma11 : Prop :=
  ∀ (b k : ℕ) (z : ℂ), 5 ≤ k → b ≤ k → ‖z‖ ≤ 1 → z.re ≤ 0 → ‖taylorTb b k z‖ ≤ √(1.04 : ℝ)

/-- **Lemma 12, as its proof supports it** (p. 19; printed without `Re(z) ≤ 0`, which is false: `ITEM.md`,
source issues): for `k ∈ ℤ⁺`, `z ∈ ℂ`, `z ≠ 0` (the printed `z⁻¹`), `|z| ≤ 1` and `Re(z) ≤ 0`:
`|S_k(z) − (exp(z) − 1)z⁻¹| ≤ 1/(k+1)!`. -/
def Lemma12 : Prop :=
  ∀ (k : ℕ) (z : ℂ), 0 < k → z ≠ 0 → ‖z‖ ≤ 1 → z.re ≤ 0 →
    ‖taylorS k z - (Complex.exp z - 1) * z⁻¹‖ ≤ 1 / (k + 1)!

/-- **Lemma 2** (p. 5): `I_0(2) < 2.28`, and for `λ ∈ ℂ` with `|λ| ≤ 1` and `Re(λ) ≤ 0`, and `m, k, p ∈ ℤ⁺`
with `k ≥ 5` and `(k+1)! ≥ 2m`, for all `n, l ∈ {0, …, d}`: the column `C_{m,k,p}(λ)⁻¹|l⟩` has norm at most
`√(1.04eI_0(2)(m+p))` (Eq. (27)), and `|⟨n|C_{m,k,p}(λ)⁻¹|l⟩| ≤ √(1.04e)` (Eq. (28)). -/
def Lemma2 : Prop :=
  I0two < 2.28 ∧
    ∀ (z : ℂ) (m k p : ℕ), ‖z‖ ≤ 1 → z.re ≤ 0 → 0 < m → 5 ≤ k → 0 < p → 2 * m ≤ (k + 1)! →
      ∀ n l : Fin (dim m k p),
        √(∑ n', ‖(cScalar m k p z)⁻¹ n' l‖ ^ 2) ≤ √(1.04 * Real.exp 1 * I0two * (m + p)) ∧
          ‖(cScalar m k p z)⁻¹ n l‖ ≤ √(1.04 * Real.exp 1)

/-- **Lemma 3** (p. 7): for `A = VDV⁻¹` with `|λ_i| ≤ 1` and `Re(λ_i) ≤ 0`, and `m, k, p ∈ ℤ⁺` with
`k ≥ 5` and `(k+1)! ≥ 2m`: `‖C_{m,k,p}(A)⁻¹‖ ≤ 3κ_V√k(m+p)`, `κ_V = ‖V‖‖V⁻¹‖`. -/
def Lemma3 : Prop :=
  ∀ (N : ℕ) (A V : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) (m k p : ℕ),
    IsUnit V → A = V * diagonal lam * V⁻¹ → (∀ i, ‖lam i‖ ≤ 1) → (∀ i, (lam i).re ≤ 0) →
    0 < m → 5 ≤ k → 0 < p → 2 * m ≤ (k + 1)! →
    ‖(cMat m k p A)⁻¹‖ ≤ 3 * (‖V‖ * ‖V⁻¹‖) * √(k : ℝ) * (m + p)

/-- **Lemma 4** (p. 8): for `‖A‖ ≤ 1` and `m, k, p ∈ ℤ⁺` with `k ≥ 5`: `‖C_{m,k,p}(A)‖ ≤ 2√k`. -/
def Lemma4 : Prop :=
  ∀ (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) (m k p : ℕ),
    ‖A‖ ≤ 1 → 0 < m → 5 ≤ k → 0 < p → ‖cMat m k p A‖ ≤ 2 * √(k : ℝ)

/-- **Theorem 5** (p. 8): for `A = VDV⁻¹` with `‖A‖ ≤ 1` and `Re(λ_i) ≤ 0`, and `m, k, p ∈ ℤ⁺` with
`k ≥ 5` and `(k+1)! ≥ 2m`, the condition number `κ_C = ‖C‖‖C⁻¹‖` of `C = C_{m,k,p}(A)` satisfies
`κ_C ≤ 6κ_V k(m+p)`. -/
def Theorem5 : Prop :=
  ∀ (N : ℕ) (A V : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) (m k p : ℕ),
    IsUnit V → A = V * diagonal lam * V⁻¹ → ‖A‖ ≤ 1 → (∀ i, (lam i).re ≤ 0) →
    0 < m → 5 ≤ k → 0 < p → 2 * m ≤ (k + 1)! →
    ‖cMat m k p A‖ * ‖(cMat m k p A)⁻¹‖ ≤ 6 * (‖V‖ * ‖V⁻¹‖) * k * (m + p)

/-- **Theorem 6** (p. 9): for `A = VDV⁻¹` with `Re(λ_i) ≤ 0`, `h > 0` with `‖Ah‖ ≤ 1`, `|x_in⟩, |b⟩ ∈ ℂ^N`,
`x(t)` of Eq. (26), and `m, k, p ∈ ℤ⁺` with `k ≥ 5` and `(k+1)! ≥ 2m`, the blocks `|x_{j,0}⟩` of the
solution of the linear system satisfy, for every `j ∈ {0, 1, …, m}`,
`‖x(jh) − |x_{j,0}⟩‖ ≤ 2.8κ_V j(‖x_in‖ + mh‖b‖)/(k+1)!`. -/
def Theorem6 : Prop :=
  ∀ (N : ℕ) (A V : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) (h : ℝ)
    (xin b : EuclideanSpace ℂ (Fin N)) (m k p : ℕ),
    IsUnit V → A = V * diagonal lam * V⁻¹ → (∀ i, (lam i).re ≤ 0) → 0 < h → ‖(h : ℂ) • A‖ ≤ 1 →
    0 < m → 5 ≤ k → 0 < p → 2 * m ≤ (k + 1)! →
    ∀ j ≤ m, ‖odeSol A xin b (j * h) - blk (sol m k p A h xin b) (j * (k + 1))‖ ≤
      2.8 * (‖V‖ * ‖V⁻¹‖) * j * (‖xin‖ + m * h * ‖b‖) / (k + 1)!

/-- **Theorem 7** (p. 11) and the remark after it (p. 13): for `A = VDV⁻¹` with `Re(λ_i) ≤ 0`, `h > 0`
with `‖Ah‖ ≤ 1`, `m, k, p ∈ ℤ⁺` with `k ≥ 5` (the hypothesis of Theorem 6, which the proof uses;
`ITEM.md`) and `(k+1)! ≥ 70κ_V m(‖x_in‖ + mh‖b‖)/‖x(mh)‖` (with `x(mh) ≠ 0`), and
`g = max_{t∈[0,mh]} ‖x(t)‖/‖x(mh)‖`: for every `j ∈ {0, 1, …, p}`,
`‖|x_{m,j}⟩‖/‖|x⟩‖ ≥ 1/√(p + 77mg²)`; and for `p = m` the measurement of the first register gives a
final-time block with probability at least `1/(78g²)`. -/
def Theorem7 : Prop :=
  ∀ (N : ℕ) (A V : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) (h : ℝ)
    (xin b : EuclideanSpace ℂ (Fin N)) (m k p : ℕ),
    IsUnit V → A = V * diagonal lam * V⁻¹ → (∀ i, (lam i).re ≤ 0) → 0 < h → ‖(h : ℂ) • A‖ ≤ 1 →
    0 < m → 5 ≤ k → 0 < p → 0 < ‖odeSol A xin b (m * h)‖ →
    70 * (‖V‖ * ‖V⁻¹‖) * m * (‖xin‖ + m * h * ‖b‖) / ‖odeSol A xin b (m * h)‖ ≤ (k + 1)! →
    (∀ j ≤ p, 1 / √(p + 77 * m * gRatio A xin b (m * h) ^ 2) ≤
      ‖blk (sol m k p A h xin b) (m * (k + 1) + j)‖ / ‖sol m k p A h xin b‖) ∧
    (p = m → 1 / (78 * gRatio A xin b (m * h) ^ 2) ≤ finalProb m k p (sol m k p A h xin b))

/-- **The statement of item `ODETAYLORLS`**: BCOW17's encoding of a linear ODE as a linear system,
its invertibility, Lemmas 10–12 and 2–4, and Theorems 5–7. -/
def Statement : Prop :=
  Nonsingular ∧ Lemma10 ∧ Lemma11 ∧ Lemma12 ∧ Lemma2 ∧ Lemma3 ∧ Lemma4 ∧ Theorem5 ∧ Theorem6 ∧ Theorem7

end QCertBench.ODETAYLORLS
