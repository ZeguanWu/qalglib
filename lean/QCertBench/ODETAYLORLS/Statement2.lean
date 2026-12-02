import QCertBench.ODETAYLORLS.Statement

/-!
# ODETAYLORLS: Theorem 7 as its proof supports it (second statement file)

`Statement.lean` (frozen 2026-11-12) states Theorem 7 as printed: `‖|x_{m,j}⟩‖/‖|x⟩‖ ≥ 1/√(p + 77mg²)`.
BCOW17's proof does not give this bound. Eq. (94) has `‖|x⟩‖² = (p+1)‖|x_{m,0}⟩‖² + ‖|x_bad⟩‖²` (there are
`p + 1` final-time blocks), but Eq. (105) divides by `p(0.96q)² + 70.9mg²q²`. With `p + 1`, the same
estimates give `(0.96q)²/((p+1)(0.96q)² + 70.9mg²q²) ≥ 1/(p + 1 + 77mg²)`; the printed `1/(p + 77mg²)`
follows from them only when `mg² ≥ 15` or so (`ITEM.md`, source issues). `Theorem7'` states the bound with
`p + 1`; the remark's `1/(78g²)` for `p = m` is unchanged. Every other claim is the frozen one, by name.
Rule 1: `Statement.lean` stays as it was frozen.
-/

namespace QCertBench.ODETAYLORLS

open Matrix
open scoped Matrix.Norms.L2Operator Nat

/-- **Theorem 7 with `p + 1` final-time blocks** (p. 11, Eqs. (94) and (105)) and the remark after it
(p. 13): the hypotheses of `Theorem7`; for every `j ∈ {0, 1, …, p}`,
`‖|x_{m,j}⟩‖/‖|x⟩‖ ≥ 1/√(p + 1 + 77mg²)`; and for `p = m` the final-time blocks have probability at least
`1/(78g²)`. -/
def Theorem7' : Prop :=
  ∀ (N : ℕ) (A V : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ) (h : ℝ)
    (xin b : EuclideanSpace ℂ (Fin N)) (m k p : ℕ),
    IsUnit V → A = V * diagonal lam * V⁻¹ → (∀ i, (lam i).re ≤ 0) → 0 < h → ‖(h : ℂ) • A‖ ≤ 1 →
    0 < m → 5 ≤ k → 0 < p → 0 < ‖odeSol A xin b (m * h)‖ →
    70 * (‖V‖ * ‖V⁻¹‖) * m * (‖xin‖ + m * h * ‖b‖) / ‖odeSol A xin b (m * h)‖ ≤ (k + 1)! →
    (∀ j ≤ p, 1 / √(p + 1 + 77 * m * gRatio A xin b (m * h) ^ 2) ≤
      ‖blk (sol m k p A h xin b) (m * (k + 1) + j)‖ / ‖sol m k p A h xin b‖) ∧
    (p = m → 1 / (78 * gRatio A xin b (m * h) ^ 2) ≤ finalProb m k p (sol m k p A h xin b))

/-- **The statement of item `ODETAYLORLS`, second reading**: the claims of `Statement` with `Theorem7'` in
place of `Theorem7`. -/
def Statement2 : Prop :=
  Nonsingular ∧ Lemma10 ∧ Lemma11 ∧ Lemma12 ∧ Lemma2 ∧ Lemma3 ∧ Lemma4 ∧ Theorem5 ∧ Theorem6 ∧ Theorem7'

end QCertBench.ODETAYLORLS
