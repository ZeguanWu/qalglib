import QCertBench.APPROXSIGN.Model
import QCertBench.QSPCHAR.Statement

/-!
# APPROXSIGN: parity and degree helpers

Odd and even polynomials (`QSPCHAR.IsOddPoly`, `IsEvenPoly`) under scaling `x ↦ rx` and under
`q ↦ q + q(−x)`; `p_{rect,w,κ,n}` is even for every parameter.
-/

namespace QCertBench.APPROXSIGN

open Polynomial QCertBench.APPROXERF QCertBench.QSPCHAR

noncomputable section

theorem isOddPoly_C_mul_X (a : ℝ) : IsOddPoly (Polynomial.C a * X) := by
  intro m hm
  rw [coeff_C_mul_X]
  split_ifs with h
  · subst h; exact absurd hm Nat.not_even_one
  · rfl

theorem isOddPoly_comp_C_mul_X {P : ℝ[X]} (h : IsOddPoly P) (r : ℝ) :
    IsOddPoly (P.comp (Polynomial.C r * X)) := by
  intro m hm
  rw [comp_C_mul_X_coeff, h m hm, zero_mul]

theorem isOddPoly_C_mul {P : ℝ[X]} (h : IsOddPoly P) (a : ℝ) : IsOddPoly (Polynomial.C a * P) := by
  intro m hm
  rw [coeff_C_mul, h m hm, mul_zero]

theorem isOddPoly_zero' : IsOddPoly (0 : ℝ[X]) := fun m _ => coeff_zero m

/-- `q + q(−x)` is even for every `q`. -/
theorem isEvenPoly_add_comp_neg (q : ℝ[X]) : IsEvenPoly (q + q.comp (-X)) := by
  intro m hm
  have hX : (-X : ℝ[X]) = Polynomial.C (-1) * X := by simp
  rw [coeff_add, hX, comp_C_mul_X_coeff, hm.neg_one_pow]
  ring

/-- `p_{rect,w,κ,n}` is even for every `κ, w, ε₁, n`. -/
theorem pRect_even (κ w ε₁ : ℝ) (n : ℕ) : IsEvenPoly (pRect κ w ε₁ n) := by
  intro m hm
  unfold pRect
  rw [coeff_C_mul, isEvenPoly_add_comp_neg _ m hm, mul_zero]

/-- A polynomial of degree at most `n + 1` whose coefficient of `x^{n+1}` vanishes has degree at most `n`. -/
theorem natDegree_le_of_coeff_succ {p : ℝ[X]} {n : ℕ} (h1 : p.natDegree ≤ n + 1)
    (h2 : p.coeff (n + 1) = 0) : p.natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rcases Nat.lt_or_ge (n + 1) N with h | h
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 h)
  · have : N = n + 1 := by omega
    rw [this]; exact h2

/-- Composition with a polynomial of degree at most `1` does not raise the degree. -/
theorem natDegree_comp_le_of_le_one {p q : ℝ[X]} (hq : q.natDegree ≤ 1) :
    (p.comp q).natDegree ≤ p.natDegree :=
  natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left p.natDegree hq)

end

end QCertBench.APPROXSIGN
