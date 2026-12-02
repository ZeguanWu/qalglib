import QCertBench.WALKCHEB.Statement

/-!
# WALKCHEB: Lemma 16

CKS Lemma 16 by its proof: induction from `n = 1` (`𝒯_1(λ) = λ`, `𝒰_0(λ) = 1`), each step
multiplying by the matrix on the right, (67)–(68), with the identities (69)
`𝒯_{n+1} = λ𝒯_n − (1 − λ²)𝒰_{n−1}` and (70) `𝒰_n = 𝒯_n + λ𝒰_{n−1}`: Mathlib's
`T_eq_X_mul_T_sub_pol_U` and `U_eq_X_mul_U_add_T` at `n − 1`, and `√(1 − λ²)² = 1 − λ²` on
`[−1, 1]`.
-/

namespace QCertBench.WALKCHEB

open Matrix
open QCertBench.QUBITIZATION (rotBlock)

noncomputable section

/-- **CKS Lemma 16.** -/
theorem lemma16_proof : Lemma16 := by
  intro l h1 h2 n hn
  have hs : ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - l ^ 2) : ℝ) : ℂ) =
      1 - (l : ℂ) ^ 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith)]; push_cast; ring
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [powBlock, rotBlock, Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.U_zero]
    · rw [pow_succ, ih hm]
      obtain ⟨p, hp⟩ : ∃ p : ℤ, (m : ℤ) = p + 1 := ⟨(m : ℤ) - 1, by ring⟩
      have e1 : ((m + 1 : ℕ) : ℤ) = p + 2 := by push_cast; rw [hp]; ring
      have e2 : ((m + 1 : ℕ) : ℤ) - 1 = p + 1 := by push_cast; rw [hp]; ring
      have e3 : (m : ℤ) - 1 = p := by rw [hp]; ring
      rw [powBlock, powBlock, e2, e1, e3, hp, Polynomial.Chebyshev.T_eq_X_mul_T_sub_pol_U,
        Polynomial.Chebyshev.U_eq_X_mul_U_add_T]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
        Polynomial.eval_pow, Polynomial.eval_one]
      generalize (Polynomial.Chebyshev.T ℂ (p + 1)).eval (l : ℂ) = a
      generalize (Polynomial.Chebyshev.U ℂ p).eval (l : ℂ) = b
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rotBlock, mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination (-b) * hs

end

end QCertBench.WALKCHEB
