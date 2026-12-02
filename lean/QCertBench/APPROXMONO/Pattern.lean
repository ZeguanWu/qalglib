import QCertBench.APPROXMONO.Statement

/-!
# APPROXMONO: sums over sign patterns

Theorem 3.1 on the `2^s` sign patterns, by the source's induction on `SV14` Proposition 2.1, and the
degree of `p_{s,d}`.
-/

namespace QCertBench.APPROXMONO

open Polynomial

noncomputable section

/-- Splitting off the first sign of a pattern. -/
theorem sum_pattern_succ {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℤ → M) :
    ∑ σ : Fin (s + 1) → Bool, f (patternSum σ) =
      ∑ τ : Fin s → Bool, (f (patternSum τ + 1) + f (patternSum τ - 1)) := by
  have hD : ∀ q : Bool × (Fin s → Bool),
      patternSum (Fin.consEquiv (fun _ : Fin (s + 1) => Bool) q) =
        signVal q.1 + patternSum q.2 := by
    rintro ⟨b, τ⟩
    simp [patternSum, Fin.sum_univ_succ, Fin.consEquiv]
  rw [← (Fin.consEquiv (fun _ : Fin (s + 1) => Bool)).sum_comp (fun σ => f (patternSum σ))]
  simp only [hD]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, signVal, ite_true, ite_false, Bool.false_eq_true]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [add_comm (1 : ℤ), sub_eq_add_neg, add_comm (patternSum τ) (-1)]

/-- **`SV14` Proposition 2.1:** `x T_d(x) = (T_{d+1}(x) + T_{d−1}(x)) / 2`, for every integer `d`. -/
theorem x_mul_eval_T (d : ℤ) (x : ℝ) :
    x * (Chebyshev.T ℝ d).eval x =
      ((Chebyshev.T ℝ (d + 1)).eval x + (Chebyshev.T ℝ (d - 1)).eval x) / 2 := by
  rw [Chebyshev.T_add_one]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
  ring

/-- **`SV14` Theorem 3.1 on patterns:** `∑_σ T_{D(σ)}(x) = 2^s x^s`. -/
theorem sum_eval_T (s : ℕ) (x : ℝ) :
    ∑ σ : Fin s → Bool, (Chebyshev.T ℝ (patternSum σ)).eval x = 2 ^ s * x ^ s := by
  induction s with
  | zero => simp [patternSum]
  | succ s ih =>
    rw [sum_pattern_succ s fun d => (Chebyshev.T ℝ d).eval x]
    have : ∀ τ : Fin s → Bool,
        (Chebyshev.T ℝ (patternSum τ + 1)).eval x + (Chebyshev.T ℝ (patternSum τ - 1)).eval x =
          2 * x * (Chebyshev.T ℝ (patternSum τ)).eval x := by
      intro τ
      rw [mul_assoc, x_mul_eval_T]
      ring
    simp only [this]
    rw [← Finset.mul_sum, ih]
    ring

/-- The value of `p_{s,d}`: the average of the kept terms. -/
theorem eval_p (s d : ℕ) (x : ℝ) :
    (p s d).eval x = ((2 : ℝ) ^ s)⁻¹ * ∑ σ : Fin s → Bool,
      (Chebyshev.T ℝ (patternSum σ)).eval x * (if |patternSum σ| ≤ (d : ℤ) then 1 else 0) := by
  rw [p, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs <;> simp

/-- **The degree** of `p_{s,d}` is at most `d`: `T_D` has degree `|D|` (`natDegree_T`), and the terms with
`|D| > d` are dropped. -/
theorem natDegree_p_le (s d : ℕ) : (p s d).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  split_ifs with h
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  · simp

/-- `|D| ≤ s` for a pattern of `s` signs. -/
theorem abs_patternSum_le {s : ℕ} (σ : Fin s → Bool) : |patternSum σ| ≤ (s : ℤ) := by
  calc |patternSum σ| ≤ ∑ i, |signVal (σ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin s, 1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases σ i <;> simp [signVal]
    _ = (s : ℤ) := by simp

/-- Flipping every sign negates `D`. -/
theorem patternSum_not {s : ℕ} (σ : Fin s → Bool) :
    patternSum (fun i => !σ i) = -patternSum σ := by
  rw [patternSum, patternSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases σ i <;> simp [signVal]

/-- Flipping every sign, as a bijection of the patterns. -/
def flipEquiv (s : ℕ) : (Fin s → Bool) ≃ (Fin s → Bool) where
  toFun σ := fun i => !σ i
  invFun σ := fun i => !σ i
  left_inv σ := by funext i; simp
  right_inv σ := by funext i; simp

end

end QCertBench.APPROXMONO
