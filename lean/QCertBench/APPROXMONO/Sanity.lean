import QCertBench.APPROXMONO.Main

/-!
# APPROXMONO: sanity checks (not part of the proof)

The hypotheses can hold for every `s`: a family of signs exists on the product of `s` fair coins. The
definitions match the source on small cases, and the bound of Theorem 3.3 is not vacuous.
-/

namespace QCertBench.APPROXMONO

open MeasureTheory ProbabilityTheory Polynomial ENNReal

noncomputable section

/-! ### The source's negative indices -/

/-- `T_{−d} = T_d`: Mathlib's value at a negative index is the source's `T_{|d|}`. -/
example (d : ℤ) : Chebyshev.T ℝ d = Chebyshev.T ℝ |d| := by
  rcases abs_choice d with h | h <;> rw [h]
  exact (Chebyshev.T_neg ℝ d).symm

/-- `T_d = 2 x T_{d−1} − T_{d−2}` for every integer `d`, as Chapter 2 says of its extension. -/
example (d : ℤ) : Chebyshev.T ℝ d = 2 * X * Chebyshev.T ℝ (d - 1) - Chebyshev.T ℝ (d - 2) := by
  have h := Chebyshev.T_add_two ℝ (d - 2)
  rw [show d - 2 + 2 = d by ring, show d - 2 + 1 = d - 1 by ring] at h
  exact h

/-- `T_d(cos θ) = cos(dθ)` (`SV14` Proposition 2.2). -/
example (d : ℤ) (θ : ℝ) : (Chebyshev.T ℝ d).eval (Real.cos θ) = Real.cos (d * θ) :=
  Chebyshev.T_real_cos θ d

/-- `|T_d(x)| ≤ 1` on `[−1, 1]` (`SV14` Proposition 2.3). -/
example (d : ℤ) {x : ℝ} (hx : |x| ≤ 1) : |(Chebyshev.T ℝ d).eval x| ≤ 1 :=
  Chebyshev.abs_eval_T_real_le_one d hx

/-! ### A family of signs exists for every `s` -/

/-- The hypotheses of every probabilistic claim can hold, for every `s` (`Coins.lean`). -/
example (s : ℕ) : ∃ (P : Measure (Fin s → Bool)) (_ : IsProbabilityMeasure P) (Y : Fin s → (Fin s → Bool) → ℤ),
    IsSignFamily P Y :=
  ⟨coins s, inferInstance, _, isSignFamily_coins s⟩

/-! ### Small cases of the definition -/

/-- `s = 0`: `D_0 = 0`, so `p_{0,d} = T_0 = 1`, for every `d`. -/
theorem p_zero (d : ℕ) : p 0 d = 1 := by
  simp [p, patternSum]

/-- `s = 1, d = 0`: the only values of `D_1` are `±1`, so nothing survives the truncation. -/
theorem p_one_zero : p 1 0 = 0 := by
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : patternSum σ = 1 ∨ patternSum σ = -1 := by
    simp only [patternSum, Fin.sum_univ_one, signVal]
    cases σ 0 <;> simp
  rcases this with h | h <;> simp [h]

/-- `s = 1, d ≥ 1`: `p_{1,d} = (T_1 + T_{−1})/2 = x`. -/
theorem p_one_of_pos {d : ℕ} (hd : 0 < d) : p 1 d = X := by
  have h1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hc : ∀ σ : Fin 1 → Bool, (if |patternSum σ| ≤ (d : ℤ) then
      C (((2 : ℝ) ^ 1)⁻¹) * Chebyshev.T ℝ (patternSum σ) else 0) = C ((2 : ℝ)⁻¹) * X := by
    intro σ
    have : patternSum σ = 1 ∨ patternSum σ = -1 := by
      simp only [patternSum, Fin.sum_univ_one, signVal]
      cases σ 0 <;> simp
    rcases this with h | h <;> simp [h, h1]
  simp only [p, hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, nsmul_eq_mul]
  rw [← mul_assoc]
  have : ((2 : ℕ) : ℝ[X]) * C ((2 : ℝ)⁻¹) = 1 := by
    rw [show ((2 : ℕ) : ℝ[X]) = C ((2 : ℕ) : ℝ) from (C_eq_natCast 2).symm, ← C_mul]; simp
  rw [this, one_mul]

/-- The degree of `p_{s,d}` can be smaller than `d`: `p_{1,2} = x` has degree `1`. So "the degree-`d`
polynomial" of Theorem 3.3 can only mean degree at most `d` (reading R4). -/
example : (p 1 2).natDegree = 1 := by
  rw [p_one_of_pos (by norm_num)]; simp

/-- `s = 2, d = 0`: `D = 0` on two of the four patterns, so `p_{2,0} = 1/2`. The bound `2e^0 = 2` is true
and far from tight here (`d = 0` is outside the printed range). -/
theorem p_two_zero : p 2 0 = C (1 / 2) := by
  let F : ℤ → ℝ[X] := fun z =>
    if |z| ≤ ((0 : ℕ) : ℤ) then C (((2 : ℝ) ^ 2)⁻¹) * Chebyshev.T ℝ z else 0
  have h1 : p 2 0 = ∑ τ : Fin 1 → Bool, (F (patternSum τ + 1) + F (patternSum τ - 1)) :=
    sum_pattern_succ 1 F
  have h2 := sum_pattern_succ 0 fun z => F (z + 1) + F (z - 1)
  have h0 : ∀ τ : Fin 0 → Bool, patternSum τ = 0 := by intro τ; simp [patternSum]
  have F2 : F 2 = 0 := by simp [F]
  have F0 : F 0 = C ((2 : ℝ) ^ 2)⁻¹ := by simp [F]
  have Fm2 : F (-2) = 0 := by simp [F]
  rw [h1, h2]
  simp only [h0, Fintype.sum_unique]
  norm_num only [F2, F0, Fm2]
  rw [zero_add, add_zero, ← C_add]
  norm_num

/-- **`d ≥ s`: the truncation is exact,** `p_{s,d} = x^s`, since `|D| ≤ s ≤ d` keeps every term. Theorem 3.3
is then trivially true. -/
theorem p_of_le {s d : ℕ} (h : s ≤ d) : p s d = X ^ s := by
  refine Polynomial.funext fun x => ?_
  rw [eval_p]
  have hk : ∀ σ : Fin s → Bool, |patternSum σ| ≤ (d : ℤ) := fun σ =>
    (abs_patternSum_le σ).trans (by exact_mod_cast h)
  simp only [hk, ite_true, mul_one, sum_eval_T, eval_pow, eval_X]
  field_simp

/-- **`d < s`: the truncation is not exact,** by the degree bound. The bound of Theorem 3.3 is about a
real change of polynomial. -/
theorem p_ne_of_lt {s d : ℕ} (h : d < s) : p s d ≠ X ^ s := by
  intro he
  have := natDegree_p_le s d
  rw [he, natDegree_X_pow] at this
  omega

/-- The literal supremum of the source, from the form of the statement (reading R5). -/
example (s d : ℕ) : ⨆ x : Set.Icc (-1 : ℝ) 1, |(p s d).eval (x : ℝ) - (x : ℝ) ^ s| ≤
    2 * Real.exp (-(d : ℝ) ^ 2 / (2 * s)) :=
  haveI : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  ciSup_le fun x => error_le s d x.2

/-! ### The bound is not vacuous -/

/-- At `s = 100, d = 30` the bound `2e^{−d²/2s} = 2e^{−9/2}` is well below `1`, the size of `x^s` at
`x = 1`, while `d < s`. -/
example : 2 * Real.exp (-((30 : ℕ) : ℝ) ^ 2 / (2 * (100 : ℕ))) < 1 := by
  have h : -((30 : ℕ) : ℝ) ^ 2 / (2 * (100 : ℕ)) = -(9 / 2) := by norm_num
  rw [h, Real.exp_neg]
  have h2 : (2 : ℝ) < Real.exp (9 / 2) := by
    have := Real.add_one_le_exp (9 / 2 : ℝ)
    linarith
  have hpos : (0 : ℝ) < Real.exp (9 / 2) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_lt_one hpos]
  exact h2

/-- The hypotheses of "Hence" can hold for every `s > 0` and `δ > 0`: take `d` large. -/
example (s : ℕ) (δ : ℝ) : ∃ d : ℕ, 0 < d ∧ ⌈Real.sqrt (2 * s * Real.log (2 / δ))⌉₊ ≤ d :=
  ⟨⌈Real.sqrt (2 * s * Real.log (2 / δ))⌉₊ + 1, Nat.succ_pos _, Nat.le_succ _⟩

/-- For `δ > 2` the printed root is of a negative number; Mathlib's `Real.sqrt` gives `0` (reading R7). -/
example (s : ℕ) {δ : ℝ} (hδ : 2 < δ) : Real.sqrt (2 * s * Real.log (2 / δ)) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  have : Real.log (2 / δ) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one (by linarith)).2 hδ.le)
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this

end

end QCertBench.APPROXMONO
