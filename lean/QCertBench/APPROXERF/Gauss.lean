import QCertBench.APPROXERF.Expansion

/-!
# APPROXERF: Corollary 3, the Gaussian

The source's change of variables `x' = T_2(x) = 2x² − 1`, `γ² = 2β`: `f_{exp,β}(2x² − 1) = e^{−(γx)²}`, and
`T_j(−T_2(x)) = (−1)^j T_{2j}(x)` (Mathlib's `Chebyshev.T_eval_neg`, `Chebyshev.T_mul`), so (69) holds and the
errors of `p_{gauss}` on `[−1, 1]` are errors of `p_{exp}` on `[−1, 1]` (`2x² − 1 ∈ [−1, 1]`, and `x = 0` gives
the extremal point `−1`). Parity and degree from the closed form, with the parity of the coefficients of
`T_n` (`coeff_T_int`).
-/

namespace QCertBench.APPROXERF

open Polynomial QCertBench.QSPCHAR
open scoped Nat

noncomputable section

/-! ### Parity of Chebyshev polynomials -/

/-- `T_n` has no monomials `x^k` with `n + k` odd. -/
theorem coeff_T_nat (n : ℕ) : ∀ k : ℕ, (n + k) % 2 = 1 → (Chebyshev.T ℝ n).coeff k = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    match n, ih with
    | 0, _ =>
      have : k ≠ 0 := by rintro rfl; simp at hk
      simp [Chebyshev.T_zero, coeff_one, this]
    | 1, _ =>
      have : (1 : ℕ) ≠ k := by rintro rfl; simp at hk
      simp [Chebyshev.T_one, coeff_X, this]
    | m + 2, ih =>
      have h2 : Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
          Polynomial.C 2 * (X * Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)) - Chebyshev.T ℝ (m : ℤ) := by
        have := Chebyshev.T_add_two ℝ (m : ℤ)
        push_cast
        rw [this, ← map_ofNat Polynomial.C 2]
        ring
      have hm : (Chebyshev.T ℝ (m : ℤ)).coeff k = 0 := ih m (by omega) k (by omega)
      rw [h2, coeff_sub, coeff_C_mul, hm]
      rcases k with _ | k
      · rw [coeff_X_mul_zero]; ring
      · rw [coeff_X_mul, ih (m + 1) (by omega) k (by omega)]; ring

/-- `T_z` has no monomials `x^k` with `z + k` odd, for `z ∈ ℤ`. -/
theorem coeff_T_int (z : ℤ) (k : ℕ) (hk : Odd (z + k)) : (Chebyshev.T ℝ z).coeff k = 0 := by
  rw [← Chebyshev.T_natAbs]
  refine coeff_T_nat _ k ?_
  rcases hk with ⟨c, hc⟩
  omega

/-! ### (69) -/

theorem T_comp_neg_comp_T_two (j : ℕ) :
    ((Chebyshev.T ℝ (j : ℤ)).comp (-X)).comp (2 * X ^ 2 - 1) =
      Polynomial.C ((-1 : ℝ) ^ j) * Chebyshev.T ℝ (2 * (j : ℤ)) := by
  refine Polynomial.funext fun x => ?_
  rw [eval_comp, eval_comp, eval_neg, eval_X, eval_mul, eval_C, Chebyshev.T_eval_neg,
    show (2 * (j : ℤ)) = (j : ℤ) * 2 by ring, Chebyshev.T_mul, eval_comp, Chebyshev.T_two]
  simp

/-- **`LC17a` (69).** -/
theorem eq69 : Eq69 := by
  intro γ n _
  have he : Real.exp (-(γ ^ 2 / 2)) = Real.exp (-γ ^ 2 / 2) := by congr 1; ring
  have hs : (∑ j ∈ Finset.Icc 1 (n / 2), Polynomial.C (besselI j (γ ^ 2 / 2)) *
      (Chebyshev.T ℝ (j : ℤ)).comp (-X)).comp (2 * X ^ 2 - 1) =
      ∑ j ∈ Finset.Icc 1 (n / 2),
        Polynomial.C (besselI j (γ ^ 2 / 2) * (-1) ^ j) * Chebyshev.T ℝ (2 * (j : ℤ)) := by
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comp, C_comp, T_comp_neg_comp_T_two, map_mul, mul_assoc]
  have h2 : (2 : ℝ[X]).comp (2 * X ^ 2 - 1) = 2 := by simp
  rw [pGauss, pExp, mul_comp, C_comp, add_comp, C_comp, mul_comp, h2, hs, he]

/-- The value of `p_{gauss,γ,n}`: `p_{exp,γ²/2,n/2}(2x² − 1)`. -/
theorem eval_pGauss (γ : ℝ) (n : ℕ) (x : ℝ) :
    (pGauss γ n).eval x = (pExp (γ ^ 2 / 2) (n / 2)).eval (2 * x ^ 2 - 1) := by
  simp [pGauss, eval_comp]

theorem fExp_T_two (γ x : ℝ) : fExp (γ ^ 2 / 2) (2 * x ^ 2 - 1) = Real.exp (-(γ * x) ^ 2) := by
  rw [fExp]
  congr 1
  ring

/-! ### Corollary 3 -/

/-- **`LC17a` Corollary 3:** `p_{gauss,γ,n}` is even, of degree at most `n`. -/
theorem gaussShape : GaussShape := by
  intro γ n hn
  rw [eq69 γ n hn]
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    simp only [coeff_C_mul, coeff_add, coeff_C, hk0, ite_false]
    rw [← map_ofNat Polynomial.C 2, coeff_C_mul, finsetSum_coeff]
    have : ∀ j ∈ Finset.Icc 1 (n / 2),
        (Polynomial.C (besselI j (γ ^ 2 / 2) * (-1) ^ j) * Chebyshev.T ℝ (2 * (j : ℤ))).coeff k = 0 := by
      intro j _
      rw [coeff_C_mul, coeff_T_int _ k (by rcases hk with ⟨c, rfl⟩; exact ⟨j + c, by push_cast; ring⟩),
        mul_zero]
    rw [Finset.sum_eq_zero this]
    ring
  · refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le (by simp) ?_)
    rw [← map_ofNat Polynomial.C 2]
    refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [Chebyshev.natDegree_T]
    have hj2 := (Finset.mem_Icc.1 hj).2
    obtain ⟨c, rfl⟩ := hn
    omega

/-- **`LC17a` Corollary 3, the error:** `ε_{gauss,γ,n} = ε_{exp,γ²/2,n/2}`. -/
theorem gaussError : GaussError := by
  intro γ n _ _
  obtain ⟨-, hmem, hub⟩ := eq63 (γ ^ 2 / 2) (n / 2) (by positivity)
  obtain ⟨y, hy, hyv⟩ := hmem
  refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · -- the extremal point of `p_{exp}` is `−1 = 2·0² − 1`; its value is `ε_{exp}` at any maximizer
    have h1 : |(pExp (γ ^ 2 / 2) (n / 2)).eval (-1) - fExp (γ ^ 2 / 2) (-1)| = epsExp (γ ^ 2 / 2) (n / 2) := by
      rw [abs_sub_comm, ← epsExp_eq _ _ (by positivity), abs_of_nonneg]
      unfold epsExp
      have : 0 ≤ ∑' j : ℕ, |besselI (n / 2 + 1 + j) (γ ^ 2 / 2)| := tsum_nonneg fun j => abs_nonneg _
      positivity
    show |(pGauss γ n).eval 0 - Real.exp (-(γ * 0) ^ 2)| = _
    rw [eval_pGauss, ← fExp_T_two γ 0]
    convert h1 using 3 <;> norm_num
  · rintro _ ⟨x, hx, rfl⟩
    show |(pGauss γ n).eval x - Real.exp (-(γ * x) ^ 2)| ≤ _
    rw [eval_pGauss, ← fExp_T_two]
    have hy2 : 2 * x ^ 2 - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      constructor <;> nlinarith [sq_nonneg x]
    exact hub ⟨_, hy2, rfl⟩

theorem besselI_succ_zero' (j : ℕ) : besselI (j + 1) 0 = 0 := by
  have h := abs_besselI_le (j + 1) 0
  simp at h
  exact h

theorem epsExp_zero' (n : ℕ) : epsExp 0 n = 0 := by
  unfold epsExp
  have : ∀ j : ℕ, |besselI (n + 1 + j) 0| = 0 := fun j => by
    rw [show n + 1 + j = (n + j) + 1 by omega, besselI_succ_zero', abs_zero]
  simp [this]

/-- **`LC17a` Corollary 3**, with `C = 40`: `n = 2⌈√(2⌈max[γ²e²/2, log(2/ε)]⌉ log(4/ε))⌉` (Lemma 14 at
`β = γ²/2`), and `n = 0` at `γ = 0`, where `p_{gauss,0,0} = 1 = e^{−0}`. -/
theorem corollary3 : Corollary3 := by
  refine ⟨40, fun γ ε hγ h0 h1 => ?_⟩
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hpt : ∀ n : ℕ, Even n → epsExp (γ ^ 2 / 2) (n / 2) ≤ ε →
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(pGauss γ n).eval x - Real.exp (-(γ * x) ^ 2)| ≤ ε :=
    fun n hn he x hx => ((gaussError γ n hγ hn).2 ⟨x, hx, rfl⟩).trans he
  rcases hγ.eq_or_lt with hγ0 | hγ0
  · subst hγ0
    have he : epsExp ((0 : ℝ) ^ 2 / 2) (0 / 2) ≤ ε := by
      norm_num [epsExp_zero']; linarith
    exact ⟨0, ⟨0, rfl⟩, by rw [Nat.cast_zero]; positivity, he, hpt 0 ⟨0, rfl⟩ he⟩
  · have hβ : 0 < γ ^ 2 / 2 := by positivity
    set N := APPROXEXP.chosenD (γ ^ 2 / 2) ε with hN
    have hn2 : (N + N) / 2 = N := by omega
    have he : epsExp (γ ^ 2 / 2) ((N + N) / 2) ≤ ε := by rw [hn2]; exact lemma14 _ ε hβ h0 h1
    refine ⟨N + N, ⟨N, rfl⟩, ?_, he, hpt (N + N) ⟨N, rfl⟩ he⟩
    have hd := APPROXEXP.chosenD_le_max hβ h0 h1
    have hs : Real.sqrt (max (γ ^ 2 / 2) (Real.log (1 / ε)) * Real.log (1 / ε)) ≤
        Real.sqrt ((γ ^ 2 + Real.log (1 / ε)) * Real.log (1 / ε)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
        (max_le (by nlinarith [sq_nonneg γ]) (by nlinarith [sq_nonneg γ])) hL)
    push_cast
    linarith

end

end QCertBench.APPROXERF
