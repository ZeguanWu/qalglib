import QCertBench.APPROXINV.Statement

/-!
# APPROXINV: `CKS` Lemma 18, the Chebyshev expansion (77)

The source's route. At `x = cos θ` the binomial expansion of `sin^{2b} θ` ((80)–(82)) is
`4^b (1 − x²)^b = ∑_{k=0}^{2b} (−1)^{k+b} binom(2b, k) T_{2k−2b}(x)` (`sym_eval`), first for complex `θ`
(`key_eval`, every complex number is a cosine), then for real `x`. Folding the symmetric sum (`T_{−n} = T_n`,
`sum_range_symm`) gives `C(2b, b) + 2 ∑_{r<b} (−1)^{r+1} binom(2b, b+r+1) T_{2r+2}(x)` (`fold_eval`), the
cosine series (82)–(83). On the other side, `2x T_{2j+1} = T_{2j+2} + T_{2j}` (the product-to-sum step (84))
and the differences of the brackets (`coeffCKS_eq_succ_add`) compare the coefficients as (85)–(87)
(`x_mul_eval_chebSum`).
-/

namespace QCertBench.APPROXINV

open Polynomial

noncomputable section

/-! ### Sums over `range (2b + 1)` with a symmetric summand -/

/-- A summand symmetric under `k ↦ 2b − k` folds onto `k ≥ b`. -/
theorem sum_range_symm {M : Type*} [AddCommMonoid M] (b : ℕ) (g : ℕ → M)
    (hg : ∀ k ≤ 2 * b, g (2 * b - k) = g k) :
    ∑ k ∈ Finset.range (2 * b + 1), g k = g b + 2 • ∑ r ∈ Finset.range b, g (b + r + 1) := by
  have h1 : 2 * b + 1 = (b + 1) + b := by ring
  rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  have h2 : ∑ k ∈ Finset.range b, g k = ∑ r ∈ Finset.range b, g (b + r + 1) := by
    rw [← Finset.sum_range_reflect (fun k => g k) b]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    rw [← hg (b + r + 1) (by omega)]
    congr 1
    omega
  have h3 : ∑ x ∈ Finset.range b, g (b + 1 + x) = ∑ r ∈ Finset.range b, g (b + r + 1) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    ring
  rw [h2, h3, two_smul]
  abel

/-! ### The binomial expansion at `x = cos θ` -/

/-- `(−1)^{2b−k} = (−1)^k` for `k ≤ 2b`. -/
theorem neg_one_pow_two_mul_sub {R : Type*} [Ring R] (b k : ℕ) (hk : k ≤ 2 * b) :
    (-1 : R) ^ (2 * b - k) = (-1) ^ k := by
  rw [neg_one_pow_eq_pow_mod_two, show (2 * b - k) % 2 = k % 2 by omega, ← neg_one_pow_eq_pow_mod_two]

/-- `CKS` (80)–(82) at `x = cos θ`, for complex `θ`:
`∑_{k=0}^{2b} (−1)^{k+b} binom(2b, k) cos((2k − 2b)θ) = (4(1 − cos² θ))^b = (4 sin² θ)^b`. -/
theorem key_eval (b : ℕ) (θ : ℂ) :
    ∑ k ∈ Finset.range (2 * b + 1),
        ((-1 : ℂ) ^ (k + b) * ((2 * b).choose k : ℂ)) *
          Complex.cos (((2 * (k : ℤ) - 2 * (b : ℤ) : ℤ) : ℂ) * θ) =
      (4 * (1 - Complex.cos θ ^ 2)) ^ b := by
  set w := Complex.exp (θ * Complex.I) with hw
  set w' := Complex.exp (-θ * Complex.I) with hw'
  have hterm : ∀ k ∈ Finset.range (2 * b + 1),
      ((-1 : ℂ) ^ (k + b) * ((2 * b).choose k : ℂ)) *
          Complex.cos (((2 * (k : ℤ) - 2 * (b : ℤ) : ℤ) : ℂ) * θ) =
        (-1 : ℂ) ^ b / 2 * (w ^ k * (-w') ^ (2 * b - k) * ((2 * b).choose k : ℂ) +
          w' ^ k * (-w) ^ (2 * b - k) * ((2 * b).choose k : ℂ)) := by
    intro k hk
    have hk' : k ≤ 2 * b := by have := Finset.mem_range.mp hk; omega
    have e1 : (((2 * (k : ℤ) - 2 * (b : ℤ) : ℤ) : ℂ) * θ) * Complex.I =
        (k : ℂ) * (θ * Complex.I) + ((2 * b - k : ℕ) : ℂ) * (-θ * Complex.I) := by
      push_cast [Nat.cast_sub hk']
      ring
    have e2 : -(((2 * (k : ℤ) - 2 * (b : ℤ) : ℤ) : ℂ) * θ) * Complex.I =
        (k : ℂ) * (-θ * Complex.I) + ((2 * b - k : ℕ) : ℂ) * (θ * Complex.I) := by
      push_cast [Nat.cast_sub hk']
      ring
    rw [Complex.cos.eq_1, e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul,
      Complex.exp_nat_mul, Complex.exp_nat_mul, Complex.exp_nat_mul, ← hw, ← hw', neg_pow w',
      neg_pow w, neg_one_pow_two_mul_sub b k hk', pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← add_pow, ← add_pow]
  have hsin : Complex.sin θ = (w' - w) * Complex.I / 2 := by
    rw [Complex.sin.eq_1, ← hw, ← hw']
  have hcos : Complex.cos θ ^ 2 = 1 - Complex.sin θ ^ 2 := by
    rw [← Complex.sin_sq_add_cos_sq θ]
    ring
  have hsq : (w' + -w) ^ (2 * b) = (w + -w') ^ (2 * b) := by
    rw [show w' + -w = -(w + -w') by ring, (even_two_mul b).neg_pow]
  rw [hsq, hcos, hsin, pow_mul]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [show 4 * (1 - (1 - ((w' - w) * Complex.I / 2) ^ 2)) = (-1) * (w + -w') ^ 2 by
    rw [div_pow, mul_pow, hI]; ring, mul_pow]
  ring

/-- `4^b (1 − z²)^b = ∑_{k=0}^{2b} (−1)^{k+b} binom(2b, k) T_{2k−2b}(z)` for every complex `z`. -/
theorem sym_eval_complex (b : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (2 * b + 1),
        ((-1 : ℂ) ^ (k + b) * ((2 * b).choose k : ℂ)) *
          (Chebyshev.T ℂ (2 * (k : ℤ) - 2 * (b : ℤ))).eval z =
      (4 * (1 - z ^ 2)) ^ b := by
  obtain ⟨θ, rfl⟩ := Complex.cos_surjective z
  simp only [Chebyshev.T_complex_cos]
  exact key_eval b θ

/-- `4^b (1 − x²)^b = ∑_{k=0}^{2b} (−1)^{k+b} binom(2b, k) T_{2k−2b}(x)` for every real `x`. -/
theorem sym_eval (b : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (2 * b + 1),
        ((-1 : ℝ) ^ (k + b) * ((2 * b).choose k : ℝ)) *
          (Chebyshev.T ℝ (2 * (k : ℤ) - 2 * (b : ℤ))).eval x =
      (4 * (1 - x ^ 2)) ^ b := by
  apply Complex.ofReal_injective
  push_cast
  exact sym_eval_complex b x

/-- The folded form, the cosine series (82)–(83): `4^b (1 − x²)^b =
binom(2b, b) + 2 ∑_{r<b} (−1)^{r+1} binom(2b, b+r+1) T_{2r+2}(x)`. -/
theorem fold_eval (b : ℕ) (x : ℝ) :
    (4 * (1 - x ^ 2)) ^ b =
      ((2 * b).choose b : ℝ) + 2 * ∑ r ∈ Finset.range b,
        (-1 : ℝ) ^ (r + 1) * ((2 * b).choose (b + r + 1) : ℝ) *
          (Chebyshev.T ℝ (2 * (r : ℤ) + 2)).eval x := by
  rw [← sym_eval b x, sum_range_symm b, nsmul_eq_mul]
  · have hb : (-1 : ℝ) ^ (b + b) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have hT0 : 2 * (b : ℤ) - 2 * (b : ℤ) = 0 := by ring
    rw [hb, hT0, Chebyshev.T_zero, eval_one, one_mul, mul_one]
    congr 1
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hs : (-1 : ℝ) ^ (b + r + 1 + b) = (-1) ^ (r + 1) := by
      rw [show b + r + 1 + b = 2 * b + (r + 1) by ring, pow_add, pow_mul]; norm_num
    have hT : 2 * ((b : ℤ) + r + 1) - 2 * (b : ℤ) = 2 * (r : ℤ) + 2 := by ring
    rw [hs, hT]
  · intro k hk
    have hs : (-1 : ℝ) ^ (2 * b - k + b) = (-1) ^ (k + b) := by
      rw [pow_add, pow_add, neg_one_pow_two_mul_sub b k hk]
    have hT : 2 * ((2 * b - k : ℕ) : ℤ) - 2 * (b : ℤ) = -(2 * (k : ℤ) - 2 * (b : ℤ)) := by
      push_cast [Nat.cast_sub hk]
      ring
    rw [hs, Nat.choose_symm hk, hT, Chebyshev.T_neg]

/-! ### The coefficients -/

/-- The bracket as a sum over `range (b − j)`. -/
theorem coeffCKS_eq_range (b j : ℕ) :
    coeffCKS b j =
      (∑ r ∈ Finset.range (b - j), ((2 * b).choose (b + (j + 1 + r)) : ℝ)) / 2 ^ (2 * b) := by
  unfold coeffCKS
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show b + 1 - (j + 1) = b - j by omega]

/-- An empty bracket: `j ≥ b`. -/
theorem coeffCKS_eq_zero {b j : ℕ} (h : b ≤ j) : coeffCKS b j = 0 := by
  rw [coeffCKS_eq_range, show b - j = 0 by omega]
  simp

theorem coeffCKS_nonneg (b j : ℕ) : 0 ≤ coeffCKS b j := by
  unfold coeffCKS
  positivity

/-- The difference of consecutive brackets, `CKS` (86): `[j] − [j+1] = binom(2b, b+j+1)/2^{2b}`. -/
theorem coeffCKS_eq_succ_add {b j : ℕ} (h : j < b) :
    coeffCKS b j = coeffCKS b (j + 1) + ((2 * b).choose (b + j + 1) : ℝ) / 2 ^ (2 * b) := by
  rw [coeffCKS_eq_range, coeffCKS_eq_range, ← add_div, show b - j = (b - (j + 1)) + 1 by omega,
    Finset.sum_range_succ']
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    ring

/-- `binom(2b, b) + 2 ∑_{i=1}^{b} binom(2b, b+i) = 2^{2b}`, so `2[0] = 1 − binom(2b, b)/2^{2b}`
(the coefficient of `r = 0`, p. 20). -/
theorem two_mul_coeffCKS_zero (b : ℕ) :
    2 * coeffCKS b 0 = 1 - ((2 * b).choose b : ℝ) / 2 ^ (2 * b) := by
  have hsum : ∑ k ∈ Finset.range (2 * b + 1), ((2 * b).choose k : ℝ) = 2 ^ (2 * b) := by
    exact_mod_cast Nat.sum_range_choose (2 * b)
  rw [sum_range_symm b (fun k => ((2 * b).choose k : ℝ)) (fun k hk => by
    simp only [Nat.choose_symm hk])] at hsum
  rw [coeffCKS_eq_range, Nat.sub_zero]
  have hpos : (0 : ℝ) < 2 ^ (2 * b) := by positivity
  field_simp
  rw [nsmul_eq_mul] at hsum
  have hc : ∑ r ∈ Finset.range b, ((2 * b).choose (b + (0 + 1 + r)) : ℝ) =
      ∑ r ∈ Finset.range b, ((2 * b).choose (b + r + 1) : ℝ) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    ring
  rw [hc]
  push_cast at hsum
  linarith

/-! ### `CKS` Lemma 18 -/

/-- The value of `chebSum`. -/
theorem eval_chebSum (b n : ℕ) (x : ℝ) :
    (chebSum b n).eval x =
      4 * ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x := by
  simp [chebSum, eval_finsetSum]

/-- `2x T_{2j+1}(x) = T_{2j+2}(x) + T_{2j}(x)` (the product-to-sum formula of (84)). -/
theorem two_mul_X_mul_T (j : ℕ) (x : ℝ) :
    2 * x * (Chebyshev.T ℝ (2 * (j : ℤ) + 1)).eval x =
      (Chebyshev.T ℝ (2 * (j : ℤ) + 2)).eval x + (Chebyshev.T ℝ (2 * (j : ℤ))).eval x := by
  have h := Chebyshev.T_add_one ℝ (2 * (j : ℤ) + 1)
  rw [show 2 * (j : ℤ) + 1 + 1 = 2 * (j : ℤ) + 2 by ring,
    show 2 * (j : ℤ) + 1 - 1 = 2 * (j : ℤ) by ring] at h
  rw [h]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
  ring

/-- `x · (77) = 1 − (1 − x²)^b`: the coefficient comparison (85)–(87). -/
theorem x_mul_eval_chebSum (b : ℕ) (x : ℝ) :
    x * (chebSum b b).eval x = 1 - (1 - x ^ 2) ^ b := by
  have hpos : (0 : ℝ) < 2 ^ (2 * b) := by positivity
  -- the left side, by (84)
  have hL : x * (chebSum b b).eval x =
      2 * ∑ j ∈ Finset.range b,
          (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ) + 2)).eval x +
        2 * ∑ j ∈ Finset.range b,
          (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ))).eval x := by
    rw [eval_chebSum, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := two_mul_X_mul_T j x
    linear_combination (2 * (-1 : ℝ) ^ j * coeffCKS b j) * this
  -- the even terms, shifted by one (the bracket vanishes at `j = b`)
  have hshift : ∑ j ∈ Finset.range b,
        (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ))).eval x =
      coeffCKS b 0 + ∑ j ∈ Finset.range b,
        (-1 : ℝ) ^ (j + 1) * coeffCKS b (j + 1) * (Chebyshev.T ℝ (2 * (j : ℤ) + 2)).eval x := by
    have hb : (-1 : ℝ) ^ b * coeffCKS b b * (Chebyshev.T ℝ (2 * (b : ℤ))).eval x = 0 := by
      rw [coeffCKS_eq_zero (le_refl b), mul_zero, zero_mul]
    have e := Finset.sum_range_succ'
      (fun j => (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ))).eval x) b
    have e2 := Finset.sum_range_succ
      (fun j => (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ))).eval x) b
    beta_reduce at e e2
    rw [hb, add_zero] at e2
    rw [e2] at e
    have hs : ∀ j ∈ Finset.range b,
        (-1 : ℝ) ^ (j + 1) * coeffCKS b (j + 1) * (Chebyshev.T ℝ (2 * ((j + 1 : ℕ) : ℤ))).eval x =
          (-1 : ℝ) ^ (j + 1) * coeffCKS b (j + 1) * (Chebyshev.T ℝ (2 * (j : ℤ) + 2)).eval x := by
      intro j _
      rw [show (2 * ((j + 1 : ℕ) : ℤ)) = 2 * (j : ℤ) + 2 by push_cast; ring]
    rw [e, Finset.sum_congr rfl hs]
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, Chebyshev.T_zero, eval_one, mul_one]
    ring
  -- the right side, by (82)–(83)
  have hR : (1 - x ^ 2) ^ b = (((2 * b).choose b : ℝ) + 2 * ∑ r ∈ Finset.range b,
      (-1 : ℝ) ^ (r + 1) * ((2 * b).choose (b + r + 1) : ℝ) *
        (Chebyshev.T ℝ (2 * (r : ℤ) + 2)).eval x) / 2 ^ (2 * b) := by
    rw [eq_div_iff hpos.ne', ← fold_eval, mul_pow,
      show (4 : ℝ) ^ b = 2 ^ (2 * b) by rw [pow_mul]; norm_num]
    ring
  have hd : ∀ j ∈ Finset.range b,
      (-1 : ℝ) ^ j * coeffCKS b j * (Chebyshev.T ℝ (2 * (j : ℤ) + 2)).eval x +
        (-1 : ℝ) ^ (j + 1) * coeffCKS b (j + 1) * (Chebyshev.T ℝ (2 * (j : ℤ) + 2)).eval x =
      -((-1 : ℝ) ^ (j + 1) * ((2 * b).choose (b + j + 1) : ℝ) *
        (Chebyshev.T ℝ (2 * (j : ℤ) + 2)).eval x) / 2 ^ (2 * b) := by
    intro j hj
    rw [coeffCKS_eq_succ_add (Finset.mem_range.mp hj)]
    field_simp
    ring
  have hsum := Finset.sum_congr rfl hd
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_neg_distrib] at hsum
  have h0 := two_mul_coeffCKS_zero b
  rw [hL, hshift, hR]
  linear_combination 2 * hsum + h0
