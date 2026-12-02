import QCertBench.QSPCHAR.Statement

/-!
# QSPCHAR: sanity checks for the statement

Everything here is proved; nothing here is part of the statement.

1. **The definitions are GSLW's.**
   * `P*` evaluated at a real `x` is `conj (P(x))` (`conjPoly_eval_ofReal`), and `ℜ[P]` evaluated
     at a real `x` is `ℜ(P(x))` (`IsRePart.eval`).
   * `deg(Q) ≤ k − 1`, read in `ℤ` with `deg 0 = −∞`, is `Q.degree < k` (`degree_lt_iff`).
   * Even and odd polynomials are even and odd functions (`IsEvenPoly.eval_neg`,
     `IsOddPoly.eval_neg`).
   * `phase φ` is the matrix exponential `e^{iφσ_z}` (`phase_eq_exp`), and for `x ∈ [−1, 1]`,
     `W x` is `e^{i arccos(x)σ_x}` (`W_eq_exp`), as GSLW p. 8 says.
   * `qspProd` multiplies in GSLW's order (`qspProd_zero`, `qspProd_one`, `qspProd_two`).
   * Under the parity in (i)–(ii), the complex comparisons (iv.c) and (v.b) are comparisons of
     real numbers: `P(ix)P*(ix) = |P(ix)|²` for even `P` (`ivc_eq`) and
     `(1 + x²)Q(ix)Q*(ix) = (1 + x²)|Q(ix)|²` for even `Q` (`vb_eq`).
2. **The hypotheses can hold, for every `k`.**
   * Properties (i)–(iii) hold for `(1, 0)` when `k` is even and for `(x, 1)` when `k` is odd
     (`props_exists`), and they fail for `(2, 0)` (`not_props_two`).
   * Both sides of (3) are met: `k = 0` with `P = e^{iφ₀}`, `Q = 0` (`thm3_k0`) and `k = 1` with
     `P = x`, `Q = 1` (`thm3_k1`).
   * The right-hand sides of Theorem 4, `CondP k` and `CondQ k`, hold for every `k`
     (`condP_exists`, `condQ_exists`), so the hypothesis of `Theorem4BwdOddP` can hold for every
     odd `k`; and `CondP` fails for `P = 2` (`not_condP_two`).
   * The right-hand side of Theorem 5 holds for every `k` (`thm5_rhs`).
   * The hypotheses of Lemma 6 hold for `A = 1` and every `k`, and for `A = 1 − x²` and every
     `k ≥ 1` (`lemma6_hyps_one`, `lemma6_hyps_one_sub_sq`).
-/

namespace QCertBench.QSPCHAR

open Polynomial Complex Set
open scoped ComplexOrder

/-! ### 1. The definitions -/

theorem conjPoly_eval_ofReal (P : ℂ[X]) (x : ℝ) :
    (conjPoly P).eval (x : ℂ) = (starRingEnd ℂ) (P.eval (x : ℂ)) := by
  rw [conjPoly, eval_map, ← Polynomial.eval₂_hom, Complex.conj_ofReal]

/-- `P*(z) = conj (P(conj z))` for every complex `z`. -/
theorem conjPoly_eval (P : ℂ[X]) (z : ℂ) :
    (conjPoly P).eval z = (starRingEnd ℂ) (P.eval ((starRingEnd ℂ) z)) := by
  rw [conjPoly, eval_map, ← Polynomial.eval₂_hom, Complex.conj_conj]

theorem IsRePart.eval {Pt : ℝ[X]} {P : ℂ[X]} (h : IsRePart Pt P) (x : ℝ) :
    Pt.eval x = (P.eval (x : ℂ)).re := by
  set n := max Pt.natDegree P.natDegree + 1
  rw [eval_eq_sum_range' (n := n) (by omega), eval_eq_sum_range' (n := n) (by omega),
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, ← Complex.ofReal_pow, Complex.re_mul_ofReal]

theorem degree_lt_iff (Q : ℂ[X]) (k : ℕ) :
    Q.degree < k ↔ ∀ n : ℕ, Q.coeff n ≠ 0 → (n : ℤ) ≤ k - 1 := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro h n hn
    by_contra hlt
    exact hn (h n (by omega))
  · intro h m hm
    by_contra hne
    have := h m hne
    omega

theorem IsEvenPoly.eval_neg {R : Type*} [CommRing R] {P : R[X]} (h : IsEvenPoly P) (z : R) :
    P.eval (-z) = P.eval z := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hev : Even n := by
    by_contra hodd
    exact (mem_support_iff.mp hn) (h n (Nat.not_even_iff_odd.mp hodd))
  rw [hev.neg_pow]

theorem IsOddPoly.eval_neg {R : Type*} [CommRing R] {P : R[X]} (h : IsOddPoly P) (z : R) :
    P.eval (-z) = -P.eval z := by
  rw [eval_eq_sum, eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hodd : Odd n := by
    by_contra hev
    exact (mem_support_iff.mp hn) (h n (Nat.not_odd_iff_even.mp hev))
  rw [hodd.neg_pow, mul_neg]

/-- `σ_z`. -/
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `σ_x`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem phase_eq_exp (φ : ℝ) : phase φ = NormedSpace.exp (((φ : ℂ) * I) • σz) := by
  have hσ : ((φ : ℂ) * I) • σz = Matrix.diagonal ![(φ : ℂ) * I, -((φ : ℂ) * I)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σz]
  rw [hσ, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

/-- The Hadamard-type matrix `[[1, 1], [1, −1]]`, which takes `σ_z` to `σ_x`. -/
private def H2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

private theorem H2_mul_H2 : H2 * H2 = (2 : ℂ) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

private theorem H2_inv : H2⁻¹ = (2⁻¹ : ℂ) • H2 := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.mul_smul, H2_mul_H2, smul_smul]
  norm_num

theorem W_eq_exp {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    W x = NormedSpace.exp (((Real.arccos x : ℂ) * I) • σx) := by
  set θ := Real.arccos x
  have hσ : ((θ : ℂ) * I) • σx = H2 * (((θ : ℂ) * I) • σz) * H2⁻¹ := by
    rw [H2_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H2, σx, σz, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hunit : IsUnit H2 := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [H2, Matrix.det_fin_two]
    norm_num
  rw [hσ, Matrix.exp_conj _ _ hunit, ← phase_eq_exp, H2_inv]
  have hc : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hs : Real.sin θ = √(1 - x ^ 2) := Real.sin_arccos x
  have he1 : Complex.exp (θ * I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : Complex.exp (-(θ * I)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [W, phase, H2, Matrix.mul_apply, Fin.sum_univ_two, he1, he2, hc, hs] <;> ring

theorem qspProd_zero (Φ : Fin 1 → ℝ) (x : ℝ) : qspProd Φ x = phase (Φ 0) := by
  simp [qspProd]

theorem qspProd_one (Φ : Fin 2 → ℝ) (x : ℝ) : qspProd Φ x = phase (Φ 0) * W x * phase (Φ 1) := by
  simp [qspProd, List.ofFn_succ, mul_assoc]

theorem qspProd_two (Φ : Fin 3 → ℝ) (x : ℝ) :
    qspProd Φ x = phase (Φ 0) * W x * phase (Φ 1) * W x * phase (Φ 2) := by
  simp [qspProd, List.ofFn_succ, mul_assoc]

/-- (iv.c) compares real numbers when `P` is even: `P(ix)P*(ix) = |P(ix)|²`. -/
theorem ivc_eq {P : ℂ[X]} (hP : IsEvenPoly P) (x : ℝ) :
    P.eval (I * x) * (conjPoly P).eval (I * x) = ((‖P.eval (I * x)‖ ^ 2 : ℝ) : ℂ) := by
  have hc : (starRingEnd ℂ) (I * x) = -(I * x) := by simp
  rw [conjPoly_eval, hc, hP.eval_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- (v.b) compares real numbers when `Q` is even: `(1 + x²)Q(ix)Q*(ix) = (1 + x²)|Q(ix)|²`. -/
theorem vb_eq {Q : ℂ[X]} (hQ : IsEvenPoly Q) (x : ℝ) :
    (1 + (x : ℂ) ^ 2) * Q.eval (I * x) * (conjPoly Q).eval (I * x) =
      (((1 + x ^ 2) * ‖Q.eval (I * x)‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_assoc, ivc_eq hQ]
  push_cast
  ring

/-! ### 2. The hypotheses can hold -/

private theorem isEvenPoly_one {R : Type*} [Semiring R] : IsEvenPoly (1 : R[X]) := by
  intro n hn
  have : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  simp [coeff_one, this]

private theorem isEvenPoly_zero {R : Type*} [Semiring R] : IsEvenPoly (0 : R[X]) :=
  fun _ _ => coeff_zero _

private theorem isOddPoly_zero {R : Type*} [Semiring R] : IsOddPoly (0 : R[X]) :=
  fun _ _ => coeff_zero _

private theorem isOddPoly_X {R : Type*} [Semiring R] [Nontrivial R] : IsOddPoly (X : R[X]) := by
  intro n hn
  have : n ≠ 1 := by rintro rfl; exact Nat.not_even_one hn
  simp [coeff_X, Ne.symm this]

/-- Properties (i)–(iii) hold for every `k`: for `(1, 0)` when `k` is even and for `(x, 1)` when
`k` is odd. -/
theorem props_exists (k : ℕ) : ∃ P Q : ℂ[X], Props k P Q := by
  rcases Nat.even_or_odd k with hk | hk
  · refine ⟨1, 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [degree_one]; exact_mod_cast Nat.zero_le k
    · rw [degree_zero]; exact WithBot.bot_lt_coe _
    · exact Or.inl ⟨by exact_mod_cast hk.natCast, isEvenPoly_one⟩
    · refine Or.inr ⟨?_, isOddPoly_zero⟩
      have : Even (k : ℤ) := by exact_mod_cast hk.natCast
      exact odd_sub_one.mpr this
    · intro x _; simp
  · refine ⟨X, 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [degree_X]; exact_mod_cast hk.pos
    · rw [degree_one]; exact_mod_cast hk.pos
    · exact Or.inr ⟨by exact_mod_cast hk.natCast, isOddPoly_X⟩
    · refine Or.inl ⟨?_, isEvenPoly_one⟩
      have : Odd (k : ℤ) := by exact_mod_cast hk.natCast
      exact Int.even_sub_one.mpr (Int.not_even_iff_odd.mpr this)
    · intro x _
      simp only [eval_X, eval_one, norm_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring

/-- Property (iii) is not trivial: it fails for `P = 2`, `Q = 0`. -/
theorem not_props_two (k : ℕ) : ¬ Props k (C 2) 0 := by
  rintro ⟨-, -, h⟩
  have := h 0 ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- `k = 0`: `Φ = (φ₀)` gives (3) with `P = e^{iφ₀}`, `Q = 0`. -/
theorem thm3_k0 (φ₀ : ℝ) (x : ℝ) :
    qspProd (fun _ : Fin 1 => φ₀) x = qspMat (C (exp (φ₀ * I))) 0 x := by
  rw [qspProd_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [phase, qspMat, conjPoly, ← Complex.exp_conj, Complex.conj_ofReal]

/-- `k = 1`: `Φ = (0, 0)` gives (3) with `P = x`, `Q = 1`. -/
theorem thm3_k1 (x : ℝ) : qspProd (fun _ : Fin 2 => (0 : ℝ)) x = qspMat X 1 x := by
  rw [qspProd_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [phase, W, qspMat, conjPoly]

/-- `CondP k` (the right-hand side of Theorem 4, first part) holds for every `k`: `P = 1` for
even `k`, `P = x` for odd `k`. -/
theorem condP_exists (k : ℕ) : ∃ P : ℂ[X], CondP k P := by
  rcases Nat.even_or_odd k with hk | hk
  · refine ⟨1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [degree_one]; exact_mod_cast Nat.zero_le k
    · exact Or.inl ⟨by exact_mod_cast hk.natCast, isEvenPoly_one⟩
    · intro x _; simp
    · intro x _; simp
    · intro _ x; simp [conjPoly]
  · refine ⟨X, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [degree_X]; exact_mod_cast hk.pos
    · exact Or.inr ⟨by exact_mod_cast hk.natCast, isOddPoly_X⟩
    · intro x hx
      simp only [eval_X, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr hx
    · intro x hx
      simp only [eval_X, Complex.norm_real, Real.norm_eq_abs]
      rcases hx with hx | hx
      · rw [abs_of_neg (by simp at hx; linarith)]; simp at hx; linarith
      · rw [abs_of_pos (by simp at hx; linarith)]; simpa using hx
    · intro he; exact absurd hk (Nat.not_odd_iff_even.mpr he)

/-- `CondP` is not trivial: (iv.a) fails for `P = 2`. -/
theorem not_condP_two (k : ℕ) : ¬ CondP k (C 2) := by
  rintro ⟨-, h, -⟩
  have := h 0 ⟨by norm_num, by norm_num⟩
  norm_num at this

/-- `CondQ k` (the right-hand side of Theorem 4, second part) holds for every `k`: `Q = 0` for
even `k`, `Q = 1` for odd `k`. -/
theorem condQ_exists (k : ℕ) : ∃ Q : ℂ[X], CondQ k Q := by
  rcases Nat.even_or_odd k with hk | hk
  · refine ⟨0, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [degree_zero]; exact WithBot.bot_lt_coe _
    · refine Or.inr ⟨?_, isOddPoly_zero⟩
      have : Even (k : ℤ) := by exact_mod_cast hk.natCast
      exact odd_sub_one.mpr this
    · intro x _; simp
    · intro ho; exact absurd ho (Nat.not_odd_iff_even.mpr hk)
  · refine ⟨1, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [degree_one]; exact_mod_cast hk.pos
    · refine Or.inl ⟨?_, isEvenPoly_one⟩
      have : Odd (k : ℤ) := by exact_mod_cast hk.natCast
      exact Int.even_sub_one.mpr (Int.not_even_iff_odd.mpr this)
    · intro x _
      simp only [eval_one, norm_one, mul_one]
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg x]
    · intro _ x
      rw [vb_eq isEvenPoly_one x]
      simp only [eval_one, norm_one, one_pow, mul_one]
      norm_cast
      nlinarith [sq_nonneg x]

/-- The right-hand side of Theorem 5 holds for every `k`, with `Pt = Qt = 0`. -/
theorem thm5_rhs (k : ℕ) :
    (((0 : ℝ[X]).degree ≤ k ∧ (0 : ℝ[X]).degree < k) ∧
      (HasParity (0 : ℝ[X]) k ∧ HasParity (0 : ℝ[X]) ((k : ℤ) - 1))) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, (0 : ℝ[X]).eval x ^ 2 + (1 - x ^ 2) * (0 : ℝ[X]).eval x ^ 2 ≤ 1 := by
  have hpar : ∀ z : ℤ, HasParity (0 : ℝ[X]) z := fun z => by
    rcases Int.even_or_odd z with h | h
    · exact Or.inl ⟨h, isEvenPoly_zero⟩
    · exact Or.inr ⟨h, isOddPoly_zero⟩
  refine ⟨⟨⟨?_, ?_⟩, hpar _, hpar _⟩, ?_⟩
  · rw [degree_zero]; exact bot_le
  · rw [degree_zero]; exact WithBot.bot_lt_coe _
  · intro x _; simp

/-- The hypotheses of Lemma 6 hold for `A = 1` and every `k`. -/
theorem lemma6_hyps_one (k : ℕ) :
    IsEvenPoly (1 : ℝ[X]) ∧ (1 : ℝ[X]).degree ≤ (2 * k : ℕ) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ (1 : ℝ[X]).eval x := by
  refine ⟨isEvenPoly_one, ?_, fun x _ => by simp⟩
  rw [degree_one]; exact_mod_cast Nat.zero_le _

/-- The hypotheses of Lemma 6 hold for `A = 1 − x²` and every `k ≥ 1`. -/
theorem lemma6_hyps_one_sub_sq (k : ℕ) (hk : 1 ≤ k) :
    IsEvenPoly (1 - X ^ 2 : ℝ[X]) ∧ (1 - X ^ 2 : ℝ[X]).degree ≤ (2 * k : ℕ) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ (1 - X ^ 2 : ℝ[X]).eval x := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have h0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
    have h2 : n ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.mpr even_two hn
    simp [coeff_one, coeff_X_pow, h0, h2]
  · calc (1 - X ^ 2 : ℝ[X]).degree ≤ max (1 : ℝ[X]).degree (X ^ 2 : ℝ[X]).degree :=
          degree_sub_le _ _
      _ ≤ 2 := by rw [degree_one, degree_X_pow]; exact max_le (by decide) le_rfl
      _ ≤ (2 * k : ℕ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  · intro x hx
    simp only [eval_sub, eval_one, eval_pow, eval_X]
    nlinarith [hx.1, hx.2]

end QCertBench.QSPCHAR
