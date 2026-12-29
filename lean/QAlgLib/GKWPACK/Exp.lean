import QAlgLib.GKWPACK.Choi

/-!
# GKWPACK: `e^A` is unitary, and Eqs. (78)–(80)

GKW24 p. 28. For skew-Hermitian `A`, `(e^A)† = e^{A†} = e^{−A}`, so `e^A` is unitary.

Eqs. (78)–(80), with operator norms at most `1/2` (issue USYN-19, `ITEM.md` R3). The steps are the
printed ones: the Taylor series of `e^A − e^B` (78), the identity (79)
`A^k − B^k = ∑_{ℓ=1}^k A^{k−ℓ}(A − B)B^{ℓ−1}`, the bound of each term by `2^{−(k−1)}‖A − B‖_HS`, and
`∑_{k≥2} k 2^{−(k−1)}/k! = √e − 1`. The term bound uses `‖XY‖_HS ≤ ‖X‖ ‖Y‖_HS` and
`‖XY‖_HS ≤ ‖X‖_HS ‖Y‖` with operator norms `‖X‖`, `‖Y‖`; it is here that the printed hypothesis
`‖A‖_HS, ‖B‖_HS ≤ 1/2` does not suffice. The normalized norm is the Frobenius norm divided by `√(2^n)`
(`hsNorm_eq_frob`), so the chain is proved for the Frobenius norm.

The exponential series is taken in Mathlib's Frobenius norm on matrices; as in Mathlib's own
`Matrix.exp_add_of_commute`, matching its topology with the one of `NormedSpace.exp` needs
`backward.isDefEq.respectTransparency false`.
-/

namespace QAlgLib.GKWPACK

open Matrix QAlgLib.CIRCUIT
open scoped Nat

noncomputable section

variable {n : ℕ}

/-- p. 28: "Let `A` be a skew Hermitian matrix (i.e., `A + A† = 0`). Then `e^A` is a unitary." -/
theorem expUnitary : ExpUnitary := by
  intro n A hA
  have hstar : Aᴴ = -A := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hA
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hstar,
    ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)), add_neg_cancel,
    NormedSpace.exp_zero]

section Frobenius

open scoped Matrix.Norms.Frobenius

lemma frob_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two]

/-- The normalized Hilbert–Schmidt norm is the Frobenius norm divided by `√d`. -/
lemma hsNorm_eq_frob {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsNorm A = ‖A‖ / √(Fintype.card ι : ℝ) := by
  rw [hsNorm_eq, ← frob_sq, Real.sqrt_div' _ (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma hsNorm_smul {ι : Type*} [Fintype ι] (c : ℂ) (A : Matrix ι ι ℂ) :
    hsNorm (c • A) = ‖c‖ * hsNorm A := by
  rw [hsNorm_eq_frob, hsNorm_eq_frob, norm_smul, mul_div_assoc]

lemma hsNorm_add_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsNorm (A + B) ≤ hsNorm A + hsNorm B := by
  rw [hsNorm_eq_frob, hsNorm_eq_frob, hsNorm_eq_frob, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

lemma hsNorm_sub_comm {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    hsNorm (A - B) = hsNorm (B - A) := by
  rw [hsNorm_eq_frob, hsNorm_eq_frob, norm_sub_rev]

/-- `‖XY‖_HS ≤ ‖X‖ ‖Y‖_HS` with the operator norm of `X`, column by column. -/
lemma frob_mul_le_left (X Y : Op n) : ‖X * Y‖ ≤ ‖act X‖ * ‖Y‖ := by
  have key : ∀ j, ∑ i, ‖(X * Y) i j‖ ^ 2 ≤ ‖act X‖ ^ 2 * ∑ k, ‖Y k j‖ ^ 2 := by
    intro j
    let v : State n := WithLp.toLp 2 (fun k => Y k j)
    have h1 : ‖act X v‖ ≤ ‖act X‖ * ‖v‖ := (act X).le_opNorm v
    have h2 : ‖act X v‖ ^ 2 = ∑ i, ‖(X * Y) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [act_apply, Matrix.mul_apply]
    have h3 : ‖v‖ ^ 2 = ∑ k, ‖Y k j‖ ^ 2 := EuclideanSpace.norm_sq_eq v
    calc ∑ i, ‖(X * Y) i j‖ ^ 2 = ‖act X v‖ ^ 2 := h2.symm
      _ ≤ (‖act X‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖act X‖ ^ 2 * ∑ k, ‖Y k j‖ ^ 2 := by rw [mul_pow, h3]
  have hsq : ‖X * Y‖ ^ 2 ≤ (‖act X‖ * ‖Y‖) ^ 2 := by
    calc ‖X * Y‖ ^ 2 = ∑ j, ∑ i, ‖(X * Y) i j‖ ^ 2 := by rw [frob_sq, Finset.sum_comm]
      _ ≤ ∑ j, ‖act X‖ ^ 2 * ∑ k, ‖Y k j‖ ^ 2 := Finset.sum_le_sum fun j _ => key j
      _ = (‖act X‖ * ‖Y‖) ^ 2 := by rw [← Finset.mul_sum, mul_pow, frob_sq Y, Finset.sum_comm]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- `‖XY‖_HS ≤ ‖X‖_HS ‖Y‖` with the operator norm of `Y`, by taking adjoints. -/
lemma frob_mul_le_right (X Y : Op n) : ‖X * Y‖ ≤ ‖X‖ * ‖act Y‖ := by
  calc ‖X * Y‖ = ‖(X * Y)ᴴ‖ := (frobenius_norm_conjTranspose _).symm
    _ = ‖Yᴴ * Xᴴ‖ := by rw [conjTranspose_mul]
    _ ≤ ‖act Yᴴ‖ * ‖Xᴴ‖ := frob_mul_le_left _ _
    _ = ‖X‖ * ‖act Y‖ := by
        have h1 : ‖act Yᴴ‖ = ‖act Y‖ := Matrix.l2_opNorm_conjTranspose (𝕜 := ℂ) Y
        rw [h1, frobenius_norm_conjTranspose, mul_comm]

lemma norm_act_pow_le (A : Op n) : ∀ m : ℕ, ‖act (A ^ m)‖ ≤ ‖act A‖ ^ m
  | 0 => by
    rw [pow_zero, pow_zero, act_one]
    exact ContinuousLinearMap.norm_id_le
  | m + 1 => by
    rw [pow_succ, act_mul, pow_succ]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_act_pow_le A m) (norm_nonneg _))

/-- One term of (79): `‖A^a (A − B) B^b‖_HS ≤ 2^{−(a+b)} ‖A − B‖_HS` for operator norms at most
`1/2`. -/
lemma frob_term_le {A B : Op n} (hA : ‖act A‖ ≤ 1 / 2) (hB : ‖act B‖ ≤ 1 / 2) (a b : ℕ) :
    ‖A ^ a * (A - B) * B ^ b‖ ≤ (1 / 2) ^ (a + b) * ‖A - B‖ := by
  have ha : ‖act (A ^ a)‖ ≤ (1 / 2) ^ a :=
    (norm_act_pow_le A a).trans (pow_le_pow_left₀ (norm_nonneg _) hA a)
  have hb : ‖act (B ^ b)‖ ≤ (1 / 2) ^ b :=
    (norm_act_pow_le B b).trans (pow_le_pow_left₀ (norm_nonneg _) hB b)
  calc ‖A ^ a * (A - B) * B ^ b‖ ≤ ‖A ^ a * (A - B)‖ * ‖act (B ^ b)‖ := frob_mul_le_right _ _
    _ ≤ (‖act (A ^ a)‖ * ‖A - B‖) * ‖act (B ^ b)‖ :=
        mul_le_mul_of_nonneg_right (frob_mul_le_left _ _) (norm_nonneg _)
    _ ≤ ((1 / 2) ^ a * ‖A - B‖) * (1 / 2) ^ b :=
        mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hb (norm_nonneg _)
          (by positivity)
    _ = (1 / 2) ^ (a + b) * ‖A - B‖ := by rw [pow_add]; ring

/-- **Eq. (79)**: `A^k − B^k = ∑_{ℓ=1}^k A^{k−ℓ}(A − B)B^{ℓ−1}`, indexed here by `ℓ − 1`. -/
lemma pow_sub_pow_eq (A B : Op n) (k : ℕ) :
    A ^ k - B ^ k = ∑ ℓ ∈ Finset.range k, A ^ (k - 1 - ℓ) * (A - B) * B ^ ℓ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∑ ℓ ∈ Finset.range k, A ^ (k + 1 - 1 - ℓ) * (A - B) * B ^ ℓ =
        A * ∑ ℓ ∈ Finset.range k, A ^ (k - 1 - ℓ) * (A - B) * B ^ ℓ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓ' := Finset.mem_range.1 hℓ
      rw [show k + 1 - 1 - ℓ = (k - 1 - ℓ) + 1 by omega, pow_succ']
      simp only [mul_assoc]
    rw [Finset.sum_range_succ, h, ← ih, show k + 1 - 1 - k = 0 by omega, pow_zero, one_mul,
      pow_succ', pow_succ']
    noncomm_ring

/-- The bound of the line before (80), with operator norms:
`‖A^m − B^m‖_HS ≤ m 2^{−(m−1)} ‖A − B‖_HS`. -/
lemma frob_pow_sub_pow_le {A B : Op n} (hA : ‖act A‖ ≤ 1 / 2) (hB : ‖act B‖ ≤ 1 / 2) (m : ℕ) :
    ‖A ^ m - B ^ m‖ ≤ m * (1 / 2) ^ (m - 1) * ‖A - B‖ := by
  rw [pow_sub_pow_eq]
  calc ‖∑ ℓ ∈ Finset.range m, A ^ (m - 1 - ℓ) * (A - B) * B ^ ℓ‖
      ≤ ∑ ℓ ∈ Finset.range m, ‖A ^ (m - 1 - ℓ) * (A - B) * B ^ ℓ‖ := norm_sum_le _ _
    _ ≤ ∑ ℓ ∈ Finset.range m, (1 / 2 : ℝ) ^ (m - 1) * ‖A - B‖ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have h := frob_term_le hA hB (m - 1 - ℓ) ℓ
        rwa [show m - 1 - ℓ + ℓ = m - 1 by have := Finset.mem_range.1 hℓ; omega] at h
    _ = m * (1 / 2) ^ (m - 1) * ‖A - B‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

section Series

set_option backward.isDefEq.respectTransparency false

/-- The Taylor series (78) of `e^A − e^B − (A − B)`, from its third term on. -/
lemma hasSum_exp_sub_exp (A B : Op n) :
    HasSum (fun k : ℕ => (((k + 2)! : ℂ)⁻¹) • (A ^ (k + 2) - B ^ (k + 2)))
      (NormedSpace.exp A - NormedSpace.exp B - (A - B)) := by
  have h := (hasSum_nat_add_iff' 2).2
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).sub
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, sub_self, zero_add, ← smul_sub] at h
  exact h

/-- (78)–(79) and the line before (80): `‖e^A − e^B − (A − B)‖_HS ≤ (√e − 1) ‖A − B‖_HS`. -/
lemma frob_exp_sub_exp_sub_le {A B : Op n} (hA : ‖act A‖ ≤ 1 / 2) (hB : ‖act B‖ ≤ 1 / 2) :
    ‖NormedSpace.exp A - NormedSpace.exp B - (A - B)‖ ≤ (Real.exp (1 / 2) - 1) * ‖A - B‖ := by
  have hr : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) / (k + 1)! * ‖A - B‖)
      ((Real.exp (1 / 2) - 1) * ‖A - B‖) := by
    have h1 : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k / k !) (Real.exp (1 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (1 / 2 : ℝ)
    have h2 := (hasSum_nat_add_iff' 1).2 h1
    rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    exact h2.mul_right _
  refine (hasSum_exp_sub_exp A B).norm_le_of_bounded hr fun k => ?_
  have hb := frob_pow_sub_pow_le hA hB (k + 2)
  rw [show k + 2 - 1 = k + 1 by omega] at hb
  have hfact : ((k + 2)! : ℝ) = (k + 2) * (k + 1)! := by
    rw [show (k + 2)! = (k + 2) * (k + 1)! from Nat.factorial_succ (k + 1)]
    push_cast
    ring
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  have hk1 : ((k + 1)! : ℝ) ≠ 0 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  calc ((k + 2)! : ℝ)⁻¹ * ‖A ^ (k + 2) - B ^ (k + 2)‖
      ≤ ((k + 2)! : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) * (1 / 2) ^ (k + 1) * ‖A - B‖) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (1 / 2 : ℝ) ^ (k + 1) / (k + 1)! * ‖A - B‖ := by
        rw [hfact]
        push_cast
        field_simp

/-- (78)–(80) for the Frobenius norm: `‖e^A − e^B‖ ≥ (2 − √e) ‖A − B‖`. -/
lemma frob_eq80 {A B : Op n} (hA : ‖act A‖ ≤ 1 / 2) (hB : ‖act B‖ ≤ 1 / 2) :
    (2 - Real.exp (1 / 2)) * ‖A - B‖ ≤ ‖NormedSpace.exp A - NormedSpace.exp B‖ := by
  have h1 := frob_exp_sub_exp_sub_le hA hB
  have h2 := norm_sub_le (NormedSpace.exp A - NormedSpace.exp B)
    (NormedSpace.exp A - NormedSpace.exp B - (A - B))
  rw [sub_sub_cancel] at h2
  linarith

/-- **Eqs. (78)–(80)**, with operator norms at most `1/2` (issue USYN-19). -/
theorem eq_78_80 : Eq_78_80 := by
  intro n A B _ _ hA hB
  have hc : 0 < √(Fintype.card (Qubits n) : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  have he : √(Real.exp 1) = Real.exp (1 / 2) := (Real.exp_half 1).symm
  have hs : √(Real.exp 1) ≤ 5 / 3 := by
    calc √(Real.exp 1) ≤ √((5 / 3 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by
          have := Real.exp_one_lt_d9
          norm_num at this ⊢
          linarith)
      _ = 5 / 3 := Real.sqrt_sq (by norm_num)
  constructor
  · rw [hsNorm_eq_frob, hsNorm_eq_frob, he, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (frob_eq80 hA hB) hc.le
  · have h0 := hsNorm_nonneg (A - B)
    have h3 : (1 / 3 : ℝ) ≤ 2 - √(Real.exp 1) := by linarith
    calc hsNorm (A - B) / 3 = (1 / 3) * hsNorm (A - B) := by ring
      _ ≤ (2 - √(Real.exp 1)) * hsNorm (A - B) := mul_le_mul_of_nonneg_right h3 h0

end Series

end Frobenius

end

end QAlgLib.GKWPACK
