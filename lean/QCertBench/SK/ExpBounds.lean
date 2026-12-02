import QCertBench.SK.Basic
import QCertBench.HAMSIM.Lemma1

/-!
# SK: the matrix exponential (block `matexp`)

Taylor remainders of `NormedSpace.exp` on `d × d` matrices from its series: for `‖Z‖ ≤ 1`,
`‖exp Z − (I + Z + Z²/2)‖ ≤ ‖Z‖³` and `‖exp Z − (I + Z)‖ ≤ ‖Z‖²` (Mathlib's real `Real.exp_bound`
on the norms); and `exp` of a skew-Hermitian matrix is unitary.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

variable {d : ℕ}

/-- `‖Xᵐ‖ ≤ ‖X‖ᵐ`, also for `m = 0` (where `‖I‖ ≤ 1`, and `‖I‖ = 0` for `d = 0`). -/
theorem norm_pow_le_pow (X : Mat d) : ∀ m : ℕ, ‖X ^ m‖ ≤ ‖X‖ ^ m
  | 0 => by rw [pow_zero, pow_zero]; exact HYBRID.norm_one_le
  | m + 1 => norm_pow_le' X (Nat.succ_pos m)

/-- The tail of the exponential series is bounded by the tail of the real series of the norm. -/
theorem norm_exp_sub_taylor_le (X : Mat d) (n : ℕ) :
    ‖NormedSpace.exp X - ∑ i ∈ Finset.range n, ((i ! : ℂ)⁻¹) • X ^ i‖ ≤
      Real.exp ‖X‖ - ∑ i ∈ Finset.range n, ‖X‖ ^ i / i ! := by
  have hX : HasSum (fun i => ((i ! : ℂ)⁻¹) • X ^ i) (NormedSpace.exp X) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  have hr : HasSum (fun i => ‖X‖ ^ i / i !) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖X‖
  have hXt := (hasSum_nat_add_iff' n).2 hX
  have hrt := (hasSum_nat_add_iff' n).2 hr
  rw [← hXt.tsum_eq]
  refine tsum_of_norm_bounded hrt fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr
  exact norm_pow_le_pow _ _

theorem taylor_three (X : Mat d) :
    ∑ i ∈ Finset.range 3, ((i ! : ℂ)⁻¹) • X ^ i = 1 + X + (1 / 2 : ℂ) • (X * X) := by
  simp [Finset.sum_range_succ, pow_two]

theorem taylor_two (X : Mat d) :
    ∑ i ∈ Finset.range 2, ((i ! : ℂ)⁻¹) • X ^ i = 1 + X := by
  simp [Finset.sum_range_succ]

/-- `‖exp Z − (I + Z + Z²/2)‖ ≤ ‖Z‖³` for `‖Z‖ ≤ 1`. -/
theorem norm_exp_sub_quad_le (X : Mat d) (h : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - (1 + X + (1 / 2 : ℂ) • (X * X))‖ ≤ ‖X‖ ^ 3 := by
  have h1 := norm_exp_sub_taylor_le X 3
  rw [taylor_three] at h1
  have h2 := Real.exp_bound (x := ‖X‖) (by rwa [abs_norm]) (n := 3) (by norm_num)
  rw [abs_norm] at h2
  have h3 : Real.exp ‖X‖ - ∑ i ∈ Finset.range 3, ‖X‖ ^ i / i ! ≤
      ‖X‖ ^ 3 * ((Nat.succ 3 : ℕ) / ((3 ! : ℕ) * 3)) := (le_abs_self _).trans h2
  have h4 : ‖X‖ ^ 3 * ((Nat.succ 3 : ℕ) / ((3 ! : ℕ) * 3) : ℝ) ≤ ‖X‖ ^ 3 := by
    have : ((Nat.succ 3 : ℕ) / ((3 ! : ℕ) * 3) : ℝ) ≤ 1 := by
      norm_num [Nat.factorial]
    exact mul_le_of_le_one_right (by positivity) this
  linarith

/-- `‖exp Z − (I + Z)‖ ≤ ‖Z‖²` for `‖Z‖ ≤ 1`. -/
theorem norm_exp_sub_lin_le (X : Mat d) (h : ‖X‖ ≤ 1) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 := by
  have h1 := norm_exp_sub_taylor_le X 2
  rw [taylor_two] at h1
  have h2 := Real.exp_bound (x := ‖X‖) (by rwa [abs_norm]) (n := 2) (by norm_num)
  rw [abs_norm] at h2
  have h3 : Real.exp ‖X‖ - ∑ i ∈ Finset.range 2, ‖X‖ ^ i / i ! ≤
      ‖X‖ ^ 2 * ((Nat.succ 2 : ℕ) / ((2 ! : ℕ) * 2)) := (le_abs_self _).trans h2
  have h4 : ‖X‖ ^ 2 * ((Nat.succ 2 : ℕ) / ((2 ! : ℕ) * 2) : ℝ) ≤ ‖X‖ ^ 2 := by
    have : ((Nat.succ 2 : ℕ) / ((2 ! : ℕ) * 2) : ℝ) ≤ 1 := by
      norm_num [Nat.factorial]
    exact mul_le_of_le_one_right (by positivity) this
  linarith

/-- `exp Z` is unitary when `Z† = −Z`. -/
theorem exp_mem_unitary_of_skew {Z : Mat d} (h : Zᴴ = -Z) :
    NormedSpace.exp Z ∈ unitaryGroup (Fin d) ℂ := by
  have hA : (Complex.I • Z).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, h, smul_neg, ← neg_smul]
    congr 1
    simp
  have := HAMSIM.exp_mem_unitary hA 1
  rwa [Complex.ofReal_one, mul_one, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    at this

/-- `exp(iF)` is unitary for Hermitian `F`. -/
theorem exp_I_smul_mem_unitary {F : Mat d} (hF : F.IsHermitian) (c : ℝ) :
    NormedSpace.exp (((c : ℂ) * Complex.I) • F) ∈ unitaryGroup (Fin d) ℂ := by
  refine exp_mem_unitary_of_skew ?_
  rw [conjTranspose_smul, hF.eq, ← neg_smul]
  congr 1
  simp [Complex.conj_ofReal]

end

end QCertBench.SK
