import QAlgLib.BLOCKFLAT.Entries
import QAlgLib.HYBRID.Basic

/-!
# BLOCKFLAT: a choice of `D₁` with all blocks small (YZZ26 Eqs. (26)–(41), p. 4)

The second half of the proof of Lemma III.1. Here `d = 2^n` with `n = r + k`, `b = 2^k`, `D = 2^r`,
and `W` stands for `U D₂ H_d`: a unitary matrix whose entries are all below `α` (25).

* `rankOne`: `B_ℓ = a_ℓ z_ℓ†`, with `a_ℓ` the columns of a matrix `A` and `z_ℓ†` the rows of a
  matrix `Z`. `mul_diagonal_mul_eq_sum` (30): `A diag(η) Z = ∑_ℓ η_ℓ B_ℓ`.
* `rankOne_mul_conjTranspose`, `sum_vecMulVec_col`, `posSemidef_sub_sum` (31)–(32), and
  `conjTranspose_mul_rankOne`, `sum_vecMulVec_row` (33): the two variance matrices.
* `varianceParam_rankOne_le` (34)–(35): `σ² ≤ μ`.
* `slab`, `slab_conjTranspose_mul_self`, `sum_norm_sq_slab_row_lt` (26)–(28) for `Z_J = W P_J†`;
  `sum_norm_sq_col`, `blockSel_walsh_mul_conjTranspose` (29), (31) for `A = P_I H_d`.
* `prob_block_ge` (36)–(38), with item `MATCONC`'s `prob_norm_ge_le`, which is Lemma II.4 with an
  upper bound on `σ²` in place of `σ²`.
* `prob_exists_block_ge` (39)–(41), and `exists_signs_blocks`, the choice of `D₁`.
-/

namespace QAlgLib.BLOCKFLAT

open Matrix MeasureTheory QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-! ## The series `∑_ℓ η_ℓ a_ℓ z_ℓ†` -/

section RankOne

variable {ι m l : Type*} [Fintype ι] [Fintype m] [Fintype l]

/-- YZZ26 p. 4: `B_ℓ = a_ℓ z_ℓ†`, where `a_ℓ` is the `ℓ`-th column of `A` and `z_ℓ†` is the `ℓ`-th
row of `Z`. -/
def rankOne (A : Matrix m ι ℂ) (Z : Matrix ι l ℂ) (ℓ : ι) : Matrix m l ℂ :=
  vecMulVec (A.col ℓ) (Z.row ℓ)

omit [Fintype m] [Fintype l] in
/-- **Eq. (30)**: `A diag(η) Z = ∑_ℓ η_ℓ a_ℓ z_ℓ†`. -/
lemma mul_diagonal_mul_eq_sum [DecidableEq ι] (A : Matrix m ι ℂ) (Z : Matrix ι l ℂ) (η : ι → ℝ) :
    A * Matrix.diagonal (fun ℓ => ((η ℓ : ℝ) : ℂ)) * Z = ∑ ℓ, η ℓ • rankOne A Z ℓ := by
  ext i j
  rw [mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [mul_diagonal, Matrix.smul_apply, rankOne, vecMulVec_apply, col_apply, row_apply,
    Complex.real_smul]
  ring

omit [Fintype ι] [Fintype m] in
/-- **Eq. (32), the first equality**: `B_ℓ B_ℓ† = ‖z_ℓ‖² a_ℓ a_ℓ†`. -/
lemma rankOne_mul_conjTranspose (A : Matrix m ι ℂ) (Z : Matrix ι l ℂ) (ℓ : ι) :
    rankOne A Z ℓ * (rankOne A Z ℓ)ᴴ =
      (∑ j, ‖Z ℓ j‖ ^ 2) • vecMulVec (A.col ℓ) (star (A.col ℓ)) := by
  have h : Z.row ℓ ⬝ᵥ star (Z.row ℓ) = ((∑ j, ‖Z ℓ j‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.mul_conj']
  rw [rankOne, conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, h]
  ext i i'
  rw [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, vecMulVec_apply,
    Complex.real_smul]
  ring

omit [Fintype ι] [Fintype l] in
/-- **Eq. (33), the first equality**: `B_ℓ† B_ℓ = ‖a_ℓ‖² z_ℓ z_ℓ†`. -/
lemma conjTranspose_mul_rankOne (A : Matrix m ι ℂ) (Z : Matrix ι l ℂ) (ℓ : ι) :
    (rankOne A Z ℓ)ᴴ * rankOne A Z ℓ =
      (∑ i, ‖A i ℓ‖ ^ 2) • vecMulVec (star (Z.row ℓ)) (Z.row ℓ) := by
  have h : star (A.col ℓ) ⬝ᵥ A.col ℓ = ((∑ i, ‖A i ℓ‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  rw [rankOne, conjTranspose_vecMulVec, vecMulVec_mul_vecMulVec, h]
  ext j j'
  rw [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, vecMulVec_apply,
    Complex.real_smul]
  ring

omit [Fintype m] in
/-- `∑_ℓ a_ℓ a_ℓ† = A A†`. -/
lemma sum_vecMulVec_col (A : Matrix m ι ℂ) :
    ∑ ℓ, vecMulVec (A.col ℓ) (star (A.col ℓ)) = A * Aᴴ := by
  ext i j
  rw [Matrix.sum_apply, mul_apply]
  rfl

omit [Fintype l] in
/-- `∑_ℓ z_ℓ z_ℓ† = Z† Z`. -/
lemma sum_vecMulVec_row (Z : Matrix ι l ℂ) :
    ∑ ℓ, vecMulVec (star (Z.row ℓ)) (Z.row ℓ) = Zᴴ * Z := by
  ext i j
  rw [Matrix.sum_apply, mul_apply]
  rfl

variable [DecidableEq m]

/-- **Eq. (32)**: if `∑_ℓ a_ℓ a_ℓ† = A A† = I` and `‖z_ℓ‖² ≤ μ` for every `ℓ`, then
`∑_ℓ B_ℓ B_ℓ† = ∑_ℓ ‖z_ℓ‖² a_ℓ a_ℓ† ⪯ μ ∑_ℓ a_ℓ a_ℓ† = μ I` in the semidefinite order. -/
lemma posSemidef_sub_sum {A : Matrix m ι ℂ} {Z : Matrix ι l ℂ} {μ : ℝ} (hA : A * Aᴴ = 1)
    (hz : ∀ ℓ, ∑ j, ‖Z ℓ j‖ ^ 2 ≤ μ) :
    (μ • (1 : Matrix m m ℂ) - ∑ ℓ, rankOne A Z ℓ * (rankOne A Z ℓ)ᴴ).PosSemidef := by
  have h : μ • (1 : Matrix m m ℂ) - ∑ ℓ, rankOne A Z ℓ * (rankOne A Z ℓ)ᴴ =
      ∑ ℓ, (μ - ∑ j, ‖Z ℓ j‖ ^ 2) • vecMulVec (A.col ℓ) (star (A.col ℓ)) := by
    rw [← hA, ← sum_vecMulVec_col, Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [rankOne_mul_conjTranspose, sub_smul]
  rw [h]
  exact posSemidef_sum _ fun ℓ _ =>
    (posSemidef_vecMulVec_self_star _).smul (sub_nonneg.2 (hz ℓ))

open scoped MatrixOrder in
/-- If `0 ⪯ S ⪯ μ I`, then `‖S‖ ≤ μ`. Used for (35). -/
lemma norm_le_of_posSemidef {S : Matrix m m ℂ} {μ : ℝ} (hμ : 0 ≤ μ) (h0 : S.PosSemidef)
    (h1 : (μ • (1 : Matrix m m ℂ) - S).PosSemidef) : ‖S‖ ≤ μ := by
  refine (CStarAlgebra.norm_le_iff_le_algebraMap S hμ h0.nonneg).2 ?_
  rw [Algebra.algebraMap_eq_smul_one]
  exact Matrix.le_iff.2 h1

/-- **Eqs. (34)–(35)**: if `A A† = I`, `Z† Z = I`, `‖z_ℓ‖² ≤ μ` and `‖a_ℓ‖² = β ≤ μ` for every `ℓ`,
then `σ² = max{‖∑_ℓ B_ℓ B_ℓ†‖, ‖∑_ℓ B_ℓ† B_ℓ‖} ≤ max{μ, β} = μ`. The second matrix is
`β ∑_ℓ z_ℓ z_ℓ† = β Z† Z = β I` (33). -/
lemma varianceParam_rankOne_le [DecidableEq l] {A : Matrix m ι ℂ} {Z : Matrix ι l ℂ} {μ β : ℝ}
    (hA : A * Aᴴ = 1) (hZ : Zᴴ * Z = 1) (hz : ∀ ℓ, ∑ j, ‖Z ℓ j‖ ^ 2 ≤ μ)
    (ha : ∀ ℓ, ∑ i, ‖A i ℓ‖ ^ 2 = β) (hβ : 0 ≤ β) (hβμ : β ≤ μ) :
    MATCONC.varianceParam (rankOne A Z) ≤ μ := by
  refine max_le ?_ ?_
  · exact norm_le_of_posSemidef (hβ.trans hβμ)
      (posSemidef_sum _ fun ℓ _ => posSemidef_self_mul_conjTranspose _) (posSemidef_sub_sum hA hz)
  · have h : ∑ ℓ, (rankOne A Z ℓ)ᴴ * rankOne A Z ℓ = β • (1 : Matrix l l ℂ) := by
      rw [← hZ, ← sum_vecMulVec_row, Finset.smul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by rw [conjTranspose_mul_rankOne, ha]
    rw [h, norm_smul, Real.norm_of_nonneg hβ]
    exact (mul_le_of_le_one_right hβ HYBRID.norm_one_le).trans hβμ

end RankOne

/-! ## The two factors `P_I H_d` and `Z_J` -/

variable {r k : ℕ}

/-- **Eq. (26)**: the `d × b` column slab `Z_J = W P_J†`, with `W = U D₂ H_d`. -/
def slab (W : Op (r + k)) (J : Qubits r) : Matrix (Qubits (r + k)) (Qubits k) ℂ :=
  W * (blockSel k J)ᴴ

/-- **Eq. (27)**: the columns of `Z_J` are orthonormal, `Z_J† Z_J = I_b`. -/
lemma slab_conjTranspose_mul_self {W : Op (r + k)} (hW : W ∈ unitaryGroup (Qubits (r + k)) ℂ)
    (J : Qubits r) : (slab W J)ᴴ * slab W J = 1 := by
  have h := (mem_unitaryGroup_iff').1 hW
  rw [star_eq_conjTranspose] at h
  rw [slab, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Wᴴ, h, Matrix.one_mul, blockSel_mul_conjTranspose_self]

/-- YZZ26 Eq. (28): `μ = bα² = 16 (b/d) ln(2d)`, with `d = 2^n` and `b = 2^k`. -/
def mu (n k : ℕ) : ℝ :=
  16 * (2 ^ k / 2 ^ n) * Real.log (2 * 2 ^ n)

/-- **Eq. (28)**: if every entry of `W` is below `α`, then every row `z_ℓ†` of `Z_J` satisfies
`‖z_ℓ‖² < bα² = μ`. -/
lemma sum_norm_sq_slab_row_lt {W : Op (r + k)} (hα : ∀ p q, ‖W p q‖ < alpha (r + k))
    (J : Qubits r) (ℓ : Qubits (r + k)) : ∑ y, ‖slab W J ℓ y‖ ^ 2 < mu (r + k) k := by
  have h1 : ∀ y, ‖slab W J ℓ y‖ ^ 2 < alpha (r + k) ^ 2 := fun y => by
    rw [slab, mul_blockSel_conjTranspose_apply]
    exact pow_lt_pow_left₀ (hα _ _) (norm_nonneg _) two_ne_zero
  calc ∑ y, ‖slab W J ℓ y‖ ^ 2 < ∑ _y : Qubits k, alpha (r + k) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => h1 y
    _ = mu (r + k) k := by
        rw [Finset.sum_const, Finset.card_univ, DENSITY.card_qubits, nsmul_eq_mul, alpha_sq, mu]
        push_cast
        ring

/-- **Eq. (29)**: `a_ℓ = P_I H_d e_ℓ` satisfies `‖a_ℓ‖² = b/d`. -/
lemma sum_norm_sq_col (I : Qubits r) (ℓ : Qubits (r + k)) :
    ∑ y, ‖(blockSel k I * COUNT.walsh (r + k)) y ℓ‖ ^ 2 = 2 ^ k / 2 ^ (r + k) := by
  have h : ∀ y, ‖(blockSel k I * COUNT.walsh (r + k)) y ℓ‖ ^ 2 = 1 / 2 ^ (r + k) := by
    intro y
    rw [blockSel_mul_apply, walsh_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, norm_neg, norm_one, one_pow, mul_one,
      inv_pow, Real.sq_sqrt (by positivity), one_div]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_const, Finset.card_univ, DENSITY.card_qubits,
    nsmul_eq_mul]
  push_cast
  ring

/-- **Eq. (31)**: `∑_ℓ a_ℓ a_ℓ† = P_I H_d H_d† P_I† = I_b`. -/
lemma blockSel_walsh_mul_conjTranspose (I : Qubits r) :
    blockSel k I * COUNT.walsh (r + k) * (blockSel k I * COUNT.walsh (r + k))ᴴ = 1 := by
  have h := (mem_unitaryGroup_iff).1 (walsh_unitary (r + k))
  rw [star_eq_conjTranspose] at h
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (COUNT.walsh (r + k)), h,
    Matrix.one_mul, blockSel_mul_conjTranspose_self]

/-- YZZ26 p. 4, after (35): `μ ≥ b/d` because `16 ln(2d) > 1`. -/
lemma div_le_mu (n k : ℕ) : (2 : ℝ) ^ k / 2 ^ n ≤ mu n k := by
  have h1 : Real.log 2 ≤ Real.log (2 * 2 ^ n) := Real.log_le_log two_pos (two_le_two_mul_pow n)
  have h2 := Real.log_two_gt_d9
  have h3 : 1 ≤ 16 * Real.log (2 * 2 ^ n) := by linarith
  calc (2 : ℝ) ^ k / 2 ^ n ≤ 2 ^ k / 2 ^ n * (16 * Real.log (2 * 2 ^ n)) :=
        le_mul_of_one_le_right (by positivity) h3
    _ = mu n k := by
        rw [mu]
        ring

/-! ## One block, and all blocks -/

/-- YZZ26 p. 4: `t = 16 √(b/d) ln(2d)`, with `d = 2^n` and `b = 2^k`. -/
def tau (n k : ℕ) : ℝ :=
  16 * √((2 : ℝ) ^ k / 2 ^ n) * Real.log (2 * 2 ^ n)

lemma tau_nonneg (n k : ℕ) : 0 ≤ tau n k :=
  mul_nonneg (by positivity) (log_two_mul_pow_pos n).le

/-- The exponent in (38): `t²/(2μ) = 16² (b/d) ln²(2d) / (2μ) = 8 ln(2d)`. -/
lemma tau_sq_div (n k : ℕ) : tau n k ^ 2 / (2 * mu n k) = (8 : ℕ) * Real.log (2 * 2 ^ n) := by
  have hL := log_two_mul_pow_pos n
  have hβ : (0 : ℝ) < 2 ^ k / 2 ^ n := by positivity
  rw [tau, mu, mul_pow, mul_pow, Real.sq_sqrt hβ.le]
  generalize Real.log (2 * 2 ^ n) = L at hL ⊢
  generalize (2 : ℝ) ^ k / 2 ^ n = β at hβ ⊢
  push_cast
  field_simp
  norm_num

/-- **Eqs. (36)–(38)**: `Pr{‖P_I H_d D₁ Z_J‖ ≥ 16 √(b/d) ln(2d)} ≤ 2b (2d)^{−8}`, by Lemma II.4 with
`d₁ = d₂ = b`. -/
lemma prob_block_ge {W : Op (r + k)} (hW : W ∈ unitaryGroup (Qubits (r + k)) ℂ)
    (hα : ∀ p q, ‖W p q‖ < alpha (r + k)) (I J : Qubits r) :
    (MATCONC.coins (Qubits (r + k))).real
        {ω | tau (r + k) k ≤ ‖blockSel k I * COUNT.walsh (r + k) * signDiag ω * slab W J‖} ≤
      2 * 2 ^ k * ((2 * 2 ^ (r + k)) ^ 8)⁻¹ := by
  have hβ : (0 : ℝ) < 2 ^ k / 2 ^ (r + k) := by positivity
  have h1 : MATCONC.varianceParam (rankOne (blockSel k I * COUNT.walsh (r + k)) (slab W J)) ≤
      mu (r + k) k :=
    varianceParam_rankOne_le (blockSel_walsh_mul_conjTranspose I) (slab_conjTranspose_mul_self hW J)
      (fun ℓ => (sum_norm_sq_slab_row_lt hα J ℓ).le) (sum_norm_sq_col I) hβ.le (div_le_mu _ _)
  have h2 := MATCONC.prob_norm_ge_le _ (MATCONC.isRademacherFamily_coins (Qubits (r + k))) h1
    (hβ.trans_le (div_le_mu _ _)) (tau_nonneg (r + k) k)
  rw [tau_sq_div, exp_neg_mul_log (by positivity), DENSITY.card_qubits] at h2
  have h3 : ∀ ω : Qubits (r + k) → Bool,
      blockSel k I * COUNT.walsh (r + k) * signDiag ω * slab W J =
        ∑ ℓ, MATCONC.sgn (ω ℓ) • rankOne (blockSel k I * COUNT.walsh (r + k)) (slab W J) ℓ :=
    fun ω => mul_diagonal_mul_eq_sum _ _ fun ℓ => MATCONC.sgn (ω ℓ)
  simp only [h3]
  refine h2.trans_eq ?_
  push_cast
  ring

/-- **Eqs. (39)–(41)**: the union bound over the `D²` pairs `I, J` gives
`Pr{∃ I, J : ‖P_I H_d D₁ Z_J‖ ≥ 16 √(b/d) ln(2d)} ≤ 2bD² (2d)^{−8} ≤ 2d² (2d)^{−8} < 1/2⁷`. -/
lemma prob_exists_block_ge (hk : 1 ≤ k) {W : Op (r + k)}
    (hW : W ∈ unitaryGroup (Qubits (r + k)) ℂ) (hα : ∀ p q, ‖W p q‖ < alpha (r + k)) :
    (MATCONC.coins (Qubits (r + k))).real {ω | ∃ I J : Qubits r,
        tau (r + k) k ≤ ‖blockSel k I * COUNT.walsh (r + k) * signDiag ω * slab W J‖} <
      1 / 2 ^ 7 := by
  have hb : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have hd : (1 : ℝ) < 2 ^ (r + k) := one_lt_pow₀ one_lt_two (by omega)
  have h1 : {ω : Qubits (r + k) → Bool | ∃ I J : Qubits r,
        tau (r + k) k ≤ ‖blockSel k I * COUNT.walsh (r + k) * signDiag ω * slab W J‖} =
      ⋃ IJ : Qubits r × Qubits r, {ω : Qubits (r + k) → Bool |
        tau (r + k) k ≤ ‖blockSel k IJ.1 * COUNT.walsh (r + k) * signDiag ω * slab W IJ.2‖} := by
    ext ω
    simp
  calc (MATCONC.coins (Qubits (r + k))).real {ω | ∃ I J : Qubits r,
        tau (r + k) k ≤ ‖blockSel k I * COUNT.walsh (r + k) * signDiag ω * slab W J‖}
      ≤ ∑ IJ : Qubits r × Qubits r, (MATCONC.coins (Qubits (r + k))).real {ω |
          tau (r + k) k ≤ ‖blockSel k IJ.1 * COUNT.walsh (r + k) * signDiag ω * slab W IJ.2‖} := by
        rw [h1]
        exact measureReal_iUnion_fintype_le _
    _ ≤ ∑ _IJ : Qubits r × Qubits r, 2 * 2 ^ k * ((2 * 2 ^ (r + k)) ^ 8)⁻¹ :=
        Finset.sum_le_sum fun IJ _ => prob_block_ge hW hα IJ.1 IJ.2
    _ = 2 * (2 ^ k * (2 ^ r) ^ 2) * ((2 * 2 ^ (r + k)) ^ 8)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, DENSITY.card_qubits,
          nsmul_eq_mul]
        push_cast
        ring
    _ ≤ 2 * (2 ^ (r + k)) ^ 2 * ((2 * 2 ^ (r + k)) ^ 8)⁻¹ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by positivity)
        have h2 : ((2 : ℝ) ^ (r + k)) ^ 2 = 2 ^ k * (2 ^ k * (2 ^ r) ^ 2) := by
          rw [pow_add]
          ring
        rw [h2]
        exact le_mul_of_one_le_left (by positivity) hb
    _ = 1 / (2 ^ 7 * (2 ^ (r + k)) ^ 6) := by
        generalize (2 : ℝ) ^ (r + k) = d at hd ⊢
        have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
        field_simp
    _ < 1 / 2 ^ 7 := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        exact lt_mul_of_one_lt_right (by positivity) (one_lt_pow₀ hd (by norm_num))

/-- **The choice of `D₁`** (YZZ26 p. 4, after (41)): some signs satisfy
`‖P_I H_d D₁ Z_J‖ < 16 √(b/d) ln(2d)` for all `I, J`. -/
theorem exists_signs_blocks (hk : 1 ≤ k) {W : Op (r + k)}
    (hW : W ∈ unitaryGroup (Qubits (r + k)) ℂ) (hα : ∀ p q, ‖W p q‖ < alpha (r + k)) :
    ∃ ω : Qubits (r + k) → Bool, ∀ I J : Qubits r,
      ‖blockSel k I * COUNT.walsh (r + k) * signDiag ω * slab W J‖ < tau (r + k) k := by
  by_contra! h
  have h1 : {ω : Qubits (r + k) → Bool | ∃ I J : Qubits r,
      tau (r + k) k ≤ ‖blockSel k I * COUNT.walsh (r + k) * signDiag ω * slab W J‖} = Set.univ :=
    Set.eq_univ_of_forall h
  have h2 := prob_exists_block_ge hk hW hα
  rw [h1, probReal_univ] at h2
  norm_num at h2

end

end QAlgLib.BLOCKFLAT
