import QAlgLib.LIUQDRIFT.Lemma5
import QAlgLib.LIUQDRIFT.Blocks

/-!
# LIUQDRIFT, part 2: the deterministic steps of Eq. (12)

`Liu26` (arXiv:2610.18589v1), App. B1, p. 15. With `F = H^{⊗n}`, `G = F H F` and `K = F S_σ G S_σ F`,

  `P H Pᵀ = F S_τ K S_τ F` (`flatP_conj`),

and with `A = K − diag(K)`, since `S_τ diag(K) S_τ = diag(K)`,

  `P H Pᵀ = F diag(K) F + F S_τ A S_τ F` (`flatP_conj_split`).

* **The diagonal part.** Every block of `F diag(K) F` has norm at most `max_y |K_yy|`
  (`norm_blk_walsh_diag_le`).
* **The off-diagonal part.** The `(I, J)` block of `F S_τ A S_τ F` is `R_I S_τ A S_τ C_J`, with `R_I` the
  `b` rows of `F` in block `I` and `C_J` the `b` columns of `F` in block `J` (`blk_off_eq`). Since `A` has
  zero diagonal, `R_I S_t A S_{t'} C_J = ∑_{z≠z'} t_z t'_{z'} A_{zz'} r_z c_{z'}ᵀ` for all real `t, t'`
  (`mul_diag_mul_diag_mul_eq_offDiag`): this is the form `∑_{y≠z} f_yz(τ_y, τ_z)` of Fact 3, and its
  decoupled form `∑_{y≠z} f_yz(τ_y, τ'_z)` is `R_I S_τ A S_{τ'} C_J`.
* **Norms.** `‖K‖ ≤ ‖H‖` (`norm_kMat_le`), `‖A‖ ≤ 2‖H‖` (`norm_offK_le`), and every row of `A` has
  squared length at most `‖H‖²` (`sum_norm_sq_offK_row_le`).

All are local derivation steps of the paper's proof of (12).
-/

namespace QAlgLib.LIUQDRIFT

open Matrix QAlgLib.CIRCUIT
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Norm facts -/

section Norms

variable {k : Type*} [Fintype k] [DecidableEq k]

/-- A column of `M` has squared length at most `‖M‖²`. -/
lemma sum_norm_sq_col_le (M : Matrix k k ℂ) (j : k) : ∑ i, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := sum_norm_sq_mulVec_le M (Pi.single j 1)
  have e1 : ∀ i, (M *ᵥ Pi.single j 1) i = M i j := fun i => by
    simp [mulVec, dotProduct, Pi.single_apply]
  have e2 : ∑ i, ‖(Pi.single j (1 : ℂ) : k → ℂ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp
  simp only [e1, e2, mul_one] at h
  exact h

/-- A row of `M` has squared length at most `‖M‖²`. -/
lemma sum_norm_sq_row_le (M : Matrix k k ℂ) (i : k) : ∑ j, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  have h := sum_norm_sq_col_le Mᴴ i
  rw [l2_opNorm_conjTranspose] at h
  simpa [conjTranspose_apply, norm_star] using h

/-- An entry of `M` has norm at most `‖M‖`. -/
lemma norm_entry_le (M : Matrix k k ℂ) (i j : k) : ‖M i j‖ ≤ ‖M‖ := by
  have h1 : ‖M i j‖ ^ 2 ≤ ∑ i', ‖M i' j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i' => ‖M i' j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans (sum_norm_sq_col_le M j))

/-- The squared Frobenius norm is at most `dim · ‖M‖²`. -/
lemma sum_sum_norm_sq_le (M : Matrix k k ℂ) :
    ∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ Fintype.card k * ‖M‖ ^ 2 := by
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, ‖M i j‖ ^ 2 ≤ ∑ _j : k, ‖M‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => sum_norm_sq_col_le M j
    _ = Fintype.card k * ‖M‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The real spectral norm is at most the Frobenius norm (the real case of item ODETAYLORLS's
`norm_le_of_frob`). -/
lemma normR_le_of_frob (A : Matrix k k ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ i, ∑ j, A i j ^ 2 ≤ c ^ 2) : ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM A]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Matrix.ofLp_toEuclideanCLM]
    calc ∑ i, ‖(A *ᵥ v.ofLp) i‖ ^ 2 ≤ ∑ i, (∑ j, A i j ^ 2) * ∑ j, ‖v.ofLp j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖(A *ᵥ v.ofLp) i‖ ≤ ∑ j, ‖A i j‖ * ‖v.ofLp j‖ := by
            show ‖∑ j, A i j * v.ofLp j‖ ≤ _
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
          have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
            (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
          simpa only [Real.norm_eq_abs, sq_abs] using h2
      _ = (∑ i, ∑ j, A i j ^ 2) * ∑ j, ‖v.ofLp j‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ c ^ 2 * ∑ j, ‖v.ofLp j‖ ^ 2 := by gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Norms

variable {n : ℕ}

lemma norm_walsh_le (n : ℕ) : ‖COUNT.walsh n‖ ≤ 1 :=
  HYBRID.norm_le_one_of_mem_unitaryGroup (BLOCKFLAT.walsh_unitary n)

lemma norm_signLayer_le {σ : Qubits n → ℝ} (hσ : ∀ x, |σ x| ≤ 1) : ‖signLayer σ‖ ≤ 1 := by
  rw [signLayer, BOOLORCL.signOracle, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun x => ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hσ x

lemma abs_le_one_of_sign {σ : Qubits n → ℝ} (hσ : IsSignVector σ) (x : Qubits n) : |σ x| ≤ 1 := by
  rcases hσ x with h | h <;> simp [h]

/-! ## `K`, `A` and the split of `P H Pᵀ` -/

/-- `K = F S_σ G S_σ F`, with `G = F H F` (p. 15). -/
def kMat (σ : Qubits n → ℝ) (H : Op n) : Op n :=
  COUNT.walsh n * signLayer σ * (COUNT.walsh n * H * COUNT.walsh n) * signLayer σ * COUNT.walsh n

/-- `A = K − diag(K)` (p. 15). -/
def offK (σ : Qubits n → ℝ) (H : Op n) : Op n :=
  kMat σ H - diagonal fun y => kMat σ H y y

/-- `P H Pᵀ = F S_τ K S_τ F`. -/
lemma flatP_conj (σ τ : Qubits n → ℝ) (H : Op n) :
    flatP σ τ * H * (flatP σ τ)ᵀ =
      COUNT.walsh n * signLayer τ * kMat σ H * signLayer τ * COUNT.walsh n := by
  rw [flatP_transpose]
  simp only [flatP, kMat, Matrix.mul_assoc]

/-- `S_τ D S_τ = D` for a diagonal `D` and a sign vector `τ`. -/
lemma signLayer_diag {τ : Qubits n → ℝ} (hτ : IsSignVector τ) (d : Qubits n → ℂ) :
    signLayer τ * diagonal d * signLayer τ = diagonal d := by
  rw [signLayer, BOOLORCL.signOracle, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  rcases hτ x with h | h <;> simp [h]

/-- **The split of `P H Pᵀ`**: `P H Pᵀ = F diag(K) F + F S_τ A S_τ F`. -/
lemma flatP_conj_split (σ : Qubits n → ℝ) {τ : Qubits n → ℝ} (hτ : IsSignVector τ) (H : Op n) :
    flatP σ τ * H * (flatP σ τ)ᵀ =
      COUNT.walsh n * diagonal (fun y => kMat σ H y y) * COUNT.walsh n +
        COUNT.walsh n * signLayer τ * offK σ H * signLayer τ * COUNT.walsh n := by
  rw [flatP_conj]
  have e : kMat σ H = diagonal (fun y => kMat σ H y y) + offK σ H := by
    unfold offK
    abel
  conv_lhs => rw [e]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  have e2 : COUNT.walsh n * signLayer τ * diagonal (fun y => kMat σ H y y) * signLayer τ *
      COUNT.walsh n = COUNT.walsh n * (signLayer τ * diagonal (fun y => kMat σ H y y) *
        signLayer τ) * COUNT.walsh n := by
    simp only [Matrix.mul_assoc]
  rw [e2, signLayer_diag hτ]

/-! ## Blocks -/

variable {r m : ℕ}

lemma blk_add (X Y : Op (r + m)) (I J : Qubits r) : blk (X + Y) I J = blk X I J + blk Y I J := by
  ext y y'
  rfl

lemma blk_eq_mul (X : Op (r + m)) (I J : Qubits r) :
    blk X I J = BLOCKFLAT.blockSel m I * X * (BLOCKFLAT.blockSel m J)ᴴ := by
  ext y y'
  rw [← BLOCKFLAT.blockIJ, BLOCKFLAT.blockIJ_apply]
  rfl

/-- **The diagonal part**: every block of `F D F` has norm at most `max_y |D_yy|`. -/
lemma norm_blk_walsh_diag_le (d : Qubits (r + m) → ℂ) {c : ℝ} (hc : 0 ≤ c) (hd : ∀ y, ‖d y‖ ≤ c)
    (I J : Qubits r) :
    ‖blk (COUNT.walsh (r + m) * diagonal d * COUNT.walsh (r + m)) I J‖ ≤ c := by
  refine (norm_blk_le _ I J).trans ?_
  have hF := norm_walsh_le (r + m)
  have hD : ‖(diagonal d : Op (r + m))‖ ≤ c := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hc).2 hd
  calc ‖COUNT.walsh (r + m) * diagonal d * COUNT.walsh (r + m)‖
      ≤ ‖COUNT.walsh (r + m) * diagonal d‖ * ‖COUNT.walsh (r + m)‖ := l2_opNorm_mul _ _
    _ ≤ (‖COUNT.walsh (r + m)‖ * ‖(diagonal d : Op (r + m))‖) * ‖COUNT.walsh (r + m)‖ := by
        gcongr
        exact l2_opNorm_mul _ _
    _ ≤ (1 * c) * 1 := by gcongr
    _ = c := by ring

/-- `R_I`: the `b` rows of `F` in block `I`. -/
def rowsF (I : Qubits r) : Matrix (Qubits m) (Qubits (r + m)) ℂ :=
  BLOCKFLAT.blockSel m I * COUNT.walsh (r + m)

/-- `C_J`: the `b` columns of `F` in block `J`. -/
def colsF (J : Qubits r) : Matrix (Qubits (r + m)) (Qubits m) ℂ :=
  COUNT.walsh (r + m) * (BLOCKFLAT.blockSel m J)ᴴ

/-- The `(I, J)` block of `F S_t A S_t F` is `R_I S_t A S_t C_J`. -/
lemma blk_off_eq (t : Qubits (r + m) → ℝ) (A : Op (r + m)) (I J : Qubits r) :
    blk (COUNT.walsh (r + m) * signLayer t * A * signLayer t * COUNT.walsh (r + m)) I J =
      rowsF (m := m) I * signLayer t * A * signLayer t * colsF (m := m) J := by
  rw [blk_eq_mul]
  simp only [rowsF, colsF, Matrix.mul_assoc]

lemma rowsF_mul_conjTranspose (I : Qubits r) : rowsF (m := m) I * (rowsF (m := m) I)ᴴ = 1 :=
  BLOCKFLAT.blockSel_walsh_mul_conjTranspose I

lemma colsF_conjTranspose_mul (J : Qubits r) : (colsF (m := m) J)ᴴ * colsF (m := m) J = 1 :=
  BLOCKFLAT.slab_conjTranspose_mul_self (BLOCKFLAT.walsh_unitary (r + m)) J

lemma sum_norm_sq_rowsF (I : Qubits r) (z : Qubits (r + m)) :
    ∑ y, ‖rowsF (m := m) I y z‖ ^ 2 = 2 ^ m / 2 ^ (r + m) :=
  BLOCKFLAT.sum_norm_sq_col I z

lemma sum_norm_sq_colsF (J : Qubits r) (z : Qubits (r + m)) :
    ∑ y, ‖colsF (m := m) J z y‖ ^ 2 = 2 ^ m / 2 ^ (r + m) := by
  have h : ∀ y, ‖colsF (m := m) J z y‖ ^ 2 = 1 / 2 ^ (r + m) := by
    intro y
    rw [colsF, BLOCKFLAT.mul_blockSel_conjTranspose_apply, BLOCKFLAT.walsh_apply, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_pow, norm_neg, norm_one,
      one_pow, mul_one, inv_pow, Real.sq_sqrt (by positivity), one_div]
  rw [Finset.sum_congr rfl fun y _ => h y, Finset.sum_const, Finset.card_univ, DENSITY.card_qubits,
    nsmul_eq_mul]
  push_cast
  ring

lemma norm_colsF_le (J : Qubits r) : ‖colsF (m := m) J‖ ≤ 1 := by
  rw [colsF]
  calc ‖COUNT.walsh (r + m) * (BLOCKFLAT.blockSel m J)ᴴ‖
      ≤ ‖COUNT.walsh (r + m)‖ * ‖(BLOCKFLAT.blockSel m J)ᴴ‖ := l2_opNorm_mul _ _
    _ ≤ 1 * 1 := by
        gcongr
        · exact norm_walsh_le _
        · exact BLOCKFLAT.norm_blockSel_conjTranspose_le J
    _ = 1 := one_mul 1

/-! ## The off-diagonal sum -/

section OffDiag

variable {k l ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `R S_t A S_{t'} C = ∑_{z, z'} t_z t'_{z'} A_{zz'} r_z c_{z'}ᵀ`. -/
lemma mul_diag_mul_diag_mul_eq_sum (R : Matrix k ι ℂ) (A : Matrix ι ι ℂ) (C : Matrix ι l ℂ)
    (t t' : ι → ℝ) :
    R * diagonal (fun z => (t z : ℂ)) * A * diagonal (fun z => (t' z : ℂ)) * C =
      ∑ z, ∑ z', (t z * t' z') • (A z z' • vecMulVec (R.col z) (C.row z')) := by
  ext y y'
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, Matrix.col_apply, Matrix.row_apply, smul_eq_mul, Complex.real_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ => ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  push_cast
  ring

/-- **The form of Fact 3**: if `A` has zero diagonal, then
`R S_t A S_{t'} C = ∑_{z≠z'} t_z t'_{z'} A_{zz'} r_z c_{z'}ᵀ`. -/
lemma mul_diag_mul_diag_mul_eq_offDiag (R : Matrix k ι ℂ) (A : Matrix ι ι ℂ) (C : Matrix ι l ℂ)
    (hA : ∀ z, A z z = 0) (t t' : ι → ℝ) :
    R * diagonal (fun z => (t z : ℂ)) * A * diagonal (fun z => (t' z : ℂ)) * C =
      ∑ q ∈ Finset.univ.offDiag, (t q.1 * t' q.2) • (A q.1 q.2 • vecMulVec (R.col q.1) (C.row q.2)) := by
  rw [mul_diag_mul_diag_mul_eq_sum]
  symm
  rw [Finset.sum_subset (Finset.subset_univ (Finset.univ.offDiag : Finset (ι × ι))) ?_,
    Fintype.sum_prod_type]
  intro q _ hq
  have e : q.1 = q.2 := by
    by_contra hne
    exact hq (Finset.mem_offDiag.2 ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩)
  rw [show A q.1 q.2 = 0 by rw [e]; exact hA q.2, zero_smul, smul_zero]

end OffDiag

/-! ## Norms of `K` and `A` -/

lemma norm_kMat_le {σ : Qubits n → ℝ} (hσ : ∀ x, |σ x| ≤ 1) (H : Op n) : ‖kMat σ H‖ ≤ ‖H‖ := by
  have hF := norm_walsh_le n
  have hS := norm_signLayer_le hσ
  unfold kMat
  calc ‖COUNT.walsh n * signLayer σ * (COUNT.walsh n * H * COUNT.walsh n) * signLayer σ *
        COUNT.walsh n‖
      ≤ ‖COUNT.walsh n‖ * ‖signLayer σ‖ * (‖COUNT.walsh n‖ * ‖H‖ * ‖COUNT.walsh n‖) *
          ‖signLayer σ‖ * ‖COUNT.walsh n‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        refine (norm_mul_le _ _).trans ?_
        gcongr
        refine (norm_mul_le _ _).trans ?_
        gcongr
        · exact norm_mul_le _ _
        · exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * 1 * (1 * ‖H‖ * 1) * 1 * 1 := by gcongr
    _ = ‖H‖ := by ring

lemma offK_diag (σ : Qubits n → ℝ) (H : Op n) (z : Qubits n) : offK σ H z z = 0 := by
  simp [offK]

lemma norm_offK_le {σ : Qubits n → ℝ} (hσ : ∀ x, |σ x| ≤ 1) (H : Op n) :
    ‖offK σ H‖ ≤ 2 * ‖H‖ := by
  have hK := norm_kMat_le hσ H
  have hD : ‖(diagonal fun y => kMat σ H y y : Op n)‖ ≤ ‖H‖ := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun y =>
      (norm_entry_le _ y y).trans hK
  calc ‖offK σ H‖ ≤ ‖kMat σ H‖ + ‖(diagonal fun y => kMat σ H y y : Op n)‖ := norm_sub_le _ _
    _ ≤ ‖H‖ + ‖H‖ := add_le_add hK hD
    _ = 2 * ‖H‖ := by ring

lemma sum_norm_sq_offK_row_le {σ : Qubits n → ℝ} (hσ : ∀ x, |σ x| ≤ 1) (H : Op n)
    (z : Qubits n) : ∑ z', ‖offK σ H z z'‖ ^ 2 ≤ ‖H‖ ^ 2 := by
  have h1 : ∀ z', ‖offK σ H z z'‖ ^ 2 ≤ ‖kMat σ H z z'‖ ^ 2 := by
    intro z'
    by_cases hz : z = z'
    · rw [hz, offK_diag, norm_zero, zero_pow two_ne_zero]
      positivity
    · simp [offK, diagonal_apply_ne _ hz]
  calc ∑ z', ‖offK σ H z z'‖ ^ 2 ≤ ∑ z', ‖kMat σ H z z'‖ ^ 2 := Finset.sum_le_sum fun z' _ => h1 z'
    _ ≤ ‖kMat σ H‖ ^ 2 := sum_norm_sq_row_le _ z
    _ ≤ ‖H‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_kMat_le hσ H) 2

end

end QAlgLib.LIUQDRIFT
