import QCertBench.ODETAYLORLS.Lemma2
import QCertBench.ADIABATIC.Band

/-!
# ODETAYLORLS: Lemma 3, `‖C_{m,k,p}(A)⁻¹‖ ≤ 3κ_V√k(m+p)`

BCOW17's proof (p. 7): `C(A) = Ṽ C(D) Ṽ⁻¹` with `Ṽ = Σ_j |j⟩⟨j| ⊗ V` (Eq. (57)), so
`‖C(A)⁻¹‖ ≤ ‖Ṽ‖‖C(D)⁻¹‖‖Ṽ⁻¹‖` (Eq. (58)), and `‖Ṽ‖ = ‖V‖`. `C(D)` is the block-diagonal matrix with
the blocks `C(λ_a)` on the eigencomponents (Eq. (61)), and Lemma 2's column bound gives
`‖C(D)⁻¹‖² ≤ 1.04eI_0(2)(d+1)(m+p) ≤ (6/5)·1.04eI_0(2)k(m+p)² ≤ 9k(m+p)²` (Eqs. (60)–(63)).

* `cBlock_conj`, `cMat_conj`: `C(VMW) = Ṽ C(M) W̃` when `VW = 1` (Eq. (57)).
* `cMat_diagonal`, `cMat_inv_eq`: `C(diag λ)` is block diagonal, and
  `C(A)⁻¹ = Ṽ (⊕_a C(λ_a)⁻¹) Ṽ⁻¹` for `A = V diag(λ) V⁻¹`.
* `norm_vt_le`, `norm_blockDiagonal_le`, `norm_le_of_frob`: `‖Ṽ‖ ≤ ‖V‖`, the norm of a block-diagonal
  matrix is at most the largest norm of its blocks, and the spectral norm is at most the Frobenius norm.
* `norm_cScalar_inv_le`: `‖C(λ)⁻¹‖ ≤ 3√k(m+p)`. The source bounds `‖C(D)⁻¹|ψ⟩‖²` by the triangle
  inequality over the blocks `|l⟩|ψ_l⟩` and Lemma 2 for each (Eq. (60)); here the Frobenius norm of each
  `C(λ_a)⁻¹`, a sum of `d + 1` squared column norms, each bounded by Lemma 2, gives the same constant.
-/

namespace QCertBench.ODETAYLORLS

open Matrix Finset
open scoped Matrix.Norms.L2Operator Nat Kronecker

noncomputable section

/-! ## Norms of matrices acting slice by slice -/

section Slices

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A matrix on `ι × κ` acting on each slice `v(i, ·)` by `F i` has norm at most `c ≥ ‖F i‖`. -/
lemma norm_le_of_fst (M : Matrix (ι × κ) (ι × κ) ℂ) (F : ι → Matrix κ κ ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ i, ‖F i‖ ≤ c) (hM : ∀ v i a, (M *ᵥ v) (i, a) = (F i *ᵥ fun a' => v (i, a')) a) :
    ‖M‖ ≤ c := by
  refine ADIABATIC.norm_le_of_forall_apply hc fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (Matrix.l2_opNorm_mulVec (F i) (WithLp.toLp 2 fun a' => v.ofLp (i, a'))).trans
      (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    simp_rw [Matrix.ofLp_toEuclideanCLM, hM]
    simpa using h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- A matrix on `ι × κ` acting on each slice `v(·, a)` by `F a` has norm at most `c ≥ ‖F a‖`. -/
lemma norm_le_of_snd (M : Matrix (ι × κ) (ι × κ) ℂ) (F : κ → Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ a, ‖F a‖ ≤ c) (hM : ∀ v i a, (M *ᵥ v) (i, a) = (F a *ᵥ fun i' => v (i', a)) i) :
    ‖M‖ ≤ c := by
  refine ADIABATIC.norm_le_of_forall_apply hc fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right,
      Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h := (Matrix.l2_opNorm_mulVec (F a) (WithLp.toLp 2 fun i' => v.ofLp (i', a))).trans
      (mul_le_mul_of_nonneg_right (hF a) (norm_nonneg _))
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
    simp_rw [Matrix.ofLp_toEuclideanCLM, hM]
    simpa using h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-- The spectral norm is at most the Frobenius norm. -/
lemma norm_le_of_frob (G : Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∑ i, ∑ j, ‖G i j‖ ^ 2 ≤ c ^ 2) : ‖G‖ ≤ c := by
  refine ADIABATIC.norm_le_of_forall_apply hc fun v => ?_
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) G v‖ ^ 2 ≤ (c * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Matrix.ofLp_toEuclideanCLM]
    calc ∑ i, ‖(G *ᵥ v.ofLp) i‖ ^ 2 ≤ ∑ i, (∑ j, ‖G i j‖ ^ 2) * ∑ j, ‖v.ofLp j‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 : ‖(G *ᵥ v.ofLp) i‖ ≤ ∑ j, ‖G i j‖ * ‖v.ofLp j‖ := by
            show ‖∑ j, G i j * v.ofLp j‖ ≤ _
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      _ = (∑ i, ∑ j, ‖G i j‖ ^ 2) * ∑ j, ‖v.ofLp j‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ c ^ 2 * ∑ j, ‖v.ofLp j‖ ^ 2 := by gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

omit [DecidableEq ι] in
lemma blockDiagonal_mulVec (G : κ → Matrix ι ι ℂ) (v : ι × κ → ℂ) (i : ι) (a : κ) :
    (blockDiagonal G *ᵥ v) (i, a) = (G a *ᵥ fun i' => v (i', a)) i := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

/-- A block-diagonal matrix has norm at most the largest norm of its blocks. -/
lemma norm_blockDiagonal_le (G : κ → Matrix ι ι ℂ) {c : ℝ} (hc : 0 ≤ c) (hG : ∀ a, ‖G a‖ ≤ c) :
    ‖blockDiagonal G‖ ≤ c :=
  norm_le_of_snd _ G hc hG (blockDiagonal_mulVec G)

end Slices

/-! ## `C(A) = Ṽ C(D) Ṽ⁻¹` (Eq. (57)) -/

variable {N : ℕ}

/-- **`Ṽ = Σ_j |j⟩⟨j| ⊗ V`** (Eq. (57)). -/
def vt (D : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin D × Fin N) (Fin D × Fin N) ℂ :=
  (1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ V

lemma vt_mul (D : ℕ) (V W : Matrix (Fin N) (Fin N) ℂ) : vt D V * vt D W = vt D (V * W) := by
  rw [vt, vt, vt, ← mul_kronecker_mul, Matrix.one_mul]

lemma vt_one (D : ℕ) : vt D (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := one_kronecker_one

lemma vt_mulVec (D : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) (v : Fin D × Fin N → ℂ) (i : Fin D)
    (a : Fin N) : (vt D V *ᵥ v) (i, a) = (V *ᵥ fun a' => v (i, a')) a := by
  simp [vt, mulVec, dotProduct, Fintype.sum_prod_type_right, one_apply]

/-- `‖Ṽ‖ ≤ ‖V‖`. -/
lemma norm_vt_le (D : ℕ) (V : Matrix (Fin N) (Fin N) ℂ) : ‖vt D V‖ ≤ ‖V‖ :=
  norm_le_of_fst _ (fun _ => V) (norm_nonneg _) (fun _ => le_rfl) (vt_mulVec D V)

/-- The blocks of `C(VMW)` are `V ⟨l|C(M)|l'⟩ W` when `VW = 1`. -/
lemma cBlock_conj (m k p : ℕ) (M V W : Matrix (Fin N) (Fin N) ℂ) (hVW : V * W = 1) (l l' : ℕ) :
    cBlock m k p (V * M * W) l l' = V * cBlock m k p M l l' * W := by
  simp only [cBlock, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul,
    Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.smul_mul, hVW]

/-- **`C(VMW) = Ṽ C(M) W̃`** when `VW = 1` (Eq. (57)). -/
lemma cMat_conj (m k p : ℕ) (M V W : Matrix (Fin N) (Fin N) ℂ) (hVW : V * W = 1) :
    cMat m k p (V * M * W) = vt _ V * cMat m k p M * vt _ W := by
  ext ⟨l, a⟩ ⟨l', a'⟩
  simp only [cMat, of_apply, cBlock_conj m k p M V W hVW, vt, Matrix.mul_apply,
    Fintype.sum_prod_type, kronecker_apply, one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, mul_ite, mul_zero, ↓reduceIte]

lemma mat_ite_apply {n : Type*} (P : Prop) [Decidable P] (A B : Matrix n n ℂ) (i j : n) :
    (if P then A else B) i j = if P then A i j else B i j := by
  split_ifs <;> rfl

/-- **`C(diag λ)` is block diagonal**, with the block `C(λ_a)` on the eigencomponent `a` (Eq. (61)). -/
lemma cMat_diagonal (m k p : ℕ) (lam : Fin N → ℂ) :
    cMat m k p (diagonal lam) = blockDiagonal fun a => cScalar m k p (lam a) := by
  ext ⟨l, a⟩ ⟨l', a'⟩
  rw [blockDiagonal_apply]
  by_cases h : a = a'
  · subst h
    simp only [cMat, cScalar, of_apply, cBlock, Matrix.sub_apply, Matrix.sum_apply, mat_ite_apply,
      Matrix.zero_apply, Matrix.one_apply_eq, Matrix.smul_apply, diagonal_apply_eq, ↓reduceIte]
    rfl
  · simp only [cMat, of_apply, cBlock, Matrix.sub_apply, Matrix.sum_apply, mat_ite_apply,
      Matrix.zero_apply, Matrix.one_apply_ne h, Matrix.smul_apply, diagonal_apply_ne _ h, smul_zero,
      ite_self, Finset.sum_const_zero, sub_zero, h, ↓reduceIte]

lemma cScalar_mul_inv (m k p : ℕ) (z : ℂ) : cScalar m k p z * (cScalar m k p z)⁻¹ = 1 := by
  apply Matrix.mul_nonsing_inv
  rw [cScalar_eq, Matrix.det_reindex_self]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (nonsingular 1 m k p (M1 z))

/-- **`C(D)⁻¹`** for `D = diag(λ)`: the block `C(λ_a)⁻¹` on each eigencomponent `a`. -/
def gBlk (m k p : ℕ) (lam : Fin N → ℂ) :
    Matrix (Fin (dim m k p) × Fin N) (Fin (dim m k p) × Fin N) ℂ :=
  blockDiagonal fun a => (cScalar m k p (lam a))⁻¹

/-- **`C(A)⁻¹ = Ṽ C(D)⁻¹ Ṽ⁻¹`** for `A = V diag(λ) V⁻¹` (Eq. (58)). -/
theorem cMat_inv_eq (m k p : ℕ) {A V : Matrix (Fin N) (Fin N) ℂ} {lam : Fin N → ℂ} (hV : IsUnit V)
    (hA : A = V * diagonal lam * V⁻¹) :
    (cMat m k p A)⁻¹ = vt _ V * gBlk m k p lam * vt _ V⁻¹ := by
  subst hA
  have hd := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have h1 : vt (dim m k p) V⁻¹ * vt (dim m k p) V = 1 := by
    rw [vt_mul, Matrix.nonsing_inv_mul V hd, vt_one]
  have h2 : vt (dim m k p) V * vt (dim m k p) V⁻¹ = 1 := by
    rw [vt_mul, Matrix.mul_nonsing_inv V hd, vt_one]
  have h3 : (blockDiagonal fun a => cScalar m k p (lam a)) * gBlk m k p lam = 1 := by
    rw [gBlk, ← blockDiagonal_mul]
    have : (fun a => cScalar m k p (lam a) * (cScalar m k p (lam a))⁻¹) = 1 :=
      funext fun a => cScalar_mul_inv m k p (lam a)
    rw [this, blockDiagonal_one]
  apply Matrix.inv_eq_right_inv
  rw [cMat_conj m k p _ V V⁻¹ (Matrix.mul_nonsing_inv V hd), cMat_diagonal]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (vt _ V⁻¹), h1, Matrix.one_mul, ← Matrix.mul_assoc (blockDiagonal _), h3,
    Matrix.one_mul, h2]

/-! ## The bound -/

/-- Lemma 2's column bound, squared. -/
lemma col_inv_sq_le {z : ℂ} {m k p : ℕ} (hz1 : ‖z‖ ≤ 1) (hz : z.re ≤ 0) (hm : 0 < m) (hk : 5 ≤ k)
    (hp : 0 < p) (hfac : 2 * m ≤ (k + 1)!) (l : Fin (dim m k p)) :
    ∑ n, ‖(cScalar m k p z)⁻¹ n l‖ ^ 2 ≤ 1.04 * Real.exp 1 * I0two * (m + p) := by
  have hX : ∀ n' : Fin (dim m k p), (cScalar m k p z)⁻¹ n' l = X m k p z l n' := fun n' => by
    simp [cScalar_inv_apply, X, bv]
  have h := col_sq_le l hz1 hz hm hk hfac hp
  rw [← Fin.sum_univ_eq_sum_range (fun n => ‖X m k p z l n‖ ^ 2)] at h
  simpa only [hX] using h

/-- `(d+1) · 1.04eI_0(2)(m+p) ≤ (6/5)k(m+p) · 1.04eI_0(2)(m+p) ≤ 9k(m+p)²` (Eq. (62)). -/
lemma frob_bound {m k p : ℕ} (hm : 0 < m) (hk : 5 ≤ k) (hp : 0 < p) :
    (dim m k p : ℝ) * (1.04 * Real.exp 1 * I0two * (m + p)) ≤ (3 * √(k : ℝ) * (m + p)) ^ 2 := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hd : (dim m k p : ℝ) ≤ 1.2 * k * (m + p) := by
    rw [dim]; push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 hk') (by linarith : (0 : ℝ) ≤ m),
      mul_nonneg (sub_nonneg.2 hk') (by linarith : (0 : ℝ) ≤ p)]
  have he := Real.exp_one_lt_d9
  have hI := I0two_lt
  have hI0 := two_le_I0two
  have hc0 : 0 ≤ 1.04 * Real.exp 1 * I0two := by positivity
  have hc : 1.04 * Real.exp 1 * I0two ≤ 7.5 := by nlinarith [Real.exp_pos 1]
  have hsq : (3 * √(k : ℝ) * (m + p)) ^ 2 = 9 * k * (m + p) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring
  rw [hsq]
  calc (dim m k p : ℝ) * (1.04 * Real.exp 1 * I0two * (m + p)) =
        (dim m k p : ℝ) * (1.04 * Real.exp 1 * I0two) * (m + p) := by ring
    _ ≤ (1.2 * k * (m + p)) * 7.5 * (m + p) := by gcongr
    _ = 9 * k * (m + p) ^ 2 := by ring

/-- **`‖C(λ)⁻¹‖ ≤ 3√k(m+p)`** (Eq. (63), per eigencomponent). -/
lemma norm_cScalar_inv_le {z : ℂ} {m k p : ℕ} (hz1 : ‖z‖ ≤ 1) (hz : z.re ≤ 0) (hm : 0 < m)
    (hk : 5 ≤ k) (hp : 0 < p) (hfac : 2 * m ≤ (k + 1)!) :
    ‖(cScalar m k p z)⁻¹‖ ≤ 3 * √(k : ℝ) * (m + p) := by
  refine norm_le_of_frob _ (by positivity) ?_
  rw [Finset.sum_comm]
  calc ∑ j, ∑ i, ‖(cScalar m k p z)⁻¹ i j‖ ^ 2 ≤
        ∑ _j : Fin (dim m k p), 1.04 * Real.exp 1 * I0two * (m + p) :=
        Finset.sum_le_sum fun j _ => col_inv_sq_le hz1 hz hm hk hp hfac j
    _ = (dim m k p : ℝ) * (1.04 * Real.exp 1 * I0two * (m + p)) := by simp
    _ ≤ _ := frob_bound hm hk hp

/-- **Lemma 3** (BCOW17 p. 7). -/
theorem lemma3 : Lemma3 := by
  intro N A V lam m k p hV hA hlam1 hlam hm hk hp hfac
  rw [cMat_inv_eq m k p hV hA]
  have hB : ‖gBlk m k p lam‖ ≤ 3 * √(k : ℝ) * (m + p) :=
    norm_blockDiagonal_le _ (by positivity) fun a =>
      norm_cScalar_inv_le (hlam1 a) (hlam a) hm hk hp hfac
  calc ‖vt _ V * gBlk m k p lam * vt _ V⁻¹‖ ≤ ‖vt _ V‖ * ‖gBlk m k p lam‖ * ‖vt _ V⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖V‖ * (3 * √(k : ℝ) * (m + p)) * ‖V⁻¹‖ :=
        mul_le_mul (mul_le_mul (norm_vt_le _ _) hB (norm_nonneg _) (norm_nonneg _))
          (norm_vt_le _ _) (norm_nonneg _) (by positivity)
    _ = 3 * (‖V‖ * ‖V⁻¹‖) * √(k : ℝ) * (m + p) := by ring

end

end QCertBench.ODETAYLORLS
