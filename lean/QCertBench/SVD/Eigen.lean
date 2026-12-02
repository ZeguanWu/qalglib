import QCertBench.SVD.Basic

/-!
# SVD: the `σ_j²` are the eigenvalues of `A†A`

The proof of the claim `Eigenvalues` of `QCertBench.SVD.Statement` (the block's second sentence),
a local derivation for every decomposition:
* `sum_smul_outer_eq`: `∑_j c_j |v_j⟩⟨w_j| = V diag(c) W*`, with `V`, `W` the matrices whose
  columns are the `v_j` and the `w_j` (`colMat`); `{v_j}` orthonormal means `V*V = 1`;
* `charpoly_gram`: so `A*A = W diag(σ²) W*`, and `charpoly_mul_comm'` gives the characteristic
  polynomial `X^{n−k} ∏_j (X − σ_j²)` of `A*A`;
* comparing roots with `IsHermitian.charpoly_eq` gives the eigenvalues, and Mathlib's
  `LinearMap.singularValues_fin` gives the singular values as their square roots
  (`map_singularValues`, as in TRACEDIST's `traceNorm_eq_sum_singularValues`);
* NC's form `A = U diag(d) V` is the block's form with `v_j` the columns of `U` and `w_j` the
  conjugated rows of `V`.
-/

namespace QCertBench.SVD

open Matrix Polynomial
open scoped InnerProductSpace ComplexOrder

noncomputable section

section ColMat

variable {n κ : Type*} [Fintype n] [Fintype κ]

/-- The `n × κ` matrix whose column `j` is `w_j`. -/
def colMat (w : κ → EuclideanSpace ℂ n) : Matrix n κ ℂ :=
  Matrix.of fun x j => w j x

omit [Fintype n] in
/-- `∑_j c_j |v_j⟩⟨w_j| = V diag(c) W*`. -/
lemma sum_smul_outer_eq {m : Type*} [DecidableEq κ] (c : κ → ℂ) (v : κ → EuclideanSpace ℂ m)
    (w : κ → EuclideanSpace ℂ n) :
    ∑ j, c j • outer (v j) (w j) = colMat v * diagonal c * (colMat w)ᴴ := by
  ext x y
  rw [mul_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, outer, of_apply, mul_diagonal, colMat,
    conjTranspose_apply]
  ring

omit [Fintype κ] in
/-- `{w_j}` orthonormal means `W*W = 1`. -/
lemma colMat_conjTranspose_mul_self [DecidableEq κ] {w : κ → EuclideanSpace ℂ n}
    (hw : Orthonormal ℂ w) : (colMat w)ᴴ * colMat w = 1 := by
  ext i j
  rw [mul_apply, one_apply, ← orthonormal_iff_ite.mp hw i j,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [colMat, conjTranspose_apply, of_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

end ColMat

section Roots

/-- The roots of `∏_i (X − a_i)` are the `a_i`, with multiplicity. -/
lemma roots_prod_X_sub_C_univ {ι : Type*} [Fintype ι] (a : ι → ℂ) :
    (∏ i, (X - C (a i))).roots = Finset.univ.val.map a := by
  rw [Finset.prod_eq_multiset_prod]
  have h : Finset.univ.val.map (fun i => X - C (a i)) =
      (Finset.univ.val.map a).map (fun x => X - C x) := by
    rw [Multiset.map_map]
    rfl
  rw [h, roots_multiset_prod_X_sub_C]

end Roots

section Gram

variable {m n κ : Type*} [Fintype m] [Fintype n] [Fintype κ] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
/-- **The characteristic polynomial of `A*A`** for `A = ∑_j σ_j |v_j⟩⟨w_j|` with `{v_j}` and
`{w_j}` orthonormal: `X^{n−k} ∏_j (X − σ_j²)`, `k = |κ|`. -/
lemma charpoly_gram [DecidableEq κ] (A : Matrix m n ℂ) (σ : κ → ℝ)
    (v : κ → EuclideanSpace ℂ m) (w : κ → EuclideanSpace ℂ n) (hv : Orthonormal ℂ v)
    (hw : Orthonormal ℂ w) (hA : A = ∑ j, (σ j : ℂ) • outer (v j) (w j)) :
    (Aᴴ * A).charpoly =
      X ^ (Fintype.card n - Fintype.card κ) * ∏ j, (X - C (((σ j ^ 2 : ℝ)) : ℂ)) := by
  have hD : (diagonal fun j => (σ j : ℂ))ᴴ = diagonal fun j => (σ j : ℂ) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext j
    simp
  have hDD : ((diagonal fun j => (σ j : ℂ)) * diagonal fun j => (σ j : ℂ)) =
      diagonal fun j => (((σ j ^ 2 : ℝ)) : ℂ) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext j
    push_cast
    ring
  have hG : Aᴴ * A = colMat w * (diagonal fun j => (((σ j ^ 2 : ℝ)) : ℂ)) * (colMat w)ᴴ := by
    rw [hA, sum_smul_outer_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hD, ← hDD]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (colMat v)ᴴ (colMat v), colMat_conjTranspose_mul_self hv,
      Matrix.one_mul]
  have hcomm := charpoly_mul_comm'
    (colMat w * (diagonal fun j => (((σ j ^ 2 : ℝ)) : ℂ))) (colMat w)ᴴ
  rw [← Matrix.mul_assoc (colMat w)ᴴ (colMat w), colMat_conjTranspose_mul_self hw,
    Matrix.one_mul, charpoly_diagonal, ← hG] at hcomm
  have hk : Fintype.card κ ≤ Fintype.card n := by
    simpa [finrank_euclideanSpace] using hw.linearIndependent.fintype_card_le_finrank
  have hpow : (X : ℂ[X]) ^ Fintype.card n =
      X ^ Fintype.card κ * X ^ (Fintype.card n - Fintype.card κ) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hpow, mul_assoc] at hcomm
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hcomm

omit [DecidableEq m] in
/-- The eigenvalues of `A*A` are the `σ_j²` and `n − k` zeros. -/
lemma map_eigVal_eq (A : Matrix m n ℂ) (σ : κ → ℝ)
    (v : κ → EuclideanSpace ℂ m) (w : κ → EuclideanSpace ℂ n) (hv : Orthonormal ℂ v)
    (hw : Orthonormal ℂ w) (hA : A = ∑ j, (σ j : ℂ) • outer (v j) (w j)) :
    Finset.univ.val.map (eigVal A) =
      Finset.univ.val.map (fun j => σ j ^ 2) +
        Multiset.replicate (Fintype.card n - Fintype.card κ) 0 := by
  classical
  have h := charpoly_gram A σ v w hv hw hA
  rw [(isHermitian_conjTranspose_mul_self A).charpoly_eq] at h
  have hr := congr_arg Polynomial.roots h
  rw [roots_prod_X_sub_C_univ, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun j _ => X_sub_C_ne_zero _)), roots_X_pow,
    roots_prod_X_sub_C_univ, Multiset.nsmul_singleton] at hr
  apply Multiset.map_injective Complex.ofReal_injective
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_replicate,
    Complex.ofReal_zero, add_comm]
  exact hr

/-- Two equal symmetric maps have the same eigenvalues. -/
lemma eigenvalues_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {S T : E →ₗ[ℂ] E} (hST : S = T) (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) {k : ℕ} (hk : Module.finrank ℂ E = k) :
    hS.eigenvalues hk = hT.eigenvalues hk := by
  subst hST
  rfl

/-- The first `n` singular values of `A` are the square roots of the eigenvalues of `A*A`, with
multiplicity (Mathlib's definition, reindexed). -/
lemma map_singularValues (A : Matrix m n ℂ) :
    Finset.univ.val.map (fun i : Fin (Fintype.card n) => (toEuclideanLin A).singularValues i) =
      Finset.univ.val.map (fun j => √(eigVal A j)) := by
  set T := toEuclideanLin A
  simp_rw [T.singularValues_fin finrank_euclideanSpace]
  have he : ∀ j, eigVal A j = (isHermitian_conjTranspose_mul_self A).eigenvalues₀
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j) := fun j => rfl
  simp_rw [he]
  rw [← Multiset.map_univ_val_equiv
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm, Multiset.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, IsHermitian.eigenvalues₀]
  rw [eigenvalues_congr (TRACEDIST.toEuclideanLin_conjTranspose_mul_self A).symm]

/-- **The block's form**: for every decomposition `A = ∑_j σ_j |v_j⟩⟨w_j|` with `σ_j ≥ 0` and
orthonormal families, the eigenvalues of `A*A` are the `σ_j²` with `n − k` zeros, and the
singular values of `A` are the `σ_j` with `n − k` zeros. -/
theorem eigenvalues_of_outer (A : Matrix m n ℂ) (σ : κ → ℝ)
    (v : κ → EuclideanSpace ℂ m) (w : κ → EuclideanSpace ℂ n) (hσ : ∀ j, 0 ≤ σ j)
    (hv : Orthonormal ℂ v) (hw : Orthonormal ℂ w) (hA : A = ∑ j, (σ j : ℂ) • outer (v j) (w j)) :
    Finset.univ.val.map (isHermitian_conjTranspose_mul_self A).eigenvalues =
        Finset.univ.val.map (fun j => σ j ^ 2) +
          Multiset.replicate (Fintype.card n - Fintype.card κ) 0 ∧
      Finset.univ.val.map (fun i : Fin (Fintype.card n) => (toEuclideanLin A).singularValues i) =
        Finset.univ.val.map σ + Multiset.replicate (Fintype.card n - Fintype.card κ) 0 := by
  have h := map_eigVal_eq A σ v w hv hw hA
  refine ⟨h, ?_⟩
  have hs : Finset.univ.val.map (fun j => √(eigVal A j)) =
      (Finset.univ.val.map (eigVal A)).map Real.sqrt := by
    rw [Multiset.map_map]
    rfl
  rw [map_singularValues, hs, h, Multiset.map_add, Multiset.map_map, Multiset.map_replicate,
    Real.sqrt_zero]
  congr 2
  funext j
  exact Real.sqrt_sq (hσ j)

end Gram

section Square

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **NC's form**: for every `A = U diag(d) V` with `U`, `V` unitary and `d ≥ 0`, the eigenvalues
of `A*A` are the `d_j²` and the singular values of `A` are the `d_j`. The columns `v_j` of `U`
and the conjugated rows `w_j` of `V` are orthonormal, and `A = ∑_j d_j |v_j⟩⟨w_j|`. -/
theorem eigenvalues_of_matrixForm (A U V : Matrix ι ι ℂ) (d : ι → ℝ) (hU : U ∈ unitaryGroup ι ℂ)
    (hV : V ∈ unitaryGroup ι ℂ) (hd : ∀ j, 0 ≤ d j)
    (hA : A = U * diagonal (fun j => (d j : ℂ)) * V) :
    Finset.univ.val.map (isHermitian_conjTranspose_mul_self A).eigenvalues =
        Finset.univ.val.map (fun j => d j ^ 2) ∧
      Finset.univ.val.map (fun i : Fin (Fintype.card ι) => (toEuclideanLin A).singularValues i) =
        Finset.univ.val.map d := by
  let v : ι → EuclideanSpace ℂ ι := fun j => WithLp.toLp 2 fun x => U x j
  let w : ι → EuclideanSpace ℂ ι := fun j => WithLp.toLp 2 fun y => star (V j y)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congr_fun (congr_fun (mem_unitaryGroup_iff'.1 hU) i) j
    rw [mul_apply, one_apply] at h
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [v, dotProduct, Pi.star_apply, star_apply]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congr_fun (congr_fun (mem_unitaryGroup_iff.1 hV) i) j
    rw [mul_apply, one_apply] at h
    rw [← h, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [w, dotProduct, Pi.star_apply, star_apply, star_star]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hsum : A = ∑ j, (d j : ℂ) • outer (v j) (w j) := by
    rw [hA]
    ext x y
    rw [mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, outer, of_apply, mul_diagonal, v, w, star_star]
    ring
  have h := eigenvalues_of_outer A d v w hd hv hw hsum
  simpa using h

end Square

/-- **The claim `Eigenvalues`** (the block's second sentence). -/
theorem eigenvalues_claim : Eigenvalues :=
  ⟨fun _ _ _ _ _ _ _ _ A σ v w hσ hv hw hA => eigenvalues_of_outer A σ v w hσ hv hw hA,
    fun _ _ _ A U V d hU hV hd hA => eigenvalues_of_matrixForm A U V d hU hV hd hA⟩

end

end QCertBench.SVD
