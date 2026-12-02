import QCertBench.SVD.Statement
import QCertBench.TRACEDIST.Basic

/-!
# SVD: the construction

Lemmas about `outer` that later items can reuse, and the proofs of the claims `OuterProduct` and
`MatrixForm` of `QCertBench.SVD.Statement`:
* `toEuclideanLin_outer`: `|v⟩⟨w| x = ⟨w, x⟩ v`; `outer_mul_outer`, `conjTranspose_outer`,
  `sum_outer_self` (`∑_i |e_i⟩⟨e_i| = 1` for an orthonormal basis);
* the core computation of dW Appendix A.5 and of NC's proof of Theorem 2.3: for the orthonormal
  eigenbasis `{b_i}` of `A*A` with eigenvalues `μ_i ≥ 0`, `⟨Ab_i, Ab_j⟩ = μ_i δ_ij`, so the
  vectors `u_i = Ab_i/√μ_i` with `μ_i ≠ 0` are orthonormal and `Ab_i = 0` when `μ_i = 0`;
* `exists_outer_pos`: dW's derivation, `A = ∑_{μ_i ≠ 0} √μ_i |u_i⟩⟨b_i|`, for every `m × n`
  matrix, with the terms `σ_i = 0` dropped (issue SVD-2);
* `exists_polar`: NC Theorem 2.3, the left polar decomposition `A = S√(A†A)` with `S` unitary,
  by NC's construction (Gram–Schmidt extension of `{u_i}`);
* `matrixForm_claim`: NC Corollary 2.4, from `exists_polar` and the spectral theorem.
-/

namespace QCertBench.SVD

open Matrix
open scoped InnerProductSpace ComplexOrder

noncomputable section

section Outer

variable {m n o : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [Fintype m] in
/-- The vector of `toEuclideanLin M x` is `M *ᵥ x`. -/
lemma ofLp_toEuclideanLin (M : Matrix m n ℂ) (x : EuclideanSpace ℂ n) :
    (toEuclideanLin M x).ofLp = M *ᵥ x.ofLp :=
  rfl

omit [Fintype m] [DecidableEq n] in
/-- `|v⟩⟨w| x = ⟨w, x⟩ v`. -/
lemma outer_mulVec (v : EuclideanSpace ℂ m) (w : EuclideanSpace ℂ n) (x : n → ℂ) :
    outer v w *ᵥ x = (x ⬝ᵥ star w.ofLp) • v.ofLp := by
  ext i
  simp only [outer, mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [Fintype m] in
/-- `|v⟩⟨w| x = ⟨w, x⟩ v`, on Euclidean space. -/
lemma toEuclideanLin_outer (v : EuclideanSpace ℂ m) (w x : EuclideanSpace ℂ n) :
    toEuclideanLin (outer v w) x = ⟪w, x⟫_ℂ • v := by
  apply WithLp.ofLp_injective
  rw [ofLp_toEuclideanLin, outer_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_smul]

omit [Fintype m] in
/-- `(∑_j c_j |v_j⟩⟨w_j|) x = ∑_j c_j ⟨w_j, x⟩ v_j`. -/
lemma toEuclideanLin_sum_outer {κ : Type*} [Fintype κ] (c : κ → ℂ)
    (v : κ → EuclideanSpace ℂ m) (w : κ → EuclideanSpace ℂ n) (x : EuclideanSpace ℂ n) :
    toEuclideanLin (∑ j, c j • outer (v j) (w j)) x = ∑ j, (c j * ⟪w j, x⟫_ℂ) • v j := by
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, toEuclideanLin_outer,
    smul_smul]

omit [Fintype m] [Fintype n] [DecidableEq n] in
/-- `(|v⟩⟨w|)† = |w⟩⟨v|`. -/
lemma conjTranspose_outer (v : EuclideanSpace ℂ m) (w : EuclideanSpace ℂ n) :
    (outer v w)ᴴ = outer w v := by
  ext x y
  simp [outer, mul_comm]

omit [Fintype m] [DecidableEq n] in
/-- `|v⟩⟨w| |w'⟩⟨u| = ⟨w, w'⟩ |v⟩⟨u|`. -/
lemma outer_mul_outer [Fintype o] (v : EuclideanSpace ℂ m) (w w' : EuclideanSpace ℂ n)
    (u : EuclideanSpace ℂ o) : outer v w * outer w' u = ⟪w, w'⟫_ℂ • outer v u := by
  ext x z
  simp only [outer, mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

omit [Fintype m] in
/-- `(MN) x = M (N x)`. -/
lemma toEuclideanLin_mul_apply [Fintype o] [DecidableEq o] (M : Matrix m n ℂ) (N : Matrix n o ℂ)
    (x : EuclideanSpace ℂ o) : toEuclideanLin (M * N) x = toEuclideanLin M (toEuclideanLin N x) :=
  WithLp.ofLp_injective 2 (by rw [ofLp_toEuclideanLin, ofLp_toEuclideanLin, ofLp_toEuclideanLin,
    mulVec_mulVec])

/-- `toEuclideanLin 1` is the identity. -/
lemma toEuclideanLin_one_apply (x : EuclideanSpace ℂ n) : toEuclideanLin (1 : Matrix n n ℂ) x = x :=
  WithLp.ofLp_injective 2 (by rw [ofLp_toEuclideanLin, one_mulVec])

/-- Completeness of an orthonormal basis: `∑_i |e_i⟩⟨e_i| = 1`. -/
lemma sum_outer_self (e : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    ∑ i, outer (e i) (e i) = 1 := by
  apply Matrix.toEuclideanLin.injective
  refine LinearMap.ext fun x => ?_
  have h := toEuclideanLin_sum_outer (fun _ => (1 : ℂ)) e e x
  simp only [one_smul, one_mul] at h
  rw [h, toEuclideanLin_one_apply, e.sum_repr']

end Outer

section Core

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The orthonormal eigenbasis `{b_i}` of `A*A` (Mathlib's, for the Hermitian matrix `A*A`). -/
abbrev eigBasis (A : Matrix m n ℂ) : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) :=
  (isHermitian_conjTranspose_mul_self A).eigenvectorBasis

/-- The eigenvalues `μ_i` of `A*A`, with multiplicity. -/
abbrev eigVal (A : Matrix m n ℂ) : n → ℝ :=
  (isHermitian_conjTranspose_mul_self A).eigenvalues

omit [DecidableEq m] in
/-- `μ_i ≥ 0`: `A*A` is positive semidefinite. -/
lemma eigVal_nonneg (A : Matrix m n ℂ) (i : n) : 0 ≤ eigVal A i :=
  (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i

omit [DecidableEq m] in
/-- `⟨b_i, b_j⟩ = δ_ij`. -/
lemma inner_eigBasis (A : Matrix m n ℂ) (i j : n) :
    ⟪eigBasis A i, eigBasis A j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (eigBasis A).orthonormal i j

omit [DecidableEq m] in
/-- `A*A b_i = μ_i b_i`. -/
lemma toEuclideanLin_gram_eigBasis (A : Matrix m n ℂ) (i : n) :
    toEuclideanLin (Aᴴ * A) (eigBasis A i) = (eigVal A i : ℂ) • eigBasis A i := by
  apply WithLp.ofLp_injective
  rw [ofLp_toEuclideanLin, (isHermitian_conjTranspose_mul_self A).mulVec_eigenvectorBasis,
    WithLp.ofLp_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)

/-- `⟨Ab_i, Ab_j⟩ = μ_i δ_ij` (dW A.5: `v_i*(A*Av_j) = v_i*(σ_j²v_j)`; NC: `⟨i|A†A|j⟩`). -/
lemma inner_map_eigBasis (A : Matrix m n ℂ) (i j : n) :
    ⟪toEuclideanLin A (eigBasis A i), toEuclideanLin A (eigBasis A j)⟫_ℂ =
      if i = j then (eigVal A i : ℂ) else 0 := by
  rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
    ← TRACEDIST.toEuclideanLin_conjTranspose_mul_self, toEuclideanLin_gram_eigBasis,
    inner_smul_right, inner_eigBasis]
  split_ifs with h
  · subst h
    simp
  · simp

/-- `Ab_i = 0` when `μ_i = 0`, since `‖Ab_i‖² = μ_i`. -/
lemma map_eigBasis_eq_zero (A : Matrix m n ℂ) {i : n} (h : eigVal A i = 0) :
    toEuclideanLin A (eigBasis A i) = 0 := by
  have hi := inner_map_eigBasis A i i
  rw [ite_eq_left rfl, h, Complex.ofReal_zero] at hi
  exact inner_self_eq_zero.mp hi

/-- dW's `u_i = Av_i/σ_i` and NC's `|e_i⟩ = A|i⟩/λ_i`, with `σ_i = λ_i = √μ_i`; it is `0` when
`μ_i = 0`. -/
def leftVec (A : Matrix m n ℂ) (i : n) : EuclideanSpace ℂ m :=
  ((√(eigVal A i) : ℂ))⁻¹ • toEuclideanLin A (eigBasis A i)

omit [DecidableEq m] in
lemma sqrt_eigVal_pos (A : Matrix m n ℂ) {i : n} (h : eigVal A i ≠ 0) : 0 < √(eigVal A i) :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (eigVal_nonneg A i) (Ne.symm h))

/-- `Ab_i = σ_i u_i` for every `i`. -/
lemma map_eigBasis (A : Matrix m n ℂ) (i : n) :
    toEuclideanLin A (eigBasis A i) = (√(eigVal A i) : ℂ) • leftVec A i := by
  by_cases h : eigVal A i = 0
  · rw [map_eigBasis_eq_zero A h, h, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
  · rw [leftVec, smul_smul, mul_inv_cancel₀, one_smul]
    exact_mod_cast (sqrt_eigVal_pos A h).ne'

/-- `⟨u_i, u_j⟩ = δ_ij` when `μ_i ≠ 0` (dW A.5: "the `u_i` form an orthonormal system"). -/
lemma inner_leftVec (A : Matrix m n ℂ) {i : n} (hi : eigVal A i ≠ 0) (j : n) :
    ⟪leftVec A i, leftVec A j⟫_ℂ = if i = j then 1 else 0 := by
  rw [leftVec, leftVec, inner_smul_left, inner_smul_right, inner_map_eigBasis]
  split_ifs with h
  · subst h
    have hs := sqrt_eigVal_pos A hi
    have hsq : (√(eigVal A i) : ℂ) ^ 2 = eigVal A i := by
      exact_mod_cast Real.sq_sqrt (eigVal_nonneg A i)
    have hs0 : (√(eigVal A i) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [map_inv₀, Complex.conj_ofReal, ← hsq]
    field_simp
  · simp

/-- The vectors `u_i` with `μ_i ≠ 0`, along any injective relabelling, are orthonormal. -/
lemma orthonormal_leftVec_comp (A : Matrix m n ℂ) {κ : Type*} (f : κ → n)
    (hf : Function.Injective f) (hpos : ∀ j, eigVal A (f j) ≠ 0) :
    Orthonormal ℂ (leftVec A ∘ f) := by
  classical
  rw [orthonormal_iff_ite]
  intro a b
  rw [Function.comp_apply, Function.comp_apply, inner_leftVec A (hpos a)]
  by_cases hab : a = b
  · simp [hab]
  · simp [hab, hf.ne hab]

/-- **dW Appendix A.5, the block's form** (with the terms `σ_i = 0` dropped, issue SVD-2): every
complex `m × n` matrix is `A = ∑_{j<k} σ_j |v_j⟩⟨w_j|` with `σ_j > 0`, `{v_j}` and `{w_j}`
orthonormal. Here `w_j` runs over the eigenvectors `b_i` of `A*A` with `μ_i ≠ 0`,
`σ_j = √μ_i` and `v_j = Ab_i/σ_j`. -/
theorem exists_outer_pos (A : Matrix m n ℂ) :
    ∃ (k : ℕ) (σ : Fin k → ℝ) (v : Fin k → EuclideanSpace ℂ m) (w : Fin k → EuclideanSpace ℂ n),
      (∀ j, 0 < σ j) ∧ Orthonormal ℂ v ∧ Orthonormal ℂ w ∧
        A = ∑ j, (σ j : ℂ) • outer (v j) (w j) := by
  classical
  set s : Finset n := Finset.univ.filter fun i => eigVal A i ≠ 0
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → n := fun j => (e j : n)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hpos : ∀ j, eigVal A (f j) ≠ 0 := fun j => (Finset.mem_filter.1 (e j).2).2
  refine ⟨s.card, fun j => √(eigVal A (f j)), leftVec A ∘ f, eigBasis A ∘ f,
    fun j => sqrt_eigVal_pos A (hpos j), orthonormal_leftVec_comp A f hf hpos,
    (eigBasis A).orthonormal.comp f hf, ?_⟩
  apply Matrix.toEuclideanLin.injective
  apply (eigBasis A).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_sum_outer]
  simp only [Function.comp_apply, inner_eigBasis]
  by_cases hi : eigVal A i = 0
  · rw [map_eigBasis_eq_zero A hi]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    have hji : f j ≠ i := fun h => hpos j (h ▸ hi)
    rw [ite_eq_right hji, mul_zero, zero_smul]
  · have hs : i ∈ s := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    have hfi : f (e.symm ⟨i, hs⟩) = i := by simp [f]
    rw [Finset.sum_eq_single (e.symm ⟨i, hs⟩), hfi, ite_eq_left rfl, mul_one, map_eigBasis]
    · intro j _ hj
      have hji : f j ≠ i := fun h => hj (e.symm_apply_eq.2 (Subtype.ext h.symm)).symm
      rw [ite_eq_right hji, mul_zero, zero_smul]
    · simp

/-- **The claim `OuterProduct`** (the block; dW Appendix A.5). -/
theorem outerProduct_claim : OuterProduct := fun _ _ _ _ _ _ A =>
  let ⟨k, σ, v, w, hσ, hv, hw, hA⟩ := exists_outer_pos A
  ⟨k, σ, v, w, fun j => (hσ j).le, hv, hw, hA⟩

end Core

section Square

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `f(A*A) b_i = f(μ_i) b_i` for the functional calculus of the Hermitian matrix `A*A`. -/
lemma toEuclideanLin_cfc_eigBasis (A : Matrix ι ι ℂ) (f : ℝ → ℝ) (i : ι) :
    toEuclideanLin (cfc f (Aᴴ * A)) (eigBasis A i) = (f (eigVal A i) : ℂ) • eigBasis A i := by
  have hH := isHermitian_conjTranspose_mul_self A
  apply WithLp.ofLp_injective
  rw [ofLp_toEuclideanLin, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    ← mulVec_mulVec, ← mulVec_mulVec, hH.star_eigenvectorUnitary_mulVec, diagonal_mulVec_single,
    mul_one, WithLp.ofLp_smul, ← hH.eigenvectorUnitary_mulVec, ← mulVec_smul]
  congr 1
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

/-- `S = ∑_i |e_i⟩⟨b_i|` is unitary when `{e_i}` and `{b_i}` are orthonormal bases. -/
lemma sum_outer_mem_unitaryGroup (e b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) :
    ∑ i, outer (e i) (b i) ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_sum]
  simp_rw [conjTranspose_outer, Finset.sum_mul, Finset.mul_sum, outer_mul_outer,
    orthonormal_iff_ite.mp b.orthonormal, ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact sum_outer_self e

/-- **NC Theorem 2.3, existence of the left polar decomposition** (rule 4: NC's proof of
Corollary 2.4 uses it). Every square complex matrix is `A = S√(A†A)` with `S` unitary, where
`√(A†A)` is TRACEDIST's `cfc Real.sqrt (Aᴴ * A)`. NC's construction: `|e_i⟩ = A|i⟩/λ_i` for
`λ_i ≠ 0`, extended to an orthonormal basis by Gram–Schmidt, and `S = ∑_i |e_i⟩⟨i|`. -/
theorem exists_polar (A : Matrix ι ι ℂ) :
    ∃ S ∈ unitaryGroup ι ℂ, A = S * cfc Real.sqrt (Aᴴ * A) := by
  classical
  let s : Set ι := {i | eigVal A i ≠ 0}
  have hon : Orthonormal ℂ (s.domRestrict (leftVec A)) :=
    orthonormal_leftVec_comp A Subtype.val Subtype.val_injective fun j => j.2
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)) hon
  refine ⟨∑ i, outer (e i) (eigBasis A i), sum_outer_mem_unitaryGroup e (eigBasis A), ?_⟩
  apply Matrix.toEuclideanLin.injective
  apply (eigBasis A).toBasis.ext
  intro i
  have hS : toEuclideanLin (∑ j, outer (e j) (eigBasis A j)) (eigBasis A i) = e i := by
    have h := toEuclideanLin_sum_outer (fun _ => (1 : ℂ)) e (eigBasis A) (eigBasis A i)
    simp only [one_smul, one_mul, inner_eigBasis, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    exact h
  rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_mul_apply, toEuclideanLin_cfc_eigBasis,
    map_smul, hS, map_eigBasis]
  by_cases hi : eigVal A i = 0
  · rw [hi, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, zero_smul]
  · rw [he i hi]

/-- **The claim `MatrixForm`** (NC Corollary 2.4): by the polar decomposition `A = SJ`, and by
the spectral theorem `J = TDT†`; `U = ST`, `V = T†`. -/
theorem matrixForm_claim : MatrixForm := by
  intro ι _ _ A
  obtain ⟨S, hS, hA⟩ := exists_polar A
  let T := (isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  have hJ : cfc Real.sqrt (Aᴴ * A) = (T : Matrix ι ι ℂ) *
      diagonal (fun j => ((√(eigVal A j) : ℝ) : ℂ)) * star (T : Matrix ι ι ℂ) := by
    rw [(isHermitian_conjTranspose_mul_self A).cfc_eq, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply]
    rfl
  refine ⟨S * T, mul_mem hS T.2, star (T : Matrix ι ι ℂ), Unitary.star_mem T.2,
    fun j => √(eigVal A j), fun j => Real.sqrt_nonneg _, ?_⟩
  conv_lhs => rw [hA]
  rw [hJ]
  simp only [Matrix.mul_assoc]

end Square

end

end QCertBench.SVD
