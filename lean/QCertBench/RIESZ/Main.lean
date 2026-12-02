import QCertBench.RIESZ.SanityDefs
import QCertBench.CAUCHY.Main

/-!
# RIESZ: the proof

`rieszIntegral_eq_resolventIntegral` is the sign (JRS07's form is `CAUCHY`'s). A closed contour
contracts in `ℂ`, so `CAUCHY.residueForm_apply` at `f = 1` gives `hermFun` of the winding number,
which `Encircles` makes the indicator of `S` on the spectrum (`rieszIntegral_eq_hermFun`). The rest
is the spectral theorem: `g(H) v = g(μ) v` on an eigenvector (`hermFun_mulVec_of_eigen`), so the
indicator is the self-adjoint idempotent whose range is the sum of the eigenspaces. Eq. (5) is
JRS07's sentence: differentiate `P² = P`.
-/

namespace QCertBench.RIESZ

open QCertBench.CAUCHY Set Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-! ### The sign -/

theorem matrix_inv_neg (A : Matrix ι ι ℂ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg]
    exact Matrix.nonsing_inv_mul A h
  · have h' : ¬ IsUnit (-A).det := fun hu =>
      h ((Matrix.isUnit_iff_isUnit_det _).1
        (IsUnit.neg_iff A |>.1 ((Matrix.isUnit_iff_isUnit_det _).2 hu)))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h, neg_zero]

/-- JRS07's `-(2πi)⁻¹ ∮ (H - z)⁻¹ dz` is `CAUCHY`'s `(2πi)⁻¹ ∮ (z - H)⁻¹ dz`, for any path. -/
theorem rieszIntegral_eq_resolventIntegral (H : Matrix ι ι ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    rieszIntegral H γ a b = resolventIntegral H γ a b (fun _ => 1) := by
  have hint : matrixPathIntegral γ a b (fun z => (H - z • (1 : Matrix ι ι ℂ))⁻¹) =
      -matrixPathIntegral γ a b (fun z => (1 : ℂ) • (z • (1 : Matrix ι ι ℂ) - H)⁻¹) := by
    ext i j
    simp only [matrixPathIntegral, pathIntegral, Matrix.of_apply, Matrix.neg_apply, one_smul]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have : H - γ t • (1 : Matrix ι ι ℂ) = -(γ t • (1 : Matrix ι ι ℂ) - H) := by abel
    simp only [this, matrix_inv_neg, Matrix.neg_apply, neg_mul]
  rw [rieszIntegral, resolventIntegral, hint, neg_smul, smul_neg, neg_neg]

/-! ### The integral on the spectrum -/

/-- The indicator of `S`, on the real axis. -/
noncomputable def ind (S : Set ℝ) (u : ℂ) : ℂ :=
  open Classical in if u.re ∈ S then 1 else 0

theorem ind_ofReal_of_mem {S : Set ℝ} {x : ℝ} (h : x ∈ S) : ind S (x : ℂ) = 1 := by
  simp [ind, h]

theorem ind_ofReal_of_notMem {S : Set ℝ} {x : ℝ} (h : x ∉ S) : ind S (x : ℂ) = 0 := by
  simp [ind, h]

/-- JRS07's integral is the indicator of `S`, applied to `H`. -/
theorem rieszIntegral_eq_hermFun {hH : H.IsHermitian} {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}
    (h : Encircles hH γ a b S) : rieszIntegral H γ a b = hermFun hH (ind S) := by
  rw [rieszIntegral_eq_resolventIntegral,
    residueForm_apply hH isOpen_univ (differentiableOn_const 1) h.contour
      (nullHomotopic_of_star h.contour h.closed (c := γ a) fun _ _ => subset_univ _) h.avoids]
  refine hermFun_congr hH fun j => ?_
  by_cases hj : hH.eigenvalues j ∈ S
  · rw [h.inside j hj, ind_ofReal_of_mem hj, mul_one]
  · rw [h.outside j hj, ind_ofReal_of_notMem hj, mul_one]

/-! ### `g(H)` on an eigenvector -/

/-- `g(H) v = g(μ) v` on an eigenvector `v` of `H` with eigenvalue `μ`. -/
theorem hermFun_mulVec_of_eigen (hH : H.IsHermitian) (g : ℂ → ℂ) {v : ι → ℂ} {μ : ℂ}
    (hv : H *ᵥ v = μ • v) : hermFun hH g *ᵥ v = g μ • v := by
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  set w : ι → ℂ := star U *ᵥ v with hw
  have hH' : star U * H = Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) * star U := by
    conv_lhs => rw [← hermFun_id hH]
    rw [hermFun, ← hUdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hent : ∀ k, ((hH.eigenvalues k : ℂ) - μ) * w k = 0 := fun k => by
    have h1 : Matrix.diagonal (fun j => (hH.eigenvalues j : ℂ)) *ᵥ w = μ • w := by
      rw [hw, Matrix.mulVec_mulVec, ← hH', ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    have h2 := congrFun h1 k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h2
    linear_combination h2
  have hdiag : Matrix.diagonal (fun j => g (hH.eigenvalues j : ℂ)) *ᵥ w = g μ • w := by
    ext k
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.1 (hent k) with h | h
    · rw [sub_eq_zero.1 h]
    · simp [h]
  rw [hermFun, ← hUdef, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw, hdiag,
    Matrix.mulVec_smul, hw, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]

/-! ### The projection -/

theorem hermFun_ind_idempotent (hH : H.IsHermitian) (S : Set ℝ) :
    hermFun hH (ind S) * hermFun hH (ind S) = hermFun hH (ind S) := by
  rw [hermFun_mul]
  refine hermFun_congr hH fun j => ?_
  by_cases hj : hH.eigenvalues j ∈ S
  · simp [ind_ofReal_of_mem hj]
  · simp [ind_ofReal_of_notMem hj]

theorem hermFun_ind_star (hH : H.IsHermitian) (S : Set ℝ) :
    star (hermFun hH (ind S)) = hermFun hH (ind S) := by
  have hd : star (Matrix.diagonal fun j => ind S (hH.eigenvalues j : ℂ)) =
      Matrix.diagonal fun j => ind S (hH.eigenvalues j : ℂ) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    by_cases hj : hH.eigenvalues j ∈ S
    · simp [ind_ofReal_of_mem hj]
    · simp [ind_ofReal_of_notMem hj]
  simp only [hermFun, star_mul, star_star, hd, mul_assoc]

theorem hermFun_ind_comm (hH : H.IsHermitian) (S : Set ℝ) :
    hermFun hH (ind S) * H = H * hermFun hH (ind S) := by
  have e := hermFun_id hH
  calc hermFun hH (ind S) * H = hermFun hH (ind S) * hermFun hH (fun u => u) := by rw [e]
    _ = hermFun hH (fun u => u) * hermFun hH (ind S) := by
      rw [hermFun_mul, hermFun_mul]
      exact hermFun_congr hH fun _ => mul_comm _ _
    _ = H * hermFun hH (ind S) := by rw [e]

theorem ofLp_toEuclideanLin (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (Matrix.toEuclideanLin A v).ofLp = A *ᵥ v.ofLp :=
  rfl

theorem mem_eigenspace_iff_mulVec {v : EuclideanSpace ℂ ι} {μ : ℂ} :
    v ∈ Module.End.eigenspace (Matrix.toEuclideanLin H) μ ↔ H *ᵥ v.ofLp = μ • v.ofLp := by
  rw [Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    simpa [ofLp_toEuclideanLin] using congrArg WithLp.ofLp h
  · intro h
    apply (WithLp.ofLp_injective 2)
    simpa [ofLp_toEuclideanLin] using h

theorem toEuclideanCLM_ofLp (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A v).ofLp = A *ᵥ v.ofLp := by
  rw [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    ofLp_toEuclideanLin]

/-- The range of the indicator of `S` is the spectral subspace of `S`. -/
theorem range_hermFun_ind (hH : H.IsHermitian) (S : Set ℝ) :
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hermFun hH (ind S))).range = spectralSubspace H S := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hermFun hH (ind S)) with hT
  have hact : ∀ {v : EuclideanSpace ℂ ι} {μ : ℂ}, H *ᵥ v.ofLp = μ • v.ofLp →
      T v = ind S μ • v := fun {v μ} hv => by
    apply (WithLp.ofLp_injective 2)
    rw [hT, toEuclideanCLM_ofLp, hermFun_mulVec_of_eigen hH _ hv]
    rfl
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have hb : ∀ j, H *ᵥ (hH.eigenvectorBasis j).ofLp =
        (hH.eigenvalues j : ℂ) • (hH.eigenvectorBasis j).ofLp := fun j => by
      have := hH.mulVec_eigenvectorBasis j
      ext k
      simpa using congrFun this k
    have hx : (T : _ →L[ℂ] _) x =
        ∑ j, hH.eigenvectorBasis.repr x j • T (hH.eigenvectorBasis j) := by
      conv_lhs => rw [← hH.eigenvectorBasis.sum_repr x]
      simp [map_sum, map_smul]
    change (T : _ →L[ℂ] _) x ∈ _
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [hact (hb j)]
    by_cases hj : hH.eigenvalues j ∈ S
    · rw [ind_ofReal_of_mem hj, one_smul]
      exact (le_iSup₂ (f := fun (μ : ℝ) (_ : μ ∈ S) =>
        Module.End.eigenspace (Matrix.toEuclideanLin H) (μ : ℂ)) _ hj)
        (mem_eigenspace_iff_mulVec.2 (hb j))
    · rw [ind_ofReal_of_notMem hj, zero_smul]
      exact Submodule.zero_mem _
  · refine iSup₂_le fun μ hμ v hv => ?_
    have := hact (mem_eigenspace_iff_mulVec.1 hv)
    rw [ind_ofReal_of_mem hμ, one_smul] at this
    exact ⟨v, this⟩

theorem eq_starProjection_of_range {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {T : E →L[ℂ] E} (hT : IsStarProjection T) {K : Submodule ℂ E}
    [K.HasOrthogonalProjection] (hr : T.range = K) : T = K.starProjection := by
  subst hr
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.1 hT
  exact h

/-- The orthogonal projection onto the spectral subspace of `S` is the indicator of `S`. -/
theorem toEuclideanCLM_hermFun_ind (hH : H.IsHermitian) (S : Set ℝ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hermFun hH (ind S)) =
      (spectralSubspace H S).starProjection := by
  refine eq_starProjection_of_range ⟨?_, ?_⟩ (range_hermFun_ind hH S)
  · rw [IsIdempotentElem, ← map_mul, hermFun_ind_idempotent]
  · rw [IsSelfAdjoint, ← map_star, hermFun_ind_star]

/-! ### What `Encircles` gives, for later items -/

section Encircles

variable {hH : H.IsHermitian} {γ : ℝ → ℂ} {a b : ℝ} {S : Set ℝ}

theorem Encircles.idempotent (h : Encircles hH γ a b S) :
    rieszIntegral H γ a b * rieszIntegral H γ a b = rieszIntegral H γ a b := by
  rw [rieszIntegral_eq_hermFun h, hermFun_ind_idempotent]

theorem Encircles.isHermitian (h : Encircles hH γ a b S) : (rieszIntegral H γ a b).IsHermitian := by
  rw [rieszIntegral_eq_hermFun h]
  exact hermFun_ind_star hH S

theorem Encircles.comm (h : Encircles hH γ a b S) :
    rieszIntegral H γ a b * H = H * rieszIntegral H γ a b := by
  rw [rieszIntegral_eq_hermFun h, hermFun_ind_comm]

/-- `P v = v` on the eigenvectors for the eigenvalues in `S`. -/
theorem Encircles.mulVec_of_mem (h : Encircles hH γ a b S) {v : ι → ℂ} {μ : ℝ} (hμ : μ ∈ S)
    (hv : H *ᵥ v = (μ : ℂ) • v) : rieszIntegral H γ a b *ᵥ v = v := by
  rw [rieszIntegral_eq_hermFun h, hermFun_mulVec_of_eigen hH _ hv, ind_ofReal_of_mem hμ, one_smul]

/-- `P v = 0` on the eigenvectors for the other numbers. -/
theorem Encircles.mulVec_of_notMem (h : Encircles hH γ a b S) {v : ι → ℂ} {μ : ℝ} (hμ : μ ∉ S)
    (hv : H *ᵥ v = (μ : ℂ) • v) : rieszIntegral H γ a b *ᵥ v = 0 := by
  rw [rieszIntegral_eq_hermFun h, hermFun_mulVec_of_eigen hH _ hv, ind_ofReal_of_notMem hμ,
    zero_smul]

end Encircles

/-! ### The claims -/

theorem rieszProjection : RieszProjection ι := by
  intro H hH γ a b S h
  refine ⟨rieszIntegral_eq_resolventIntegral H γ a b, ?_⟩
  rw [rieszIntegral_eq_hermFun h, toEuclideanCLM_hermFun_ind]

theorem circleEncircles : CircleEncircles ι := fun _ hH _ _ _ hR hin hout =>
  encircles_circle hH hR hin hout

theorem bandEncircles : BandEncircles ι := by
  intro H hH lo hi hlt hne
  have hd : ∀ x : ℝ, dist (x : ℂ) (((lo + hi) / 2 : ℝ) : ℂ) = |x - (lo + hi) / 2| := fun x => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine encircles_circle hH (by linarith) (fun j hj => ?_) (fun j hj => ?_)
  · have h1 := lt_of_le_of_ne hj.1 (hne j).1.symm
    have h2 := lt_of_le_of_ne hj.2 (hne j).2
    rw [Metric.mem_ball, hd, abs_lt]
    constructor <;> linarith
  · rw [Metric.mem_closedBall, hd, abs_le, not_and_or, not_le, not_le]
    rw [mem_Icc, not_and_or, not_le, not_le] at hj
    rcases hj with hj | hj
    · left
      linarith
    · right
      linarith

/-- JRS07 Eq. (5), and its proof: differentiate `P² = P`. -/
theorem offDiagonal (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] : OffDiagonal A := by
  intro I P P' s hs hu hid hd
  have hcongr : HasDerivWithinAt P (P' * P s + P s * P') I s :=
    (hd.mul hd).congr (fun t ht => (hid t ht).symm) (hid s hs).symm
  have heq : P' = P' * P s + P s * P' := hu.eq_deriv _ hd hcongr
  have hp := hid s hs
  generalize P s = p at heq hp ⊢
  have e : p * P' * p = p * P' * p + p * P' * p := by
    calc p * P' * p = p * (P' * p + p * P') * p := by rw [← heq]
      _ = p * P' * (p * p) + (p * p) * P' * p := by noncomm_ring
      _ = _ := by rw [hp]
  have h0 : p * P' * p = 0 := by simpa using e
  calc P' = P' * p + p * P' := heq
    _ = p * P' + P' * p - p * P' * p - p * P' * p := by rw [h0]; abel
    _ = _ := by noncomm_ring

/-- Everything item `RIESZ` proves. -/
theorem statement (ι A : Type*) [Fintype ι] [DecidableEq ι] [NormedRing A] [NormedAlgebra ℝ A] :
    Statement ι A :=
  ⟨rieszProjection, circleEncircles, bandEncircles, offDiagonal A⟩

end QCertBench.RIESZ
