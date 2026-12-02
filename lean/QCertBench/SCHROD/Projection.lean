import QCertBench.SCHROD.Discrete

/-!
# SCHROD: recovering `u(t)` by projection (Eq. (16))

On labels with `p_k ≥ max(0, −tλ_min)` the samples are `e^{−p_k}u(t)` (`recovery_of_range`), so
`P̂w = (∑_{k∈R} e^{−p_k}|k⟩) ⊗ u(t)` (`projP_sampled`). A product state has norm `‖a‖‖b‖`
(`norm_prodState`) and factors through the normalised parts (`prodState_eq_smul_normalize`), which
gives (16), the Born probability and the post-measurement state. `P̂` is the matrix `diag(0/1)`, a
star projection, and `{P̂, 𝟏 − P̂}` sums to `𝟏`.
-/

namespace QCertBench.SCHROD

open Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Fintype K] [DecidableEq K]

/-! ## Product states -/

theorem prodState_apply (a : EuclideanSpace ℂ K) (b : EuclideanSpace ℂ ι) (q : ι × K) :
    prodState a b q = b q.1 * a q.2 :=
  rfl

theorem prodState_smul (c d : ℂ) (a : EuclideanSpace ℂ K) (b : EuclideanSpace ℂ ι) :
    prodState (c • a) (d • b) = (c * d) • prodState a b := by
  ext q
  simp only [prodState_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem prodState_zero_left (b : EuclideanSpace ℂ ι) : prodState (0 : EuclideanSpace ℂ K) b = 0 := by
  ext q
  simp [prodState_apply]

theorem prodState_zero_right (a : EuclideanSpace ℂ K) : prodState a (0 : EuclideanSpace ℂ ι) = 0 := by
  ext q
  simp [prodState_apply]

theorem norm_prodState (a : EuclideanSpace ℂ K) (b : EuclideanSpace ℂ ι) :
    ‖prodState a b‖ = ‖a‖ * ‖b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [prodState_apply, norm_mul, mul_pow, mul_comm]

theorem norm_normalize {κ : Type*} [Fintype κ] {x : EuclideanSpace ℂ κ} (hx : x ≠ 0) :
    ‖normalize x‖ = 1 := by
  rw [normalize, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem prodState_eq_smul_normalize (a : EuclideanSpace ℂ K) (b : EuclideanSpace ℂ ι) :
    prodState a b = ((‖a‖ * ‖b‖ : ℝ) : ℂ) • prodState (normalize a) (normalize b) := by
  by_cases ha : a = 0
  · subst ha
    simp [normalize, prodState_zero_left]
  by_cases hb : b = 0
  · subst hb
    simp [normalize, prodState_zero_right]
  rw [normalize, normalize, prodState_smul, smul_smul]
  have h1 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have h2 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  rw [show ((‖a‖ * ‖b‖ : ℝ) : ℂ) * ((‖a‖ : ℂ)⁻¹ * (‖b‖ : ℂ)⁻¹) = 1 by
    push_cast
    field_simp, one_smul]

/-! ## The projection -/

theorem projP_apply (R : Finset K) (x : EuclideanSpace ℂ (ι × K)) (q : ι × K) :
    projP ι R x q = if q.2 ∈ R then x q else 0 := by
  rw [projP, mv_eq]
  show ((diagonal fun q : ι × K => if q.2 ∈ R then (1 : ℂ) else 0) *ᵥ WithLp.ofLp x) q = _
  rw [mulVec_diagonal]
  split_ifs <;> simp

theorem projP_sampled {H : Matrix ι ι ℂ} {v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)}
    {lam : ι → ℝ} (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) {lmin t : ℝ} (pk : K → ℝ)
    (R : Finset K) (hl : ∀ a, lmin ≤ lam a) (ht : 0 ≤ t) (hR : ∀ k ∈ R, max 0 (-(t * lmin)) ≤ pk k) :
    projP ι R (sampled v lam u₀ t pk) = prodState (expVec pk R) (heatSol H u₀ t) := by
  ext q
  rw [projP_apply, prodState_apply]
  by_cases hq : q.2 ∈ R
  · rw [if_pos hq]
    change evenSol v lam u₀ t (pk q.2) q.1 = _
    rw [(recovery_of_range hv u₀ hl ht (hR q.2 hq)).1, warp, PiLp.smul_apply, smul_eq_mul]
    change _ = _ * (if q.2 ∈ R then _ else _)
    rw [if_pos hq, mul_comm]
  · rw [if_neg hq]
    change _ = _ * (if q.2 ∈ R then _ else _)
    rw [if_neg hq, mul_zero]

theorem isStarProjection_projP (R : Finset K) : IsStarProjection (projP ι R) := by
  set d : ι × K → ℂ := fun q => if q.2 ∈ R then (1 : ℂ) else 0
  have hdd : d * d = d := by
    funext q
    simp only [Pi.mul_apply, d]
    split_ifs <;> simp
  have hds : star d = d := by
    funext q
    simp only [Pi.star_apply, d]
    split_ifs <;> simp
  rw [isStarProjection_iff]
  constructor
  · change projP ι R * projP ι R = projP ι R
    rw [projP, ← map_mul, diagonal_mul_diagonal']
    change mv (diagonal (d * d)) = mv (diagonal d)
    rw [hdd]
  · change star (projP ι R) = projP ι R
    rw [projP, ← map_star, star_eq_conjTranspose, diagonal_conjTranspose]
    change mv (diagonal (star d)) = mv (diagonal d)
    rw [hds]

theorem isProjMeas_recoverMeas (R : Finset K) : CIRCUIT.IsProjMeas (recoverMeas ι R) := by
  refine ⟨fun m => ?_, ?_⟩
  · cases m
    · exact (isStarProjection_projP R).one_sub
    · exact isStarProjection_projP R
  · rw [Fintype.sum_bool]
    simp [recoverMeas]

/-! ## Nonzero vectors -/

theorem expPath_neg_mul (B : Matrix ι ι ℂ) (t : ℝ) :
    TROTTER.expPath B (-t) * TROTTER.expPath B t = 1 := by
  unfold TROTTER.expPath
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl B).smul_left _).smul_right _), neg_smul,
    neg_add_cancel, NormedSpace.exp_zero]

theorem heatSol_ne_zero (H : Matrix ι ι ℂ) {u₀ : EuclideanSpace ℂ ι} (hu : u₀ ≠ 0) (t : ℝ) :
    heatSol H u₀ t ≠ 0 := by
  intro h
  apply hu
  have : mv (TROTTER.expPath (-H) (-t)) (heatSol H u₀ t) = u₀ := by
    rw [heatSol, ← mv_mul, expPath_neg_mul, mv_one]
  rw [← this, h, map_zero]

theorem expVec_ne_zero (pk : K → ℝ) {R : Finset K} (hR : R.Nonempty) : expVec pk R ≠ 0 := by
  obtain ⟨k, hk⟩ := hR
  intro h
  have := congrArg (fun x : EuclideanSpace ℂ K => x k) h
  simp only [expVec, PiLp.zero_apply] at this
  change (if k ∈ R then _ else _) = (0 : ℂ) at this
  rw [if_pos hk] at this
  exact (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') this

theorem prodState_ne_zero_of {a : EuclideanSpace ℂ K} {b : EuclideanSpace ℂ ι} (ha : a ≠ 0)
    (hb : b ≠ 0) : prodState a b ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_prodState, norm_zero] at this
  exact mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb) this

/-! ## Eq. (16) -/

theorem projection_holds (ι : Type) [Fintype ι] [DecidableEq ι] : Projection ι := by
  intro K _ _ H v lam u₀ lmin t pk R _ hv hl ht hR
  set W := sampled v lam u₀ t pk
  set e := expVec pk R
  set u := heatSol H u₀ t
  set X := prodState (normalize e) (normalize u)
  set c : ℝ := ‖u‖ * ‖e‖ / ‖W‖
  have hPW : projP ι R W = prodState e u := projP_sampled hv u₀ pk R hl ht hR
  have hP : projP ι R (normalize W) = ((c : ℝ) : ℂ) • X := by
    rw [normalize, map_smul, hPW, prodState_eq_smul_normalize, smul_smul]
    congr 1
    simp only [c]
    push_cast
    ring
  -- `c ‖X‖ = c`: if `e` or `u` is zero, then `c = 0`
  have hcX : c * ‖X‖ = c := by
    by_cases he : e = 0
    · simp [c, he]
    by_cases hu : u = 0
    · simp [c, hu]
    rw [norm_prodState, norm_normalize he, norm_normalize hu, mul_one, mul_one]
  have hc0 : 0 ≤ c := by positivity
  have hnorm : ‖projP ι R (normalize W)‖ = c := by
    rw [hP, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0, hcX]
  refine ⟨hPW, isProjMeas_recoverMeas R, hP, ?_, fun hu₀ hRne => ?_⟩
  · change ‖recoverMeas ι R true (normalize W)‖ ^ 2 = c ^ 2
    simp only [recoverMeas, if_true]
    rw [hnorm]
  · change ((‖recoverMeas ι R true (normalize W)‖ : ℂ))⁻¹ • recoverMeas ι R true (normalize W) = X
    simp only [recoverMeas, if_true]
    have he : e ≠ 0 := expVec_ne_zero pk hRne
    have hu : u ≠ 0 := heatSol_ne_zero H hu₀ t
    have hW : W ≠ 0 := by
      intro h0
      apply prodState_ne_zero_of he hu
      rw [← hPW, h0, map_zero]
    have hcpos : 0 < c := by
      simp only [c]
      exact div_pos (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 he)) (norm_pos_iff.2 hW)
    rw [hnorm, hP, smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hcpos.ne', Complex.ofReal_one, one_smul]

end

end QCertBench.SCHROD
