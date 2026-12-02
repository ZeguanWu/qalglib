import QCertBench.SCHROD.Warped

/-!
# SCHROD: the evenly extended solution (Eq. (14)) and the recovery range (SCHR-3)

* `EvenExtension`: the initial value `e^{−|p|}u₀`, continuity, and `∂ₜw = H∂ₚw` off the kinks: on
  each eigenvector the scalar `e^{−|p + λt|}` has `∂ₚ = −sign(x)e^{−|x|}` and `∂ₜ = λ∂ₚ` at
  `x = p + λt ≠ 0`.
* `BasisFree`: on the eigenvalues, `e^{−|p + λt|}` is the value of one interpolating polynomial `q`,
  so the solution is `q(H)u₀` for every eigenbasis.
* `Coincide`: the solution and `e^{−p}u(t)` have coefficients `e^{−|x_a|}⟨v_a, u₀⟩` and
  `e^{−x_a}⟨v_a, u₀⟩`, which agree exactly when `x_a ≥ 0` or the component is `0`.
* `RecoveryRange`, `PSDRecovery`: `p ≥ max(0, −tλ_min)` makes every `x_a ≥ 0`; `H ⪰ 0` gives
  `λ_a = ⟨v_a, Hv_a⟩ ≥ 0`.
-/

namespace QCertBench.SCHROD

open Matrix
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)} {lam : ι → ℝ}

/-! ## The scalar profile `e^{−|x|}` -/

theorem hasDerivAt_expNegAbs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.exp (-|y|)) (-(SignType.sign x : ℝ) * Real.exp (-|x|)) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-|y|)) (Real.exp (-|x|) * -(SignType.sign x : ℝ)) x :=
    ((hasDerivAt_abs hx).neg).exp
  convert h using 1
  ring

/-- `∂ₚ e^{−|p + c|}`. -/
theorem hasDerivAt_profile_p {p c : ℝ} (hx : p + c ≠ 0) :
    HasDerivAt (fun q : ℝ => (((Real.exp (-|q + c|)) : ℝ) : ℂ))
      ((((-(SignType.sign (p + c) : ℝ) * Real.exp (-|p + c|)) : ℝ) : ℂ)) p := by
  have h := ((hasDerivAt_expNegAbs hx).comp p ((hasDerivAt_id p).add_const c)).ofReal_comp
  convert h using 1 <;> simp

/-- `∂ₜ e^{−|p + λt|}`. -/
theorem hasDerivAt_profile_t {p l t : ℝ} (hx : p + l * t ≠ 0) :
    HasDerivAt (fun s : ℝ => (((Real.exp (-|p + l * s|)) : ℝ) : ℂ))
      ((((-(SignType.sign (p + l * t) : ℝ) * Real.exp (-|p + l * t|)) * l : ℝ) : ℂ)) t := by
  have h := ((hasDerivAt_expNegAbs hx).comp t (((hasDerivAt_id t).const_mul l).const_add p)).ofReal_comp
  convert h using 1 <;> simp

/-! ## The claims -/

theorem evenSol_zero_time (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι) (p : ℝ) :
    evenSol v lam u₀ 0 p = ((Real.exp (-|p|) : ℝ) : ℂ) • u₀ := by
  simp only [evenSol, mul_zero, add_zero]
  conv_rhs => rw [← sum_repr v u₀]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_smul]

theorem continuous_evenSol (v : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (lam : ι → ℝ)
    (u₀ : EuclideanSpace ℂ ι) : Continuous (fun q : ℝ × ℝ => evenSol v lam u₀ q.1 q.2) := by
  unfold evenSol
  fun_prop

theorem evenSol_pde (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) {t p : ℝ}
    (hx : ∀ a, p + lam a * t ≠ 0) :
    ∃ wp : EuclideanSpace ℂ ι,
      HasDerivAt (fun s => evenSol v lam u₀ s p) (mv H wp) t ∧
      HasDerivAt (fun q => evenSol v lam u₀ t q) wp p := by
  set D : ι → ℝ := fun a => -(SignType.sign (p + lam a * t) : ℝ) * Real.exp (-|p + lam a * t|)
  refine ⟨∑ a, (((D a : ℝ) : ℂ) * ⟪v a, u₀⟫_ℂ) • v a, ?_, ?_⟩
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      ((hasDerivAt_profile_t (hx a)).mul_const ⟪v a, u₀⟫_ℂ).smul_const (v a)
    refine h.congr_deriv ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, hv a, smul_smul]
    congr 1
    simp only [D]
    push_cast
    ring
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      ((hasDerivAt_profile_p (hx a)).mul_const ⟪v a, u₀⟫_ℂ).smul_const (v a)
    exact h

theorem evenExtension_holds (ι : Type) [Fintype ι] [DecidableEq ι] : EvenExtension ι := by
  intro H v lam u₀ _ hv
  exact ⟨evenSol_zero_time v lam u₀, continuous_evenSol v lam u₀, fun t p hx => evenSol_pde hv u₀ hx⟩

/-! ## Independence of the eigenbasis -/

theorem mv_add {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ)
    (x : EuclideanSpace ℂ κ) : mv (A + B) x = mv A x + mv B x := by
  rw [mv, map_add]
  rfl

/-- `q(H)v_a = q(λ_a)v_a`. -/
theorem mv_aeval_eigen (hv : IsEigenbasis H v lam) (q : Polynomial ℂ) (a : ι) :
    mv (Polynomial.aeval H q) (v a) = q.eval ((lam a : ℝ) : ℂ) • v a := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mv_add, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mv_smul_mat, mv_pow_eigen (hv a) n, smul_smul]

/-- The solution is `q(H)u₀` for any polynomial `q` with `q(λ_a) = e^{−|p + λ_a t|}`. -/
theorem evenSol_eq_aeval (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) (t p : ℝ)
    (q : Polynomial ℂ) (hq : ∀ a, q.eval ((lam a : ℝ) : ℂ) = ((Real.exp (-|p + lam a * t|) : ℝ) : ℂ)) :
    evenSol v lam u₀ t p = mv (Polynomial.aeval H q) u₀ := by
  conv_rhs => rw [← sum_repr v u₀]
  rw [map_sum]
  unfold evenSol
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, mv_aeval_eigen hv, hq, smul_smul, mul_comm]

theorem basisFree_holds (ι : Type) [Fintype ι] [DecidableEq ι] : BasisFree ι := by
  classical
  intro H v v' lam lam' u₀ hv hv'
  funext t p
  set s : Finset ℂ := Finset.univ.image (fun a => ((lam a : ℝ) : ℂ)) ∪
    Finset.univ.image (fun a => ((lam' a : ℝ) : ℂ))
  set r : ℂ → ℂ := fun z => ((Real.exp (-|p + z.re * t|) : ℝ) : ℂ)
  set q : Polynomial ℂ := Lagrange.interpolate s id r
  have hnode : ∀ z ∈ s, q.eval z = r z := fun z hz =>
    Lagrange.eval_interpolate_at_node (v := id) r (Set.injOn_id _) hz
  have hq : ∀ a, q.eval ((lam a : ℝ) : ℂ) = ((Real.exp (-|p + lam a * t|) : ℝ) : ℂ) := fun a => by
    rw [hnode _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))]
    simp [r]
  have hq' : ∀ a, q.eval ((lam' a : ℝ) : ℂ) = ((Real.exp (-|p + lam' a * t|) : ℝ) : ℂ) :=
    fun a => by
      rw [hnode _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))]
      simp [r]
  rw [evenSol_eq_aeval hv u₀ t p q hq, evenSol_eq_aeval hv' u₀ t p q hq']

/-! ## Where the solution is `e^{−p}u(t)` -/

/-- The coefficientwise condition: `e^{−|x|}c = e^{−x}c` exactly when `c = 0` or `x ≥ 0`. -/
theorem coeff_eq_iff (x : ℝ) (c : ℂ) :
    ((Real.exp (-|x|) : ℝ) : ℂ) * c = ((Real.exp (-x) : ℝ) : ℂ) * c ↔ (c ≠ 0 → 0 ≤ x) := by
  rw [mul_eq_mul_right_iff]
  constructor
  · rintro (h | h) hc
    · have h1 : Real.exp (-|x|) = Real.exp (-x) := Complex.ofReal_injective h
      have h2 : |x| = x := by simpa using Real.exp_injective h1
      exact abs_eq_self.1 h2
    · exact absurd h hc
  · intro h
    by_cases hc : c = 0
    · exact Or.inr hc
    · exact Or.inl (by rw [abs_of_nonneg (h hc)])

theorem evenSol_eq_warp_iff (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) (t p : ℝ) :
    evenSol v lam u₀ t p = warp H u₀ t p ↔ ∀ a, ⟪v a, u₀⟫_ℂ ≠ 0 → 0 ≤ p + lam a * t := by
  rw [warp_eq_sum hv, evenSol, sum_smul_eq_iff]
  exact forall_congr' fun a => coeff_eq_iff _ _

theorem coincide_holds (ι : Type) [Fintype ι] [DecidableEq ι] : Coincide ι := by
  intro H v lam u₀ _ hv t p
  exact evenSol_eq_warp_iff hv u₀ t p

theorem recovery_of_range (hv : IsEigenbasis H v lam) (u₀ : EuclideanSpace ℂ ι) {lmin t p : ℝ}
    (hl : ∀ a, lmin ≤ lam a) (ht : 0 ≤ t) (hp : max 0 (-(t * lmin)) ≤ p) :
    evenSol v lam u₀ t p = warp H u₀ t p ∧
      ((Real.exp p : ℝ) : ℂ) • evenSol v lam u₀ t p = heatSol H u₀ t := by
  have hw : evenSol v lam u₀ t p = warp H u₀ t p := by
    rw [evenSol_eq_warp_iff hv]
    intro a _
    have h1 : -(t * lmin) ≤ p := le_trans (le_max_right _ _) hp
    have h2 : t * lmin ≤ t * lam a := mul_le_mul_of_nonneg_left (hl a) ht
    nlinarith
  refine ⟨hw, ?_⟩
  rw [hw, warp, smul_smul, exp_mul_expNeg, one_smul]

theorem recoveryRange_holds (ι : Type) [Fintype ι] [DecidableEq ι] : RecoveryRange ι := by
  intro H v lam u₀ lmin t p _ hv hl ht hp
  exact recovery_of_range hv u₀ hl ht hp

/-- For `H ⪰ 0` every eigenvalue is `≥ 0`: `λ_a = ⟨v_a, Hv_a⟩`. -/
theorem lam_nonneg_of_posSemidef (hH : H.PosSemidef) (hv : IsEigenbasis H v lam) (a : ι) :
    0 ≤ lam a := by
  have h := hH.re_dotProduct_nonneg (WithLp.ofLp (v a))
  rw [← LCHS.inner_toEuclideanCLM_self] at h
  change 0 ≤ RCLike.re ⟪v a, mv H (v a)⟫_ℂ at h
  rw [hv a, inner_smul_right, orthonormal_iff_ite.1 v.orthonormal a a, if_pos rfl, mul_one] at h
  simpa using h

theorem psdRecovery_holds (ι : Type) [Fintype ι] [DecidableEq ι] : PSDRecovery ι := by
  intro H v lam u₀ t p hH hv ht hp
  have hl : ∀ a, (0 : ℝ) ≤ lam a := lam_nonneg_of_posSemidef hH hv
  exact (recovery_of_range hv u₀ hl ht (by simpa using hp)).2

end

end QCertBench.SCHROD
