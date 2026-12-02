import QCertBench.CAUCHY.Basic

/-!
# CAUCHY: the main theorem

`statement : Statement m n ι`. The scalar forms come from `grid_core`, the matrix forms by applying
them to each entry, and the resolvent forms from the scalar formula on each eigenvalue, since the
resolvent of a Hermitian matrix is diagonal in its eigenbasis.
-/

namespace QCertBench.CAUCHY

open MeasureTheory Set Filter
open scoped Topology Interval

/-! ### Scalar forms -/

/-- Wedhorn Thm 4.11(1) for homotopic paths. -/
theorem pathIntegral_homotopic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ} (h₀ : IsPiecewiseC1 γ₀ a b)
    (h₁ : IsPiecewiseC1 γ₁ a b) (h : Homotopic U a b γ₀ γ₁) :
    pathIntegral γ₀ a b f = pathIntegral γ₁ a b f := by
  obtain ⟨_, _, H, ⟨hc, hm, he⟩, hs⟩ := h
  refine grid_core hU hf h₀.reg.le hc hm ?_ h₀.reg h₁.reg (fun t ht => (he t ht).1)
    fun t ht => (he t ht).2
  intro s hs1 s' hs2
  rw [(hs s hs1).1, (hs s' hs2).1, (hs s hs1).2, (hs s' hs2).2, seg_self, seg_self]

/-- Wedhorn Thm 4.11(1) for loop-homotopic loops. -/
theorem pathIntegral_loopHomotopic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {a b : ℝ} {γ₀ γ₁ : ℝ → ℂ} (h₀ : IsPiecewiseC1 γ₀ a b)
    (h₁ : IsPiecewiseC1 γ₁ a b) (h : LoopHomotopic U a b γ₀ γ₁) :
    pathIntegral γ₀ a b f = pathIntegral γ₁ a b f := by
  obtain ⟨_, _, H, ⟨hc, hm, he⟩, hs⟩ := h
  refine grid_core hU hf h₀.reg.le hc hm ?_ h₀.reg h₁.reg (fun t ht => (he t ht).1)
    fun t ht => (he t ht).2
  intro s hs1 s' hs2
  rw [hs s hs1, hs s' hs2]

/-- A contour that contracts inside `U` has integral `0`. -/
theorem pathIntegral_nullHomotopic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {a b : ℝ} {γ : ℝ → ℂ} (h : IsPiecewiseC1 γ a b)
    (hn : NullHomotopic U a b γ) : pathIntegral γ a b f = 0 := by
  obtain ⟨c, hc⟩ := hn
  rw [pathIntegral_loopHomotopic hU hf h (.piece h.reg.le contDiffOn_const) hc]
  simp [pathIntegral]

/-- A null-homotopic contour lies in `U`. -/
theorem NullHomotopic.mem {U : Set ℂ} {a b : ℝ} {γ : ℝ → ℂ} (hn : NullHomotopic U a b γ) {t : ℝ}
    (ht : t ∈ Icc a b) : γ t ∈ U := by
  obtain ⟨c, _, _, H, ⟨_, hm, he⟩, _⟩ := hn
  rw [← (he t ht).1]
  exact hm t ht 0 (by simp)

/-- Wedhorn Rem. 3.9: a closed contour contracts along the segments to a star center. -/
theorem nullHomotopic_of_star {U : Set ℂ} {a b : ℝ} {γ : ℝ → ℂ} (h : IsPiecewiseC1 γ a b)
    (hl : γ a = γ b) {c : ℂ} (hs : ∀ t ∈ Icc a b, segment ℝ c (γ t) ⊆ U) :
    NullHomotopic U a b γ := by
  refine ⟨c, hl, rfl, fun t s => γ t + s * (c - γ t), ⟨?_, ?_, ?_⟩, ?_⟩
  · have hγ : ContinuousOn (fun p : ℝ × ℝ => γ p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
      h.reg.cont.comp continuousOn_fst fun p hp => hp.1
    have hs : ContinuousOn (fun p : ℝ × ℝ => (p.2 : ℂ)) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    exact hγ.add (hs.mul (continuousOn_const.sub hγ))
  · intro t ht s hs'
    refine hs t ht ⟨s, 1 - s, hs'.1, sub_nonneg.2 hs'.2, by ring, ?_⟩
    simp only [Complex.real_smul]
    push_cast
    ring
  · intro t _
    simp
  · intro s _
    simp [hl]

/-- ALL23 (S3) for a scalar function: both sides are the same difference of a primitive. -/
theorem pathIntegral_halfDisc {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {R : ℝ} (hR : 0 < R) (hsub : {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} ⊆ U) :
    pathIntegral (fun t : ℝ => (t : ℂ) * Complex.I) (-R) R f =
      pathIntegral (circleMap 0 R) (-(Real.pi / 2)) (Real.pi / 2) f := by
  set K : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} with hK
  have hKeq : K = {z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall 0 R := by
    ext z
    simp [hK]
  have hKconv : Convex ℝ K := by
    rw [hKeq]
    exact (convex_halfSpace_re_ge 0).inter (convex_closedBall 0 R)
  have hKcomp : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ ?_
    · rw [hKeq]
      exact (isClosed_le continuous_const Complex.continuous_re).inter Metric.isClosed_closedBall
    · rw [hKeq]
      exact inter_subset_right
  obtain ⟨δ, hδ, hth⟩ := hKcomp.exists_thickening_subset_open hU hsub
  have hVo : IsOpen (Metric.thickening δ K) := Metric.isOpen_thickening
  obtain ⟨g, hg⟩ := exists_primitive (hKconv.thickening δ) hVo (hf.mono hth)
  have hfc : ContinuousOn f (Metric.thickening δ K) := hf.continuousOn.mono hth
  have hin : ∀ z ∈ K, z ∈ Metric.thickening δ K := fun z hz => Metric.self_subset_thickening hδ K hz
  have hline : Reg (fun t : ℝ => (t : ℂ) * Complex.I) (-R) R := by
    refine Reg.of_contDiffOn (by linarith) (ContDiff.contDiffOn ?_)
    exact (Complex.ofRealCLM.contDiff).mul contDiff_const
  have hpi := Real.pi_pos
  have harc : Reg (circleMap 0 R) (-(Real.pi / 2)) (Real.pi / 2) :=
    Reg.of_contDiffOn (by linarith) (contDiff_circleMap 0 R).contDiffOn
  have h1 := hline.ftc le_rfl (by linarith) le_rfl hVo hfc hg (fun t ht => hin _ (by
    refine ⟨by simp, ?_⟩
    simpa [abs_le] using ht))
  have h2 := harc.ftc le_rfl (by linarith) le_rfl hVo hfc hg (fun θ hθ => hin _ (by
    refine ⟨?_, by simp [abs_of_pos hR]⟩
    have : (circleMap 0 R θ).re = R * Real.cos θ := by
      simp [circleMap, Complex.exp_ofReal_mul_I_re]
    rw [this]
    exact mul_nonneg hR.le (Real.cos_nonneg_of_mem_Icc hθ)))
  have ea : circleMap 0 R (-(Real.pi / 2)) = ((-R : ℝ) : ℂ) * Complex.I := by
    rw [← neg_div, circleMap_neg_pi_div_two]
    push_cast
    ring
  have eb : circleMap 0 R (Real.pi / 2) = (R : ℂ) * Complex.I := by
    rw [circleMap_pi_div_two]
    ring
  simp only [pathIntegral]
  rw [h1, h2, ea, eb]

/-- The scalar formula with the winding number, for every point off the contour. A point outside
`U` contributes `0` on both sides. -/
theorem pathIntegral_sub_inv {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {a b : ℝ} {γ : ℝ → ℂ} (h : IsPiecewiseC1 γ a b)
    (hn : NullHomotopic U a b γ) {w : ℂ} (hw : ∀ t ∈ Icc a b, γ t ≠ w) :
    pathIntegral γ a b (fun z => f z * (z - w)⁻¹) =
      pathIntegral γ a b (fun z => (z - w)⁻¹) * f w := by
  by_cases hwU : w ∈ U
  · have hd : DifferentiableOn ℂ (dslope f w) U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds hwU)).2 hf
    have h0 := pathIntegral_nullHomotopic hU hd h hn
    have hr := h.reg
    have hmem : ∀ t ∈ Icc a b, γ t ∈ U := fun t ht => hn.mem ht
    have hc1 : ContinuousOn (fun t => dslope f w (γ t)) (Icc a b) :=
      hd.continuousOn.comp hr.cont hmem
    have hc2 : ContinuousOn (fun t => (γ t - w)⁻¹) (Icc a b) :=
      (hr.cont.sub continuousOn_const).inv₀ fun t ht => sub_ne_zero.2 (hw t ht)
    have hi1 := hr.integrable_mul hc1 le_rfl hr.le le_rfl
    have hi2 := hr.integrable_mul hc2 le_rfl hr.le le_rfl
    have hsplit : ∫ t in a..b, f (γ t) * (γ t - w)⁻¹ * deriv γ t =
        ∫ t in a..b, (dslope f w (γ t) * deriv γ t + f w * ((γ t - w)⁻¹ * deriv γ t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Icc a b := by rwa [uIcc_of_le hr.le] at ht
      have hne : γ t - w ≠ 0 := sub_ne_zero.2 (hw t ht')
      have hne' : γ t ≠ w := hw t ht'
      simp only [dslope_of_ne f hne', slope_def_field]
      field_simp
      ring
    simp only [pathIntegral] at h0 ⊢
    rw [hsplit, intervalIntegral.integral_add hi1 (hi2.const_mul _), h0, zero_add,
      intervalIntegral.integral_const_mul, mul_comm]
  · have hdi : DifferentiableOn ℂ (fun z => (z - w)⁻¹) U := fun z hz =>
      ((differentiableAt_id.sub_const w).inv
        (sub_ne_zero.2 fun e => hwU (e ▸ hz))).differentiableWithinAt
    have hfm : DifferentiableOn ℂ (fun z => f z * (z - w)⁻¹) U := hf.mul hdi
    rw [pathIntegral_nullHomotopic hU hfm h hn, pathIntegral_nullHomotopic hU hdi h hn, zero_mul]

/-! ### Functions of a Hermitian matrix -/

section Herm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

theorem hermFun_congr (hH : H.IsHermitian) {g g' : ℂ → ℂ}
    (h : ∀ j, g (hH.eigenvalues j : ℂ) = g' (hH.eigenvalues j : ℂ)) :
    hermFun hH g = hermFun hH g' := by
  simp only [hermFun, h]

theorem hermFun_mul (hH : H.IsHermitian) (g g' : ℂ → ℂ) :
    hermFun hH g * hermFun hH g' = hermFun hH fun u => g u * g' u := by
  have hU : star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  simp only [hermFun]
  calc _ = (hH.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun j => g (hH.eigenvalues j : ℂ)) *
        (star (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (hH.eigenvectorUnitary : Matrix ι ι ℂ)) *
        Matrix.diagonal (fun j => g' (hH.eigenvalues j : ℂ)) * star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc (hH.eigenvectorUnitary : Matrix ι ι ℂ),
          Matrix.diagonal_mul_diagonal]

theorem hermFun_const (hH : H.IsHermitian) (z : ℂ) :
    hermFun hH (fun _ => z) = z • (1 : Matrix ι ι ℂ) := by
  have hdz : Matrix.diagonal (fun _ : ι => z) = z • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [← hermFun_one hH]
  simp only [hermFun]
  rw [hdz, Matrix.diagonal_one, Matrix.mul_smul, Matrix.smul_mul]

theorem hermFun_sub (hH : H.IsHermitian) (g g' : ℂ → ℂ) :
    hermFun hH (fun u => g u - g' u) = hermFun hH g - hermFun hH g' := by
  have hd : Matrix.diagonal (fun j => g (hH.eigenvalues j : ℂ) - g' (hH.eigenvalues j : ℂ)) =
      Matrix.diagonal (fun j => g (hH.eigenvalues j : ℂ)) -
        Matrix.diagonal (fun j => g' (hH.eigenvalues j : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  simp only [hermFun]
  rw [hd, Matrix.mul_sub, Matrix.sub_mul]

theorem hermFun_sub_id (hH : H.IsHermitian) (z : ℂ) :
    z • (1 : Matrix ι ι ℂ) - H = hermFun hH fun u => z - u := by
  rw [hermFun_sub hH (fun _ => z) (fun u => u), hermFun_const, hermFun_id]

/-- The resolvent is diagonal
 in the eigenbasis. -/
theorem resolvent_eq (hH : H.IsHermitian) {z : ℂ} (hz : ∀ j, z ≠ (hH.eigenvalues j : ℂ)) :
    (z • (1 : Matrix ι ι ℂ) - H)⁻¹ = hermFun hH fun u => (z - u)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [hermFun_sub_id hH, hermFun_mul, ← hermFun_one hH]
  exact hermFun_congr hH fun j => mul_inv_cancel₀ (sub_ne_zero.2 (hz j))

/-- `g(H) = ∑ₖ g(λₖ) |uₖ⟩⟨uₖ|`, entry by entry. -/
theorem hermFun_apply (hH : H.IsHermitian) (g : ℂ → ℂ) (i j : ι) :
    hermFun hH g i j =
      ∑ k, ((hH.eigenvectorUnitary : Matrix ι ι ℂ) i k *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) k j) * g (hH.eigenvalues k : ℂ) := by
  rw [hermFun, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Each eigenvalue contributes its winding number (`ResidueForm`). -/
theorem residueForm_apply (hH : H.IsHermitian) {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {a b : ℝ} {γ : ℝ → ℂ} (h : IsPiecewiseC1 γ a b)
    (hn : NullHomotopic U a b γ) (hs : ∀ t ∈ Icc a b, ∀ j, γ t ≠ (hH.eigenvalues j : ℂ)) :
    resolventIntegral H γ a b f = hermFun hH fun u => windingNumber γ a b u * f u := by
  have hr := h.reg
  ext i j
  rw [hermFun_apply]
  simp only [resolventIntegral, Matrix.smul_apply, smul_eq_mul, matrixPathIntegral, Matrix.of_apply,
    pathIntegral]
  set c : ι → ℂ := fun k => (hH.eigenvectorUnitary : Matrix ι ι ℂ) i k *
    star (hH.eigenvectorUnitary : Matrix ι ι ℂ) k j with hc
  have hmem : ∀ t ∈ Icc a b, γ t ∈ U := fun t ht => hn.mem ht
  have hcf : ContinuousOn (fun t => f (γ t)) (Icc a b) := hf.continuousOn.comp hr.cont hmem
  have hintk : ∀ k, IntervalIntegrable
      (fun t => f (γ t) * (γ t - (hH.eigenvalues k : ℂ))⁻¹ * deriv γ t) volume a b := fun k =>
    hr.integrable_mul (hcf.mul ((hr.cont.sub continuousOn_const).inv₀ fun t ht =>
      sub_ne_zero.2 (hs t ht k))) le_rfl hr.le le_rfl
  have hentry : ∫ t in a..b, f (γ t) * (γ t • (1 : Matrix ι ι ℂ) - H)⁻¹ i j * deriv γ t =
      ∑ k, c k * ∫ t in a..b, f (γ t) * (γ t - (hH.eigenvalues k : ℂ))⁻¹ * deriv γ t := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun k _ => (hintk k).const_mul (c k)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have ht' : t ∈ Icc a b := by rwa [uIcc_of_le hr.le] at ht
    rw [resolvent_eq hH (hs t ht'), hermFun_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc]
    ring
  rw [hentry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := pathIntegral_sub_inv hU hf h hn (w := (hH.eigenvalues k : ℂ)) fun t ht => hs t ht k
  simp only [pathIntegral] at hk
  simp only [windingNumber, pathIntegral]
  rw [hk]
  ring

end Herm

/-! ### The matrix forms: the main theorem -/

section Statement

variable {m n : Type*}

theorem homotopyInvariance : HomotopyInvariance m n := by
  intro U hU F hF a b γ₀ γ₁ h₀ h₁ h
  ext i j
  exact pathIntegral_homotopic hU (hF i j).differentiableOn h₀ h₁ h

theorem loopHomotopyInvariance : LoopHomotopyInvariance m n := by
  intro U hU F hF a b γ₀ γ₁ h₀ h₁ h
  ext i j
  exact pathIntegral_loopHomotopic hU (hF i j).differentiableOn h₀ h₁ h

theorem nullHomotopicVanishes : NullHomotopicVanishes m n := by
  intro U hU F hF a b γ h hn
  ext i j
  exact pathIntegral_nullHomotopic hU (hF i j).differentiableOn h hn

theorem starShapedVanishes : StarShapedVanishes m n := by
  intro U hU F hF a b γ h hl c hs
  exact nullHomotopicVanishes U hU F hF a b γ h (nullHomotopic_of_star h hl hs)

theorem rectangle : Rectangle m n := by
  intro U _ F hF z w hsub i j
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (fun u => F u i j) z w
    ((hF i j).differentiableOn.mono hsub)
  simpa only [smul_eq_mul] using this

theorem disc : Disc m n := by
  intro U hU F hF c R hR hsub
  exact nullHomotopicVanishes U hU F hF _ _ _ (isPiecewiseC1_circle c R)
    (nullHomotopic_circle hR hsub)

theorem halfDisc : HalfDisc m n := by
  intro U hU F hF R hR hsub
  ext i j
  exact pathIntegral_halfDisc hU (hF i j).differentiableOn hR hsub

theorem scalarFormula : ScalarFormula := by
  intro U hU f hf a b γ h hn w _ hw
  rw [pathIntegral_sub_inv hU hf.differentiableOn h hn hw, windingNumber, mul_assoc]
  ring

theorem circleWinding : CircleWinding := fun _ _ _ hw => windingNumber_circle hw

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem residueForm : ResidueForm ι := by
  intro H hH U hU f hf a b γ h hn hs
  exact residueForm_apply hH hU hf.differentiableOn h hn hs

theorem resolventFormula : ResolventFormula ι := by
  intro H hH U hU f hf a b γ h hn hs hw
  rw [residueForm H hH U hU f hf a b γ h hn hs]
  exact hermFun_congr hH fun j => by rw [hw j, one_mul]

theorem circleFormula : CircleFormula ι := by
  intro H hH U hU f hf c R hR hsub hball
  refine resolventFormula H hH U hU f hf 0 (2 * Real.pi) _ (isPiecewiseC1_circle c R)
    (nullHomotopic_circle hR.le hsub) ?_ fun j => windingNumber_circle (hball j)
  intro t _ j e
  have h1 := hball j
  rw [← e, Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
    abs_of_pos hR] at h1
  exact lt_irrefl _ h1

/-- **Item `CAUCHY`.** See `Statement.lean` and `items/CAUCHY/ITEM.md`. -/
theorem statement : Statement m n ι :=
  ⟨homotopyInvariance, loopHomotopyInvariance, nullHomotopicVanishes, starShapedVanishes, rectangle,
    disc, halfDisc, scalarFormula, circleWinding, residueForm, resolventFormula, circleFormula⟩

end Statement

end QCertBench.CAUCHY
