import QCertBench.QHDCONVEX.Statement

/-!
# QHDCONVEX: non-vacuity

* **The Gaussian instance, in every dimension `d`.** `f(x) = |x|²`, `x* = 0`, `α = 0`, `γ_t = t`,
  `β_t = −log 2 − 2t` (so `γ̇ = 1 = e^{α}` and `β̇ = −2 ≤ e^{α}`: (A.25)), and
  `Ψ_t(x) = π^{−d/4} e^{−|x|²/2} e^{iθ_t}` with `θ_t = (d/2)(e^{−t} − 1)`. Here `e^{α+β+γ} = e^{α−γ}/2`,
  so `−½e^{α−γ}∇²Ψ + e^{α+β+γ}|x|²Ψ = (d/2)e^{−t}Ψ` and `Ψ` solves the QHD equation exactly. All the
  hypotheses of Theorem 1 hold at once (`qhd_hyps`): (H1) by computing `∂_jΨ = −x_jΨ` and
  `∇²Ψ = (|x|² − d)Ψ`; (H2) by Gaussian domination; (H3) because every moment is constant in `t`,
  `⟨(x̂ − x*)·p̂ − id/2⟩ = ⟨i[f, p̂²]⟩ = 0`, and `e^{α−γ}⟨p̂²⟩ = e^{α+β+γ}⟨x̂·∇f⟩` (both sides are
  `e^{−t}⟨|x|²⟩`); and `⟨1⟩_0 = 1` by `∫e^{−|x|²} = π^{d/2}`.
* **The canonical commutation relation** `x̂p̂ − p̂x̂ = i` holds for `x̂ = X·` and `p̂ = −i d/dX` on
  `ℂ[X]` (`ccr`), so the hypotheses of `Lemma2` (and of `Lemma2Dim` for `d = 1`) can hold.
* `Lemma1`'s hypotheses hold for the zero operators (`lemma1_hyps`).
-/

namespace QCertBench.QHDCONVEX

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-! ## The Gaussian instance -/

/-- `f(x) = |x|²`. -/
def gf (d : ℕ) : Rd d → ℝ := fun x => ‖x‖ ^ 2

/-- `α_t = 0`. -/
def gα : ℝ → ℝ := fun _ => 0

/-- `β_t = −log 2 − 2t`. -/
def gβ : ℝ → ℝ := fun t => -Real.log 2 - 2 * t

/-- `γ_t = t`. -/
def gγ : ℝ → ℝ := fun t => t

/-- The normalization `π^{−d/4}`. -/
def gc (d : ℕ) : ℝ := Real.pi ^ (-(d : ℝ) / 4)

/-- The phase `θ_t = (d/2)(e^{−t} − 1)`. -/
def gθ (d : ℕ) (t : ℝ) : ℝ := (d / 2 : ℝ) * (Real.exp (-t) - 1)

/-- The profile `π^{−d/4} e^{−|x|²/2}`. -/
def gg (d : ℕ) (x : Rd d) : ℝ := gc d * Real.exp (-(1 / 2) * ‖x‖ ^ 2)

/-- `Ψ_t(x) = π^{−d/4} e^{−|x|²/2} e^{iθ_t}`. -/
def gΨ (d : ℕ) : ℝ → Rd d → ℂ := fun t x => (gg d x : ℂ) * cexp ((gθ d t : ℂ) * I)

variable {d : ℕ}

lemma gc_pos : 0 < gc d := Real.rpow_pos_of_pos Real.pi_pos _

lemma gg_nonneg (x : Rd d) : 0 ≤ gg d x := mul_nonneg gc_pos.le (Real.exp_pos _).le

lemma norm_gΨ (t : ℝ) (x : Rd d) : ‖gΨ d t x‖ = gg d x := by
  rw [gΨ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (gg_nonneg x)]

lemma gg_sq (x : Rd d) : gg d x ^ 2 = gc d ^ 2 * Real.exp (-(‖x‖ ^ 2)) := by
  rw [gg, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

lemma norm_gΨ_sq (t : ℝ) (x : Rd d) : ‖gΨ d t x‖ ^ 2 = gc d ^ 2 * Real.exp (-(‖x‖ ^ 2)) := by
  rw [norm_gΨ, gg_sq]

/-! ### Derivatives in `x` -/

lemma hasFDerivAt_gg (x : Rd d) :
    HasFDerivAt (gg d) (gg d x • (-(innerSL ℝ x))) x := by
  have h2 := (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2) : ℝ)).exp).const_mul
    (gc d)
  have e : gg d x • (-(innerSL ℝ x)) =
      gc d • (Real.exp (-(1 / 2) * ‖x‖ ^ 2) • ((-(1 / 2) : ℝ) • (2 • innerSL ℝ x))) := by
    ext v
    simp [gg]
    ring
  rw [e]
  exact h2

/-- The derivative of `Ψ_t` applied to `v`: `−⟨x, v⟩Ψ_t(x)`. -/
lemma deriv_gΨ_apply (t : ℝ) (x v : Rd d) :
    (cexp ((gθ d t : ℂ) * I) • (ofRealCLM.comp (gg d x • (-(innerSL ℝ x))))) v =
      -((⟪x, v⟫_ℝ : ℝ) : ℂ) * gΨ d t x := by
  simp [gΨ]
  ring

lemma hasFDerivAt_gΨ (t : ℝ) (x : Rd d) :
    HasFDerivAt (gΨ d t)
      (cexp ((gθ d t : ℂ) * I) • (ofRealCLM.comp (gg d x • (-(innerSL ℝ x))))) x := by
  have h := (ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_gg x)).mul_const (cexp ((gθ d t : ℂ) * I))
  exact h

lemma pd_gΨ (t : ℝ) (x : Rd d) (j : Fin d) : pd (gΨ d t) x j = -(x j : ℂ) * gΨ d t x := by
  rw [pd, (hasFDerivAt_gΨ t x).fderiv, deriv_gΨ_apply, EuclideanSpace.inner_single_right]
  simp

lemma pd_gΨ_fun (t : ℝ) (j : Fin d) :
    (fun y => pd (gΨ d t) y j) = fun y => -((y j : ℝ) : ℂ) * gΨ d t y := by
  funext y
  exact pd_gΨ t y j

lemma hasFDerivAt_coord (j : Fin d) (x : Rd d) :
    HasFDerivAt (fun y : Rd d => ((y j : ℝ) : ℂ)) (ofRealCLM.comp (EuclideanSpace.proj j)) x :=
  ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj j : Rd d →L[ℝ] ℝ).hasFDerivAt

lemma second_gΨ (t : ℝ) (x : Rd d) (j : Fin d) :
    fderiv ℝ (fun y => pd (gΨ d t) y j) x (EuclideanSpace.single j 1) =
      ((x j : ℂ) ^ 2 - 1) * gΨ d t x := by
  rw [pd_gΨ_fun]
  have h : HasFDerivAt (fun y => -((y j : ℝ) : ℂ) * gΨ d t y) _ x :=
    ((hasFDerivAt_coord j x).neg).mul (hasFDerivAt_gΨ t x)
  rw [h.fderiv]
  have h1 := deriv_gΨ_apply t x (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right] at h1
  rw [add_apply, smul_apply, h1, smul_apply, neg_apply, ContinuousLinearMap.comp_apply]
  simp
  ring

lemma sum_sq_coord (x : Rd d) : ∑ j, (x j : ℝ) ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma lap_gΨ (t : ℝ) (x : Rd d) : lap (gΨ d t) x = ((‖x‖ ^ 2 : ℝ) - d) * gΨ d t x := by
  rw [lap]
  simp only [second_gΨ]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]
  have : ∑ j : Fin d, ((x j : ℂ)) ^ 2 = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← sum_sq_coord]
    push_cast
    rfl
  rw [this]
  simp

/-! ### (H1): the Schrödinger equation -/

lemma kin_g (t : ℝ) : kin gα gγ t = Real.exp (-t) := by
  simp [kin, gα, gγ]

lemma pot_g (t : ℝ) : pot gα gβ gγ t = Real.exp (-t) / 2 := by
  rw [pot, gα, gβ, gγ]
  rw [show (0 : ℝ) + (-Real.log 2 - 2 * t) + t = -t - Real.log 2 by ring, Real.exp_sub,
    Real.exp_log two_pos]

lemma hasDerivAt_gθ (t : ℝ) : HasDerivAt (gθ d) (-(d / 2 : ℝ) * Real.exp (-t)) t := by
  have h : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    have := (hasDerivAt_neg t).exp
    convert this using 1
    ring
  have h2 := (h.sub_const 1).const_mul (d / 2 : ℝ)
  unfold gθ
  convert h2 using 1
  ring

lemma schrodinger_g (t : ℝ) (x : Rd d) :
    HasDerivAt (fun s => gΨ d s x) (-I * qhdAct (gf d) gα gβ gγ t (gΨ d t) x) t := by
  have hθ := (hasDerivAt_gθ (d := d) t).ofReal_comp
  have h : HasDerivAt (fun s => gΨ d s x) _ t := ((hθ.mul_const I).cexp).const_mul ((gg d x : ℂ))
  have hq : qhdAct (gf d) gα gβ gγ t (gΨ d t) x =
      ((d : ℂ) / 2 * Real.exp (-t)) * ((gg d x : ℂ) * cexp ((gθ d t : ℂ) * I)) := by
    unfold qhdAct
    rw [lap_gΨ, kin_g, pot_g]
    simp only [gf, gΨ]
    push_cast
    ring
  rw [hq]
  convert h using 1
  push_cast
  ring

lemma contDiff_gg : ContDiff ℝ 2 (gg d) := by
  unfold gg
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_norm_sq ℝ)).exp)

lemma contDiff_gΨ (t : ℝ) : ContDiff ℝ 2 (gΨ d t) :=
  (ofRealCLM.contDiff.comp contDiff_gg).mul contDiff_const

lemma solves_g : SolvesQHD (gf d) gα gβ gγ (gΨ d) :=
  ⟨fun t _ => contDiff_gΨ t, fun t _ x => schrodinger_g t x⟩

/-! ### (H2): finite moments -/

lemma integrable_gauss {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Rd d => Real.exp (-b * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Rd d)
    (show 0 < (b : ℂ).re by simpa using hb) 0 0
  refine h.norm.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [zero_mul, add_zero]
  rw [show -(b : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-b * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]

lemma weight_le (y : ℝ) : y * Real.exp (-y) ≤ 2 * Real.exp (-(y / 2)) := by
  have h1 := Real.add_one_le_exp (y / 2)
  have h2 : y ≤ 2 * Real.exp (y / 2) := by linarith
  have h5 : 0 < Real.exp (-(y / 2)) := Real.exp_pos _
  have hA : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hB : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : y * Real.exp (-(y / 2)) ≤ 2 * Real.exp (y / 2) * Real.exp (-(y / 2)) :=
    mul_le_mul_of_nonneg_right h2 h5.le
  rw [mul_assoc, hA, mul_one] at h3
  rw [hB]
  calc y * (Real.exp (-(y / 2)) * Real.exp (-(y / 2)))
      = (y * Real.exp (-(y / 2))) * Real.exp (-(y / 2)) := by ring
    _ ≤ 2 * Real.exp (-(y / 2)) := mul_le_mul_of_nonneg_right h3 h5.le

lemma continuous_gΨ (t : ℝ) : Continuous (gΨ d t) := (contDiff_gΨ t).continuous

lemma integrable_normSq (t : ℝ) : Integrable (fun x : Rd d => ‖gΨ d t x‖ ^ 2) := by
  have h := (integrable_gauss (d := d) one_pos).const_mul (gc d ^ 2)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_gΨ_sq, neg_mul, one_mul]

lemma integrable_weighted (t : ℝ) (c : ℝ) :
    Integrable (fun x : Rd d => c * (‖x‖ ^ 2 * ‖gΨ d t x‖ ^ 2)) := by
  refine Integrable.const_mul ?_ c
  have hdom := (integrable_gauss (d := d) (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul
    (2 * gc d ^ 2)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_norm.pow 2).mul ((continuous_gΨ t).norm.pow 2)).aestronglyMeasurable
  · rw [norm_gΨ_sq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hw := weight_le (‖x‖ ^ 2)
    have hc : 0 ≤ gc d ^ 2 := by positivity
    calc ‖x‖ ^ 2 * (gc d ^ 2 * Real.exp (-‖x‖ ^ 2))
        = gc d ^ 2 * (‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) := by ring
      _ ≤ gc d ^ 2 * (2 * Real.exp (-(‖x‖ ^ 2 / 2))) := mul_le_mul_of_nonneg_left hw hc
      _ = 2 * gc d ^ 2 * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by ring_nf

lemma norm_pd_gΨ_sq (t : ℝ) (x : Rd d) (j : Fin d) :
    ‖pd (gΨ d t) x j‖ ^ 2 = (x j) ^ 2 * ‖gΨ d t x‖ ^ 2 := by
  rw [pd_gΨ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma coord_sq_le (x : Rd d) (j : Fin d) : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← sum_sq_coord]
  exact Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)

lemma fderiv_gf (x v : Rd d) : fderiv ℝ (gf d) x v = 2 * ⟪x, v⟫_ℝ := by
  unfold gf
  rw [fderiv_norm_sq_apply]
  simp

lemma finite_g : FiniteMoments (gf d) 0 (gΨ d) := by
  refine ⟨fun t _ => integrable_normSq t, fun t _ j => ?_, fun t _ => ?_, fun t _ => ?_,
    fun t _ => ?_⟩
  · refine (integrable_weighted (d := d) t 1).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · have hc : Continuous (fun x => pd (gΨ d t) x j) := by
        rw [pd_gΨ_fun]
        exact (continuous_ofReal.comp ((EuclideanSpace.proj j : Rd d →L[ℝ] ℝ).continuous)).neg.mul
          (continuous_gΨ t)
      exact (hc.norm.pow 2).aestronglyMeasurable
    · rw [norm_pd_gΨ_sq, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
      exact mul_le_mul_of_nonneg_right (coord_sq_le x j) (by positivity)
  · simpa using integrable_weighted (d := d) t 1
  · simpa [gf] using integrable_weighted (d := d) t 1
  · refine (integrable_weighted (d := d) t 2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [sub_zero, fderiv_gf, real_inner_self_eq_norm_sq]
    ring

/-! ### (H3): the moments are constant -/

lemma im_conj_mul_pd (t : ℝ) (x : Rd d) (j : Fin d) :
    (conj (gΨ d t x) * pd (gΨ d t) x j).im = 0 := by
  rw [pd_gΨ, show conj (gΨ d t x) * (-(x j : ℂ) * gΨ d t x) =
    -(x j : ℂ) * (conj (gΨ d t x) * gΨ d t x) by ring, Complex.conj_mul']
  simp [← ofReal_pow]

lemma momN_g (t : ℝ) : momN (gΨ d) t = momN (gΨ d) 0 := by
  simp only [momN, norm_gΨ]

lemma momQ_g (t : ℝ) : momQ 0 (gΨ d) t = momQ 0 (gΨ d) 0 := by
  simp only [momQ, norm_gΨ]

lemma momD_g (t : ℝ) : momD 0 (gΨ d) t = 0 := by
  simp only [momD, im_conj_mul_pd, mul_zero, Finset.sum_const_zero, integral_zero]

lemma momP_g (t : ℝ) : momP (gΨ d) t = ∫ x, ‖x‖ ^ 2 * gg d x ^ 2 := by
  rw [momP]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_pd_gΨ_sq, norm_gΨ]
  rw [← Finset.sum_mul, sum_sq_coord]

lemma momF_g (t : ℝ) : momF (gf d) 0 (gΨ d) t = momF (gf d) 0 (gΨ d) 0 := by
  simp only [momF, norm_gΨ]

lemma momG_g (t : ℝ) : momG (gf d) 0 (gΨ d) t = 2 * ∫ x, ‖x‖ ^ 2 * gg d x ^ 2 := by
  rw [momG, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [sub_zero, fderiv_gf, real_inner_self_eq_norm_sq, norm_gΨ]
  ring

lemma momK_g (t : ℝ) : momK (gf d) (gΨ d) t = 0 := by
  simp only [momK, im_conj_mul_pd, mul_zero, Finset.sum_const_zero, integral_zero]

lemma const_fun {g : ℝ → ℝ} (h : ∀ t, g t = g 0) : g = fun _ => g 0 := funext h

lemma ehrenfest_g : EhrenfestIdentities (gf d) 0 gα gβ gγ (gΨ d) := by
  have hN := const_fun (momN_g (d := d))
  have hQ := const_fun (momQ_g (d := d))
  have hD : momD 0 (gΨ d) = fun _ => 0 := funext momD_g
  have hP : momP (gΨ d) = fun _ => ∫ x, ‖x‖ ^ 2 * gg d x ^ 2 := funext momP_g
  have hF := const_fun (momF_g (d := d))
  refine ⟨?_, ?_, ?_, ?_, ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_, fun t _ => ?_,
    fun t _ => ?_⟩
  · rw [hN]; exact continuousOn_const
  · rw [hQ]; exact continuousOn_const
  · rw [hD]; exact continuousOn_const
  · rw [hP]; exact continuousOn_const
  · rw [hF]; exact continuousOn_const
  · rw [hN]; exact hasDerivAt_const _ _
  · rw [hQ, momD_g, mul_zero]; exact hasDerivAt_const _ _
  · rw [hD, momP_g, momG_g, kin_g, pot_g]
    convert hasDerivAt_const t (0 : ℝ) using 1
    ring
  · rw [hP, momK_g, mul_zero]; exact hasDerivAt_const _ _
  · rw [hF, momK_g, mul_zero]; exact hasDerivAt_const _ _

/-! ### The objective, the parameters, the normalization -/

lemma objective_g : IsObjective (gf d) 0 := by
  have hconv : ConvexOn ℝ Set.univ (gf d) := by
    have h := (convexOn_univ_norm (E := Rd d)).pow (fun x _ => norm_nonneg x) 2
    convert h using 1
    funext x
    simp [gf]
  have hmin : IsMinOn (gf d) Set.univ 0 := fun y _ => by
    show gf d 0 ≤ gf d y
    simp only [gf, norm_zero]
    nlinarith [norm_nonneg y]
  refine ⟨contDiff_norm_sq ℝ, hconv, hmin.isLocalMin Filter.univ_mem, fun y hy => ?_⟩
  have h := IsMinOn.of_isLocalMin_of_convex_univ hy hconv 0
  simp only [gf, norm_zero] at h
  have : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
  exact norm_eq_zero.1 this

lemma scaling_g : IdealScaling gα gβ gγ := by
  have hβ : ∀ t, HasDerivAt gβ (-2) t := fun t => by
    unfold gβ
    simpa using ((hasDerivAt_id t).const_mul 2).const_sub (-Real.log 2)
  have hγ : ∀ t, HasDerivAt gγ 1 t := fun t => hasDerivAt_id t
  refine ⟨fun t _ => (hβ t).differentiableAt, fun t _ => (hγ t).differentiableAt,
    fun t _ => ?_, fun t _ => ?_⟩
  · rw [(hβ t).deriv, gα, Real.exp_zero]; norm_num
  · rw [(hγ t).deriv, gα, Real.exp_zero]

lemma normalized_g : momN (gΨ d) 0 = 1 := by
  rw [momN]
  simp only [norm_gΨ_sq]
  rw [integral_const_mul]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Rd d) one_pos
  simp only [neg_mul, one_mul, div_one, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [h, gc, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_add Real.pi_pos]
  norm_num
  ring_nf
  exact Real.rpow_zero _

/-- **All hypotheses of Theorem 1 hold together** for the Gaussian instance, in every
dimension `d`. -/
theorem qhd_hyps : Hypotheses (gf d) 0 gα gβ gγ (gΨ d) :=
  ⟨objective_g, scaling_g, solves_g, finite_g, ehrenfest_g, normalized_g⟩

/-! ## The canonical commutation relation on `ℂ[X]` -/

/-- `x̂ = X·` on `ℂ[X]`. -/
def ccrX : Module.End ℂ (Polynomial ℂ) := LinearMap.mulLeft ℂ Polynomial.X

/-- `p̂ = −i d/dX` on `ℂ[X]`. -/
def ccrP : Module.End ℂ (Polynomial ℂ) := (-I) • Polynomial.derivative

/-- `x̂p̂ − p̂x̂ = i`: the hypothesis of `Lemma2` can hold. -/
theorem ccr : ccrX * ccrP - ccrP * ccrX = algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) I := by
  refine LinearMap.ext fun q => ?_
  simp only [ccrX, ccrP, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.smul_apply, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul,
    Module.algebraMap_end_apply]
  rw [smul_add, mul_smul_comm]
  module

/-- The hypotheses of `Lemma2Dim` can hold (`d = 1`). -/
theorem ccr_dim :
    (∀ j k : Fin 1, (fun _ => ccrX) j * (fun _ => ccrP) k - (fun _ => ccrP) k * (fun _ => ccrX) j =
      if j = k then algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) I else 0) ∧
    (∀ j k : Fin 1, (fun _ => ccrX) j * (fun _ => ccrX) k = (fun _ => ccrX) k * (fun _ => ccrX) j) ∧
    (∀ j k : Fin 1, (fun _ => ccrP) j * (fun _ => ccrP) k = (fun _ => ccrP) k * (fun _ => ccrP) j) :=
  ⟨fun j k => by simp only [Subsingleton.elim j k, ite_true]; exact ccr,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- `Lemma1`'s hypotheses can hold (zero operators, a constant state). -/
theorem lemma1_hyps :
    let H : ℝ → ℂ →ₗ[ℂ] ℂ := fun _ => 0
    let O : ℝ → ℂ →ₗ[ℂ] ℂ := fun _ => 0
    let Ψ : ℝ → ℂ := fun _ => 1
    (∀ u v, ⟪H 0 u, v⟫_ℂ = ⟪u, H 0 v⟫_ℂ) ∧ HasDerivAt Ψ (-I • H 0 (Ψ 0)) 0 ∧
      HasDerivAt (fun s => O s (Ψ s)) (O 0 (Ψ 0) + O 0 (-I • H 0 (Ψ 0))) 0 := by
  refine ⟨fun u v => by simp, ?_, ?_⟩
  · simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  · simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)

end

end QCertBench.QHDCONVEX
