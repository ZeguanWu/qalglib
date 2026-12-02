import QCertBench.LCHS.Bounds
import QCertBench.CAUCHY.Sanity

/-!
# LCHS: the propagator is entire in `ω` (issue LCHS-4)

ALL23's proof of Lemma 5 says "`V` is analytic with respect to `ω = ik` in the complex plane for
any `t`" without proof. Cauchy's theorem (block `cauchy`, the half-disc form) needs it. Here, for
continuous `H`, `L`:
* `gen H L ω = −(iH + ωL)`, `prop H L ω t = 𝒯e^{−∫₀ᵗ(iH + ωL)}`, so `prop H L (ik) t` is ALL23's
  `V(t; ik) = 𝒯e^{−i∫₀ᵗ(H + kL)}` (`prop_I_mul`);
* the **difference formula** `texp_sub_texp`: `U₂(t) − U₁(t) = U₂(t) ∫₀ᵗ U₂⁻¹ (G₂ − G₁) U₁`, from
  `(U₂⁻¹U₁)' = −U₂⁻¹(G₂ − G₁)U₁`, and the same for the inverses;
* for `G = −(iH + ωL)` this gives `V(t; ω') − V(t; ω) = −(ω' − ω) V(t; ω') K(ω', ω, t)` with
  `K = ∫₀ᵗ V(·; ω')⁻¹ L V(·; ω)` (`prop_sub`); Gronwall bounds (`Bounds`) make `V` and `V⁻¹`
  Lipschitz in `ω` uniformly on `[0, t]`, so the slope `−V(t; ω')K(ω', ω, t)` is continuous at
  `ω' = ω`, and `ω ↦ V(t; ω)` is complex differentiable everywhere (`differentiable_prop`);
* ALL23's integrand `(i(1 + ω))⁻¹ V(t; ω)` is entrywise analytic off `ω = −1`
  (`entrywiseAnalytic_integrand`), the hypothesis of `CAUCHY.HalfDisc`.
-/

namespace QCertBench.LCHS

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder
open QCertBench.TORDERED

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H L : ℝ → Matrix ι ι ℂ}

/-- The generator `−(iH + ωL)`. -/
noncomputable def gen (H L : ℝ → Matrix ι ι ℂ) (ω : ℂ) (s : ℝ) : Matrix ι ι ℂ :=
  -(Complex.I • H s + ω • L s)

/-- `V(t; ω) = 𝒯e^{−∫₀ᵗ(iH + ωL)}`. -/
noncomputable def prop (H L : ℝ → Matrix ι ι ℂ) (ω : ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  texp (gen H L ω) 0 t

/-- `V(t; ω)⁻¹`, the adjoint evolution of `TORDERED`. -/
noncomputable def propInv (H L : ℝ → Matrix ι ι ℂ) (ω : ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  adj (gen H L ω) 0 t

/-- `K(ω', ω, t) = ∫₀ᵗ V(σ; ω')⁻¹ L(σ) V(σ; ω) dσ`. -/
noncomputable def kern (H L : ℝ → Matrix ι ι ℂ) (ω' ω : ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∫ σ in (0 : ℝ)..t, propInv H L ω' σ * L σ * prop H L ω σ

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_gen (hH : Continuous H) (hL : Continuous L) (ω : ℂ) :
    Continuous (gen H L ω) := by
  unfold gen
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem gen_sub (ω' ω : ℂ) (s : ℝ) : gen H L ω' s - gen H L ω s = -(ω' - ω) • L s := by
  simp only [gen]
  module

omit [Fintype ι] [DecidableEq ι] in
theorem gen_I_mul (k : ℝ) : gen H L (Complex.I * k) = fun s => -(Complex.I • (H s + (k : ℂ) • L s)) := by
  funext s
  rw [gen, smul_add, smul_smul]

theorem prop_I_mul (k t : ℝ) : prop H L (Complex.I * k) t = hamSim H L k t := by
  rw [prop, hamSim, gen_I_mul]

/-! ### The difference formula -/

/-- `U₂(t) − U₁(t) = U₂(t) J` and `U₂(t)⁻¹ − U₁(t)⁻¹ = −J U₁(t)⁻¹`, with
`J = ∫₀ᵗ U₂⁻¹ (G₂ − G₁) U₁`. -/
theorem texp_sub_texp {G₁ G₂ : ℝ → Matrix ι ι ℂ} (h₁ : Continuous G₁) (h₂ : Continuous G₂)
    (t : ℝ) :
    texp G₂ 0 t - texp G₁ 0 t =
        texp G₂ 0 t * ∫ σ in (0 : ℝ)..t, adj G₂ 0 σ * (G₂ σ - G₁ σ) * texp G₁ 0 σ ∧
      adj G₂ 0 t - adj G₁ 0 t =
        -((∫ σ in (0 : ℝ)..t, adj G₂ 0 σ * (G₂ σ - G₁ σ) * texp G₁ 0 σ) * adj G₁ 0 t) := by
  set J := ∫ σ in (0 : ℝ)..t, adj G₂ 0 σ * (G₂ σ - G₁ σ) * texp G₁ 0 σ with hJ
  have hF : ∀ σ, HasDerivAt (fun σ => adj G₂ 0 σ * texp G₁ 0 σ)
      (-(adj G₂ 0 σ * (G₂ σ - G₁ σ) * texp G₁ 0 σ)) σ := by
    intro σ
    have h := ((adj_spec h₂ 0).2 σ).mul (hasDerivAt_texp h₁ 0 σ)
    refine h.congr_deriv ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hcont : Continuous fun σ => -(adj G₂ 0 σ * (G₂ σ - G₁ σ) * texp G₁ 0 σ) :=
    (((continuous_adj h₂ 0).mul (h₂.sub h₁)).mul (continuous_texp h₁ 0)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hF σ)
    (hcont.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg, (adj_spec h₂ 0).1, texp_self h₁, Matrix.one_mul] at hftc
  have hYU : adj G₂ 0 t * texp G₁ 0 t = 1 - J := by
    rw [← hJ] at hftc
    rw [eq_sub_iff_add_eq] at hftc
    rw [← hftc]
    abel
  constructor
  · have h1 : texp G₁ 0 t = texp G₂ 0 t * (1 - J) := by
      rw [← hYU, ← Matrix.mul_assoc, texp_mul_adj h₂, Matrix.one_mul]
    rw [h1, Matrix.mul_sub, Matrix.mul_one]
    abel
  · have h1 : adj G₂ 0 t = (1 - J) * adj G₁ 0 t := by
      rw [← hYU, Matrix.mul_assoc, texp_mul_adj h₁, Matrix.mul_one]
    rw [h1, Matrix.sub_mul, Matrix.one_mul]
    abel

theorem prop_sub (hH : Continuous H) (hL : Continuous L) (ω' ω : ℂ) (t : ℝ) :
    prop H L ω' t - prop H L ω t = -(ω' - ω) • (prop H L ω' t * kern H L ω' ω t) ∧
      propInv H L ω' t - propInv H L ω t = (ω' - ω) • (kern H L ω' ω t * propInv H L ω t) := by
  obtain ⟨h1, h2⟩ := texp_sub_texp (continuous_gen hH hL ω) (continuous_gen hH hL ω') t
  have hJ : (∫ σ in (0 : ℝ)..t, adj (gen H L ω') 0 σ * (gen H L ω' σ - gen H L ω σ) *
      texp (gen H L ω) 0 σ) = -(ω' - ω) • kern H L ω' ω t := by
    simp_rw [gen_sub, Matrix.mul_smul, Matrix.smul_mul]
    rw [intervalIntegral.integral_smul]
    rfl
  rw [hJ] at h1 h2
  constructor
  · rw [prop, prop, h1, Matrix.mul_smul]
  · rw [propInv, propInv, h2, Matrix.smul_mul, neg_smul, neg_neg]

/-! ### Bounds on `[0, t]` -/

theorem exists_bounds (hH : Continuous H) (hL : Continuous L) (t : ℝ) :
    ∃ h0 l0 : ℝ, 0 ≤ h0 ∧ 0 ≤ l0 ∧ ∀ s ∈ Icc 0 t, ‖H s‖ ≤ h0 ∧ ‖L s‖ ≤ l0 := by
  obtain ⟨a, ha⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hH.continuousOn
  obtain ⟨b, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hL.continuousOn
  exact ⟨max a 0, max b 0, le_max_right _ _, le_max_right _ _, fun s hs =>
    ⟨(ha s hs).trans (le_max_left _ _), (hb s hs).trans (le_max_left _ _)⟩⟩

theorem norm_gen_le {h0 l0 r : ℝ} {ω : ℂ} {s : ℝ} (hHs : ‖H s‖ ≤ h0) (hLs : ‖L s‖ ≤ l0)
    (hω : ‖ω‖ ≤ r) (_hl0 : 0 ≤ l0) : ‖gen H L ω s‖ ≤ h0 + r * l0 := by
  rw [gen, norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul]
  have := mul_le_mul hω hLs (norm_nonneg _) ((norm_nonneg _).trans hω)
  linarith

/-- On `[0, t]` and for `‖ω‖ ≤ r`: `‖V‖, ‖V⁻¹‖ ≤ C`. -/
theorem norm_prop_le {h0 l0 r t : ℝ} (hH : Continuous H) (hL : Continuous L) (hh0 : 0 ≤ h0)
    (hl0 : 0 ≤ l0) (hr : 0 ≤ r) (hb : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ h0 ∧ ‖L s‖ ≤ l0) {ω : ℂ}
    (hω : ‖ω‖ ≤ r) :
    ∀ s ∈ Icc 0 t, ‖prop H L ω s‖ ≤ Real.exp ((h0 + r * l0) * t) ∧
      ‖propInv H L ω s‖ ≤ Real.exp ((h0 + r * l0) * t) := by
  have hK : ∀ s ∈ Icc 0 t, ‖gen H L ω s‖ ≤ h0 + r * l0 := fun s hs =>
    norm_gen_le (hb s hs).1 (hb s hs).2 hω hl0
  have hK0 : 0 ≤ h0 + r * l0 := add_nonneg hh0 (mul_nonneg hr hl0)
  intro s hs
  have hmono : Real.exp ((h0 + r * l0) * s) ≤ Real.exp ((h0 + r * l0) * t) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2 hK0)
  exact ⟨(norm_texp_le_exp (continuous_gen hH hL ω) hK s hs).trans hmono,
    (norm_adj_le_exp (continuous_gen hH hL ω) hK s hs).trans hmono⟩

theorem continuous_prop_t (hH : Continuous H) (hL : Continuous L) (ω : ℂ) :
    Continuous (prop H L ω) :=
  continuous_texp (continuous_gen hH hL ω) 0

theorem continuous_propInv_t (hH : Continuous H) (hL : Continuous L) (ω : ℂ) :
    Continuous (propInv H L ω) :=
  continuous_adj (continuous_gen hH hL ω) 0

/-- Under the bounds `C` of `norm_prop_le`: `‖K(ω', ω, s)‖ ≤ C² l₀ t` on `[0, t]`, and `V`, `V⁻¹`
are Lipschitz in `ω` with constant `C³ l₀ t`. -/
theorem lipschitz_prop {h0 l0 r t : ℝ} (hH : Continuous H) (hL : Continuous L) (hh0 : 0 ≤ h0)
    (hl0 : 0 ≤ l0) (hr : 0 ≤ r) (hb : ∀ s ∈ Icc 0 t, ‖H s‖ ≤ h0 ∧ ‖L s‖ ≤ l0) {ω' ω : ℂ}
    (hω' : ‖ω'‖ ≤ r) (hω : ‖ω‖ ≤ r) :
    ∀ s ∈ Icc 0 t,
      ‖kern H L ω' ω s‖ ≤ Real.exp ((h0 + r * l0) * t) ^ 2 * l0 * t ∧
      ‖prop H L ω' s - prop H L ω s‖ ≤
        ‖ω' - ω‖ * (Real.exp ((h0 + r * l0) * t) ^ 3 * l0 * t) ∧
      ‖propInv H L ω' s - propInv H L ω s‖ ≤
        ‖ω' - ω‖ * (Real.exp ((h0 + r * l0) * t) ^ 3 * l0 * t) := by
  set C := Real.exp ((h0 + r * l0) * t) with hC
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  have hP' := norm_prop_le hH hL hh0 hl0 hr hb hω'
  have hP := norm_prop_le hH hL hh0 hl0 hr hb hω
  intro s hs
  have ht0 : 0 ≤ t := hs.1.trans hs.2
  have hk : ‖kern H L ω' ω s‖ ≤ C ^ 2 * l0 * t := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := fun σ => propInv H L ω' σ * L σ * prop H L ω σ) (C := C * l0 * C) (fun σ hσ => by
        have hσ' : σ ∈ Icc 0 t := by
          rw [uIoc_of_le hs.1] at hσ
          exact ⟨hσ.1.le, hσ.2.trans hs.2⟩
        refine (norm_mul_le _ _).trans ?_
        refine mul_le_mul ((norm_mul_le _ _).trans ?_) (hP σ hσ').1 (norm_nonneg _)
          (mul_nonneg hC0 hl0)
        exact mul_le_mul (hP' σ hσ').2 (hb σ hσ').2 (norm_nonneg _) hC0)
    rw [sub_zero, abs_of_nonneg hs.1] at h
    calc ‖kern H L ω' ω s‖ ≤ C * l0 * C * s := h
      _ ≤ C * l0 * C * t := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg (mul_nonneg hC0 hl0) hC0)
      _ = C ^ 2 * l0 * t := by ring
  obtain ⟨d1, d2⟩ := prop_sub hH hL ω' ω s
  refine ⟨hk, ?_, ?_⟩
  · rw [d1, norm_smul, norm_neg]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    calc ‖prop H L ω' s‖ * ‖kern H L ω' ω s‖ ≤ C * (C ^ 2 * l0 * t) :=
          mul_le_mul (hP' s hs).1 hk (norm_nonneg _) hC0
      _ = C ^ 3 * l0 * t := by ring
  · rw [d2, norm_smul]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
    calc ‖kern H L ω' ω s‖ * ‖propInv H L ω s‖ ≤ (C ^ 2 * l0 * t) * C :=
          mul_le_mul hk (hP s hs).2 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (pow_nonneg hC0 2) hl0) ht0)
      _ = C ^ 3 * l0 * t := by ring

/-! ### Complex differentiability in `ω` -/

theorem continuousAt_of_bound {E : Type*} [SeminormedAddCommGroup E] {f : ℂ → E} {z : ℂ}
    {M : ℝ} (h : ∀ w ∈ Metric.ball z 1, ‖f w - f z‖ ≤ M * ‖w - z‖) : ContinuousAt f z := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds z one_pos) fun w hw => h w hw) ?_
  have : Tendsto (fun w : ℂ => M * ‖w - z‖) (𝓝 z) (𝓝 (M * ‖z - z‖)) := by
    apply Continuous.tendsto
    fun_prop
  simpa using this

/-- **`ω ↦ V(t; ω)` is complex differentiable** at every `ω₀`, for `t ≥ 0`, with derivative
`−V(t; ω₀) K(ω₀, ω₀, t)` (issue LCHS-4). -/
theorem hasDerivAt_prop (hH : Continuous H) (hL : Continuous L) {t : ℝ} (ht : 0 ≤ t) (ω₀ : ℂ) :
    HasDerivAt (fun ω => prop H L ω t) (-(prop H L ω₀ t * kern H L ω₀ ω₀ t)) ω₀ := by
  obtain ⟨h0, l0, hh0, hl0, hb⟩ := exists_bounds hH hL t
  set r := ‖ω₀‖ + 1 with hr
  have hr0 : 0 ≤ r := add_nonneg (norm_nonneg _) zero_le_one
  set C := Real.exp ((h0 + r * l0) * t) with hC
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  have hA : 0 ≤ C ^ 3 * l0 * t := mul_nonneg (mul_nonneg (pow_nonneg hC0 3) hl0) ht
  have hB : 0 ≤ C ^ 2 * l0 * t := mul_nonneg (mul_nonneg (pow_nonneg hC0 2) hl0) ht
  set Q : ℂ → Matrix ι ι ℂ := fun ω => -(prop H L ω t * kern H L ω ω₀ t) with hQ
  have hball : ∀ w ∈ Metric.ball ω₀ 1, ‖w‖ ≤ r := fun w hw => by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := norm_le_insert' w ω₀
    linarith [norm_sub_rev w ω₀]
  have hω₀ : ‖ω₀‖ ≤ r := by linarith
  have ht' : t ∈ Icc 0 t := ⟨ht, le_refl t⟩
  -- `Q` is continuous at `ω₀`
  have hQc : ContinuousAt Q ω₀ := by
    refine continuousAt_of_bound (M := C ^ 3 * l0 * t * (C ^ 2 * l0 * t) +
      C * (C ^ 3 * l0 * t * l0 * C * t)) fun w hw => ?_
    have hw := hball w hw
    obtain ⟨hkw, hpw, -⟩ := lipschitz_prop hH hL hh0 hl0 hr0 hb hw hω₀ t ht'
    have hP0 := (norm_prop_le hH hL hh0 hl0 hr0 hb hω₀ t ht').1
    -- `K(w, ω₀, t) − K(ω₀, ω₀, t)`
    have hkd : ‖kern H L w ω₀ t - kern H L ω₀ ω₀ t‖ ≤ ‖w - ω₀‖ * (C ^ 3 * l0 * t * l0 * C * t) := by
      have hi1 : IntervalIntegrable (fun σ => propInv H L w σ * L σ * prop H L ω₀ σ) volume 0 t :=
        (((continuous_propInv_t hH hL w).mul hL).mul (continuous_prop_t hH hL ω₀)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun σ => propInv H L ω₀ σ * L σ * prop H L ω₀ σ) volume 0 t :=
        (((continuous_propInv_t hH hL ω₀).mul hL).mul
          (continuous_prop_t hH hL ω₀)).intervalIntegrable _ _
      rw [kern, kern, ← intervalIntegral.integral_sub hi1 hi2]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun σ => propInv H L w σ * L σ * prop H L ω₀ σ -
          propInv H L ω₀ σ * L σ * prop H L ω₀ σ)
        (C := ‖w - ω₀‖ * (C ^ 3 * l0 * t) * l0 * C) (fun σ hσ => by
          have hσ' : σ ∈ Icc 0 t := by
            rw [uIoc_of_le ht] at hσ
            exact ⟨hσ.1.le, hσ.2⟩
          rw [← Matrix.sub_mul, ← Matrix.sub_mul]
          refine (norm_mul_le _ _).trans ?_
          refine mul_le_mul ((norm_mul_le _ _).trans ?_)
            (norm_prop_le hH hL hh0 hl0 hr0 hb hω₀ σ hσ').1 (norm_nonneg _)
            (mul_nonneg (mul_nonneg (norm_nonneg _) hA) hl0)
          exact mul_le_mul (lipschitz_prop hH hL hh0 hl0 hr0 hb hw hω₀ σ hσ').2.2 (hb σ hσ').2
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) hA))
      rw [sub_zero, abs_of_nonneg ht] at h
      calc _ ≤ ‖w - ω₀‖ * (C ^ 3 * l0 * t) * l0 * C * t := h
        _ = ‖w - ω₀‖ * (C ^ 3 * l0 * t * l0 * C * t) := by ring
    have hsplit : Q w - Q ω₀ = -((prop H L w t - prop H L ω₀ t) * kern H L w ω₀ t +
        prop H L ω₀ t * (kern H L w ω₀ t - kern H L ω₀ ω₀ t)) := by
      simp only [hQ, Matrix.sub_mul, Matrix.mul_sub]
      abel
    rw [hsplit, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖(prop H L w t - prop H L ω₀ t) * kern H L w ω₀ t‖ ≤
        ‖w - ω₀‖ * (C ^ 3 * l0 * t) * (C ^ 2 * l0 * t) :=
      (norm_mul_le _ _).trans (mul_le_mul hpw hkw (norm_nonneg _) (mul_nonneg (norm_nonneg _) hA))
    have e2 : ‖prop H L ω₀ t * (kern H L w ω₀ t - kern H L ω₀ ω₀ t)‖ ≤
        C * (‖w - ω₀‖ * (C ^ 3 * l0 * t * l0 * C * t)) :=
      (norm_mul_le _ _).trans (mul_le_mul hP0 hkd (norm_nonneg _) hC0)
    nlinarith [norm_nonneg (w - ω₀)]
  -- the slope equals `Q` off `ω₀`
  rw [hasDerivAt_iff_tendsto_slope]
  have hQt : Tendsto Q (𝓝[≠] ω₀) (𝓝 (Q ω₀)) := hQc.tendsto.mono_left nhdsWithin_le_nhds
  refine hQt.congr' (eventually_nhdsWithin_of_forall fun w hw => ?_)
  have hne : w - ω₀ ≠ 0 := sub_ne_zero.2 hw
  rw [slope_def_module, (prop_sub hH hL w ω₀ t).1, neg_smul, smul_neg, smul_smul,
    inv_mul_cancel₀ hne, one_smul]

theorem differentiable_prop (hH : Continuous H) (hL : Continuous L) {t : ℝ} (ht : 0 ≤ t) :
    Differentiable ℂ fun ω => prop H L ω t := fun ω₀ =>
  (hasDerivAt_prop hH hL ht ω₀).differentiableAt

/-- `k ↦ 𝒯e^{−i∫₀ᵗ(H + kL)}` is continuous, for `t ≥ 0`. -/
theorem continuous_hamSim_k (hH : Continuous H) (hL : Continuous L) {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun k : ℝ => hamSim H L k t := by
  have h : (fun k : ℝ => hamSim H L k t) = (fun ω => prop H L ω t) ∘ fun k : ℝ => Complex.I * k := by
    funext k
    simp [prop_I_mul]
  rw [h]
  exact (differentiable_prop hH hL ht).continuous.comp (by fun_prop)

/-- **ALL23's integrand `(i(1 + ω))⁻¹ V(t; ω)` is entrywise analytic off `ω = −1`**, the
hypothesis under which ALL23 apply Cauchy's theorem in (S3). -/
theorem entrywiseAnalytic_integrand (hH : Continuous H) (hL : Continuous L) {t : ℝ}
    (ht : 0 ≤ t) :
    CAUCHY.EntrywiseAnalyticOn (fun ω : ℂ => (Complex.I * (1 + ω))⁻¹ • prop H L ω t)
      {(-1 : ℂ)}ᶜ := by
  refine CAUCHY.EntrywiseAnalyticOn.of_differentiableOn isOpen_compl_singleton ?_
  have h2 : DifferentiableOn ℂ (fun ω : ℂ => (Complex.I * (1 + ω))⁻¹) {(-1 : ℂ)}ᶜ :=
    fun ω hω => by
      have hne : Complex.I * (1 + ω) ≠ 0 := by
        refine mul_ne_zero Complex.I_ne_zero fun e => hω ?_
        simpa [eq_neg_iff_add_eq_zero, add_comm] using e
      exact (((differentiableAt_const _).mul
        ((differentiableAt_const _).add differentiableAt_id)).inv hne).differentiableWithinAt
  exact h2.smul (differentiable_prop hH hL ht).differentiableOn

end QCertBench.LCHS
