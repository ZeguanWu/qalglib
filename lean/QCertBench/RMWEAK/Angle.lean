import QCertBench.RMWEAK.Basic

/-!
# RMWEAK: the angle bound (CXS14 App. B, Eqs. (B1)–(B2); issue SSO-7)

CXS14 proves `sin α_j ≤ ∫ ‖ψ̇‖` "where the phase of `|ψ⟩` must be chosen so that `⟨ψ̇|ψ⟩ ∈ ℝ`, and
thus `⟨ψ̇|ψ⟩ = 0`", without showing that such a phase exists. The local derivation (`ITEM.md`,
R8): for a `C¹` path of unit vectors, `⟨ψ, ψ'⟩` is purely imaginary (the derivative of
`⟨ψ, ψ⟩ = 1`), and with `φ(s) = −∫_a^s Im⟨ψ, ψ'⟩` the path `χ = e^{iφ}ψ` has
`χ' = e^{iφ}(ψ' − ⟨ψ, ψ'⟩ψ) = e^{iφ} P^⊥ψ'`, so `‖χ'‖ = ‖P^⊥ψ'‖`. Then (B1),
`sin α ≤ ‖e^{iθ}ψ(b) − ψ(a)‖` for every phase, and the fundamental theorem of calculus in place
of CXS14's Riemann sums give the bound.
-/

namespace QCertBench.RMWEAK

open Matrix QCertBench.DENSITY Set Filter Topology MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **CXS14 (B1)**: for unit `x`, `y`, `α ∈ [0, π/2]` with `cos α = |⟨x, y⟩|` and `|e| = 1`,
`sin α ≤ ‖e y − x‖`. -/
lemma sin_le_norm_sub {x y : EuclideanSpace ℂ ι} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {e : ℂ}
    (he : ‖e‖ = 1) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2)
    (hc : Real.cos α = ‖⟪x, y⟫_ℂ‖) : Real.sin α ≤ ‖e • y - x‖ := by
  have hs0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hre : (starRingEnd ℂ e * ⟪y, x⟫_ℂ).re ≤ Real.cos α := by
    calc (starRingEnd ℂ e * ⟪y, x⟫_ℂ).re ≤ ‖starRingEnd ℂ e * ⟪y, x⟫_ℂ‖ := Complex.re_le_norm _
      _ = ‖⟪x, y⟫_ℂ‖ := by rw [norm_mul, Complex.norm_conj, he, one_mul, norm_inner_symm]
      _ = Real.cos α := hc.symm
  have hsq : Real.sin α ^ 2 ≤ ‖e • y - x‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, he, hy, hx, one_mul, inner_smul_left,
      RCLike.re_to_complex]
    have hcs := Real.sin_sq_add_cos_sq α
    nlinarith [sq_nonneg (1 - Real.cos α)]
  exact (pow_le_pow_iff_left₀ hs0 (norm_nonneg _) two_ne_zero).1 hsq

/-- The phase `φ(s) = −∫_a^s Im⟨ψ, ψ'⟩` that makes the path parallel-transported. -/
def phase (ψ ψ' : ℝ → EuclideanSpace ℂ ι) (a s : ℝ) : ℝ :=
  -∫ u in a..s, (⟪ψ u, ψ' u⟫_ℂ).im

/-- The re-phased path `e^{iφ(s)} ψ(s)`. -/
def gauged (ψ ψ' : ℝ → EuclideanSpace ℂ ι) (a s : ℝ) : EuclideanSpace ℂ ι :=
  Complex.exp ((phase ψ ψ' a s : ℂ) * Complex.I) • ψ s

/-- Its derivative `e^{iφ(s)} (ψ'(s) − ⟨ψ(s), ψ'(s)⟩ ψ(s)) = e^{iφ(s)} P^⊥ψ'(s)`. -/
def gauged' (ψ ψ' : ℝ → EuclideanSpace ℂ ι) (a s : ℝ) : EuclideanSpace ℂ ι :=
  Complex.exp ((phase ψ ψ' a s : ℂ) * Complex.I) • (ψ' s - ⟪ψ s, ψ' s⟫_ℂ • ψ s)

/-- **The angle bound** (CXS14 (B1)–(B2), phase-free form). -/
theorem angle_bound {ψ ψ' : ℝ → EuclideanSpace ℂ ι} {a b α : ℝ} (hab : a ≤ b)
    (hunit : ∀ s ∈ Icc a b, ‖ψ s‖ = 1) (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt ψ (ψ' s) s) (hcont' : ContinuousOn ψ' (Icc a b))
    (h0 : 0 ≤ α) (h1 : α ≤ Real.pi / 2) (hc : Real.cos α = ‖⟪ψ a, ψ b⟫_ℂ‖) :
    Real.sin α ≤ ∫ s in a..b, ‖app (perp (ψ s)) (ψ' s)‖ := by
  -- `g = Im⟨ψ, ψ'⟩` and the phase
  have hip : ContinuousOn (fun s => ⟪ψ s, ψ' s⟫_ℂ) (Icc a b) := hcont.inner hcont'
  have hg : ContinuousOn (fun s => (⟪ψ s, ψ' s⟫_ℂ).im) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn hip
  have hφcont : ContinuousOn (phase ψ ψ' a) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun s => (⟪ψ s, ψ' s⟫_ℂ).im) (a := a) (b := b)
      (by rw [uIcc_of_le hab]; exact hg.integrableOn_Icc)
    rw [uIcc_of_le hab] at h
    exact h.neg
  have hφderiv : ∀ s ∈ Ioo a b, HasDerivAt (phase ψ ψ' a) (-(⟪ψ s, ψ' s⟫_ℂ).im) s := by
    intro s hs
    have hint : IntervalIntegrable (fun s => (⟪ψ s, ψ' s⟫_ℂ).im) volume a s :=
      (hg.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hmeas : StronglyMeasurableAtFilter (fun s => (⟪ψ s, ψ' s⟫_ℂ).im) (𝓝 s) :=
      (hg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hcat : ContinuousAt (fun s => (⟪ψ s, ψ' s⟫_ℂ).im) s :=
      hg.continuousAt (Icc_mem_nhds hs.1 hs.2)
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcat).neg
  -- `⟨ψ, ψ'⟩` is purely imaginary inside `(a, b)`
  have hre0 : ∀ s ∈ Ioo a b, (⟪ψ s, ψ' s⟫_ℂ).re = 0 := by
    intro s hs
    have hd := HasDerivAt.inner ℂ (hderiv s hs) (hderiv s hs)
    have hconst : (fun t => ⟪ψ t, ψ t⟫_ℂ) =ᶠ[𝓝 s] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact inner_self_of_unit (hunit t (Ioo_subset_Icc_self ht))
    have hd0 : HasDerivAt (fun t => ⟪ψ t, ψ t⟫_ℂ) 0 s :=
      (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq hconst
    have huniq := hd.unique hd0
    rw [← inner_conj_symm (ψ' s) (ψ s)] at huniq
    have h2 : (⟪ψ s, ψ' s⟫_ℂ).re + (starRingEnd ℂ ⟪ψ s, ψ' s⟫_ℂ).re = 0 := by
      rw [← Complex.add_re, huniq, Complex.zero_re]
    rw [Complex.conj_re] at h2
    linarith
  -- the re-phased path and its derivative
  have hE : ∀ s, ‖Complex.exp ((phase ψ ψ' a s : ℂ) * Complex.I)‖ = 1 :=
    fun s => Complex.norm_exp_ofReal_mul_I _
  have hχderiv : ∀ s ∈ Ioo a b, HasDerivAt (gauged ψ ψ' a) (gauged' ψ ψ' a s) s := by
    intro s hs
    have hEd : HasDerivAt (fun t => Complex.exp ((phase ψ ψ' a t : ℂ) * Complex.I))
        (Complex.exp ((phase ψ ψ' a s : ℂ) * Complex.I) *
          (((-(⟪ψ s, ψ' s⟫_ℂ).im : ℝ) : ℂ) * Complex.I)) s :=
      ((hφderiv s hs).ofReal_comp.mul_const Complex.I).cexp
    have hprod := hEd.smul (hderiv s hs)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, (⟪ψ s, ψ' s⟫_ℂ).im = y := ⟨_, rfl⟩
    have hinner : ⟪ψ s, ψ' s⟫_ℂ = (y : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre0 s hs, hy]
    refine hprod.congr_deriv ?_
    rw [gauged', hy, hinner]
    push_cast
    module
  have hχcont : ContinuousOn (gauged ψ ψ' a) (Icc a b) := by
    have hEc : ContinuousOn (fun t => Complex.exp ((phase ψ ψ' a t : ℂ) * Complex.I)) (Icc a b) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hφcont).mul continuousOn_const)
    exact hEc.smul hcont
  have hχ'cont : ContinuousOn (gauged' ψ ψ' a) (Icc a b) := by
    have hEc : ContinuousOn (fun t => Complex.exp ((phase ψ ψ' a t : ℂ) * Complex.I)) (Icc a b) :=
      Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hφcont).mul continuousOn_const)
    exact hEc.smul (hcont'.sub (hip.smul hcont))
  have hFTC : ∫ s in a..b, gauged' ψ ψ' a s = gauged ψ ψ' a b - gauged ψ ψ' a a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hχcont hχderiv
      (hχ'cont.intervalIntegrable_of_Icc hab)
  have hnorm : ∀ s, ‖gauged' ψ ψ' a s‖ = ‖app (perp (ψ s)) (ψ' s)‖ := fun s => by
    rw [gauged', norm_smul, hE, one_mul, app_perp]
  have hle : ‖gauged ψ ψ' a b - gauged ψ ψ' a a‖ ≤ ∫ s in a..b, ‖app (perp (ψ s)) (ψ' s)‖ := by
    rw [← hFTC]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq ?_)
    exact intervalIntegral.integral_congr fun s _ => hnorm s
  have hχa : gauged ψ ψ' a a = ψ a := by
    simp [gauged, phase]
  have hsin := sin_le_norm_sub (hunit a ⟨le_rfl, hab⟩) (hunit b ⟨hab, le_rfl⟩) (hE b) h0 h1 hc
  calc Real.sin α ≤ ‖Complex.exp ((phase ψ ψ' a b : ℂ) * Complex.I) • ψ b - ψ a‖ := hsin
    _ = ‖gauged ψ ψ' a b - gauged ψ ψ' a a‖ := by rw [hχa, gauged]
    _ ≤ _ := hle

end

end QCertBench.RMWEAK
