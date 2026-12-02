import QCertBench.RIESZ.Resolvent

/-!
# ADIABATIC: the Riesz integral is smooth in the matrix

JRS07 (arXiv:quant-ph/0603175v3) §III: "From the gap condition (iii) and `(H(·) - z)⁻¹ ∈ C^k`, it
follows that `P(s)` is in `C^k`." (RIESZ-3.) This module gives the first half, along a fixed circle:
* `contDiffOn_parametric`: if `Φ(t, A)` is `Cⁿ` jointly on an open set `W`, then `∫ₐᵇ Φ(t, A) dt` is
  `Cⁿ` in `A` on the set of `A` with `(t, A) ∈ W` for all `t ∈ [a, b]`, by induction on `n`;
* `goodSet`, `isOpen_goodSet`: the matrices whose spectrum avoids a given circle;
* `gc`, `contDiffOn_gc`, `gc_eq_rieszIntegral`: on `goodSet`, JRS07's integral is `gc`, which is `C²`.
-/

namespace QCertBench.ADIABATIC

open Set MeasureTheory Filter Topology Matrix QCertBench.CAUCHY
open scoped Interval Matrix.Norms.L2Operator

universe u

section Param

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem exists_tube {W : Set (ℝ × V)} (hW : IsOpen W) {a b : ℝ} {A₀ : V}
    (h : ∀ t ∈ Icc a b, (t, A₀) ∈ W) :
    ∃ r > 0, ∀ t ∈ Icc a b, ∀ A ∈ Metric.closedBall A₀ r, (t, A) ∈ W := by
  have hsub : Icc a b ×ˢ ({A₀} : Set V) ⊆ W := by
    rintro ⟨t, A⟩ ⟨ht, hA⟩
    obtain rfl : A = A₀ := hA
    exact h t ht
  obtain ⟨u, v, -, hv, hsu, hsv, huv⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hv A₀ (hsv rfl)
  refine ⟨r / 2, half_pos hr, fun t ht A hA => huv (mk_mem_prod (hsu ht) (hball ?_))⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr) hA

omit [NormedSpace ℝ V] [ProperSpace V] in
theorem isOpen_tubeSet {W : Set (ℝ × V)} (hW : IsOpen W) (a b : ℝ) :
    IsOpen {A : V | ∀ t ∈ Icc a b, (t, A) ∈ W} := by
  rw [Metric.isOpen_iff]
  intro A₀ hA₀
  obtain ⟨r, hr, h⟩ := exists_tube hW hA₀
  exact ⟨r, hr, fun A hA t ht => h t ht A (Metric.ball_subset_closedBall hA)⟩

theorem contDiffOn_parametric {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] (Φ : ℝ × V → B)
      (W : Set (ℝ × V)), IsOpen W → ContDiffOn ℝ n Φ W →
      ContDiffOn ℝ n (fun A => ∫ t in a..b, Φ (t, A)) {A | ∀ t ∈ Icc a b, (t, A) ∈ W} := by
  have hIoc : Ι a b = Ioc a b := uIoc_of_le hab
  have hsub : ∀ t ∈ Ι a b, t ∈ Icc a b := fun t ht => Ioc_subset_Icc_self (hIoc ▸ ht)
  have hcont : ∀ {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {Φ : ℝ × V → B}
      {W : Set (ℝ × V)} (_ : ContinuousOn Φ W) {A : V} (_ : ∀ t ∈ Icc a b, (t, A) ∈ W),
      ContinuousOn (fun t => Φ (t, A)) (Icc a b) := fun {B _ _ Φ W} hΦ {A} hA =>
    hΦ.comp (continuousOn_id.prodMk continuousOn_const) hA
  have hmeas : ∀ {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : ℝ → B},
      ContinuousOn f (Icc a b) → AEStronglyMeasurable f (volume.restrict (Ι a b)) :=
    fun {B _ _ f} hf => by
      rw [hIoc]
      exact (hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  induction n with
  | zero =>
    intro B _ _ _ Φ W hW hΦ
    rw [Nat.cast_zero, contDiffOn_zero] at hΦ ⊢
    intro A₀ hA₀
    apply ContinuousAt.continuousWithinAt
    obtain ⟨r, hr, htube⟩ := exists_tube hW hA₀
    have hK : IsCompact (Icc a b ×ˢ Metric.closedBall A₀ r) :=
      isCompact_Icc.prod (isCompact_closedBall A₀ r)
    have hKW : Icc a b ×ˢ Metric.closedBall A₀ r ⊆ W := fun p hp => htube _ hp.1 _ hp.2
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hΦ.mono hKW)
    have hnear : ∀ᶠ A in 𝓝 A₀, A ∈ Metric.closedBall A₀ r := Metric.closedBall_mem_nhds A₀ hr
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => M) ?_ ?_ ?_ ?_
    · filter_upwards [hnear] with A hA
      exact hmeas (hcont hΦ fun t ht => htube t ht A hA)
    · filter_upwards [hnear] with A hA
      exact Eventually.of_forall fun t ht => hM (t, A) ⟨hsub t ht, hA⟩
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      have h1 : ContinuousAt Φ (t, A₀) := hΦ.continuousAt (hW.mem_nhds (hA₀ t (hsub t ht)))
      exact ContinuousAt.comp (f := fun A : V => (t, A)) h1 (by fun_prop)
  | succ n ih =>
    intro B _ _ _ Φ W hW hΦ
    have hΦ' : ContDiffOn ℝ (n + 1) Φ W := by exact_mod_cast hΦ
    have hU := isOpen_tubeSet hW a b
    let Φ' : ℝ × V → (V →L[ℝ] B) := fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inr ℝ ℝ V)
    have hΦ'c : ContDiffOn ℝ n Φ' W :=
      (hΦ'.fderiv_of_isOpen hW le_rfl).clm_comp contDiffOn_const
    have hF' := ih (V →L[ℝ] B) Φ' W hW hΦ'c
    have hderiv : ∀ A₀ ∈ {A : V | ∀ t ∈ Icc a b, (t, A) ∈ W},
        HasFDerivAt (fun A => ∫ t in a..b, Φ (t, A)) (∫ t in a..b, Φ' (t, A₀)) A₀ := by
      intro A₀ hA₀
      obtain ⟨r, hr, htube⟩ := exists_tube hW hA₀
      have hK : IsCompact (Icc a b ×ˢ Metric.closedBall A₀ r) :=
        isCompact_Icc.prod (isCompact_closedBall A₀ r)
      have hKW : Icc a b ×ˢ Metric.closedBall A₀ r ⊆ W := fun p hp => htube _ hp.1 _ hp.2
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hΦ'c.continuousOn.mono hKW)
      have hnear : Metric.closedBall A₀ r ∈ 𝓝 A₀ := Metric.closedBall_mem_nhds A₀ hr
      have hΦc : ContinuousOn Φ W := hΦ'.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun A t => Φ (t, A)) (F' := fun A t => Φ' (t, A)) (bound := fun _ => M) hnear
        ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [hnear] with A hA
        exact hmeas (hcont hΦc fun t ht => htube t ht A hA)
      · exact (hcont hΦc hA₀).intervalIntegrable_of_Icc hab
      · exact hmeas (hcont hΦ'c.continuousOn hA₀)
      · exact Eventually.of_forall fun t ht A hA => hM (t, A) ⟨hsub t ht, hA⟩
      · refine Eventually.of_forall fun t ht A hA => ?_
        have hw : (t, A) ∈ W := htube t (hsub t ht) A hA
        have hd : DifferentiableAt ℝ Φ (t, A) :=
          (hΦ'.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hw)
        exact hd.hasFDerivAt.comp A (hasFDerivAt_prodMk_right t A)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun A hA => (hderiv A hA).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact hF'.congr fun A hA => (hderiv A hA).fderiv

end Param

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _
local instance : ProperSpace (Matrix ι ι ℂ) := FiniteDimensional.proper ℝ _

/-- The matrices whose spectrum avoids the circle `circleMap c R`. -/
def goodSet (c : ℂ) (R : ℝ) : Set (Matrix ι ι ℂ) :=
  {A | ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), IsUnit (A - circleMap c R t • (1 : Matrix ι ι ℂ))}

/-- The set of `(t, A)` with `A - γ(t)` invertible. -/
def tubeSet (c : ℂ) (R : ℝ) : Set (ℝ × Matrix ι ι ℂ) :=
  {p | IsUnit (p.2 - circleMap c R p.1 • (1 : Matrix ι ι ℂ))}

/-- The integrand of JRS07's integral along the circle. -/
noncomputable def circleIntegrand (c : ℂ) (R : ℝ) (p : ℝ × Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  deriv (circleMap c R) p.1 • Ring.inverse (p.2 - circleMap c R p.1 • (1 : Matrix ι ι ℂ))

/-- JRS07's integral along the circle, in the normed-space language. -/
noncomputable def gc (c : ℂ) (R : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  -(2 * Real.pi * Complex.I)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), circleIntegrand c R (t, A)

theorem contDiff_circleMap' (c : ℂ) (R : ℝ) (n : ℕ) : ContDiff ℝ n (circleMap c R) := by
  have : circleMap c R = fun θ : ℝ => c + (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    funext θ
    simp [circleMap]
  rw [this]
  exact contDiff_const.add (contDiff_const.mul
    (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)))

omit [Fintype ι] in
theorem continuous_tube (c : ℂ) (R : ℝ) :
    Continuous fun p : ℝ × Matrix ι ι ℂ => p.2 - circleMap c R p.1 • (1 : Matrix ι ι ℂ) :=
  continuous_snd.sub (((contDiff_circleMap' c R 0).continuous.comp continuous_fst).smul
    continuous_const)

theorem isOpen_tubeSet' (c : ℂ) (R : ℝ) : IsOpen (tubeSet (ι := ι) c R) := by
  have h : IsOpen {x : Matrix ι ι ℂ | IsUnit x} := Units.isOpen
  exact h.preimage (continuous_tube c R)

theorem isOpen_goodSet (c : ℂ) (R : ℝ) : IsOpen (goodSet (ι := ι) c R) :=
  isOpen_tubeSet (V := Matrix ι ι ℂ) (W := tubeSet c R) (isOpen_tubeSet' c R) 0 (2 * Real.pi)

theorem contDiffOn_circleIntegrand (c : ℂ) (R : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (circleIntegrand (ι := ι) c R) (tubeSet c R) := by
  have hγ' : ContDiff ℝ n (fun p : ℝ × Matrix ι ι ℂ => deriv (circleMap c R) p.1) := by
    have : deriv (circleMap c R) = fun θ => circleMap 0 R θ * Complex.I := by
      funext θ
      exact deriv_circleMap c R θ
    rw [this]
    exact ((contDiff_circleMap' 0 R n).comp contDiff_fst).mul contDiff_const
  have hsub : ContDiff ℝ n
      (fun p : ℝ × Matrix ι ι ℂ => p.2 - circleMap c R p.1 • (1 : Matrix ι ι ℂ)) := by
    refine contDiff_snd.sub ?_
    exact (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := Matrix ι ι ℂ)).contDiff.comp
      (((contDiff_circleMap' c R n).comp contDiff_fst).prodMk contDiff_const)
  intro p hp
  obtain ⟨u, hu⟩ := hp
  have hinv : ContDiffAt ℝ n Ring.inverse (p.2 - circleMap c R p.1 • (1 : Matrix ι ι ℂ)) := by
    rw [← hu]
    exact contDiffAt_ringInverse ℝ u
  have hcomp : ContDiffAt ℝ n (fun p : ℝ × Matrix ι ι ℂ =>
      Ring.inverse (p.2 - circleMap c R p.1 • (1 : Matrix ι ι ℂ))) p :=
    ContDiffAt.comp (g := Ring.inverse) p hinv hsub.contDiffAt
  have hall : ContDiffAt ℝ n (circleIntegrand (ι := ι) c R) p :=
    (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ) (E := Matrix ι ι ℂ)).contDiff.contDiffAt.comp p
      (hγ'.contDiffAt.prodMk hcomp)
  exact hall.contDiffWithinAt

/-- JRS07's integral along a fixed circle is `Cⁿ` in the matrix, where the circle avoids the
spectrum. -/
theorem contDiffOn_gc (c : ℂ) (R : ℝ) (n : ℕ) : ContDiffOn ℝ n (gc (ι := ι) c R) (goodSet c R) := by
  have h := contDiffOn_parametric (V := Matrix ι ι ℂ) (a := 0) (b := 2 * Real.pi)
    (by positivity) n (Matrix ι ι ℂ) (circleIntegrand c R) (tubeSet c R)
    (isOpen_tubeSet' c R) (contDiffOn_circleIntegrand c R n)
  exact h.const_smul _

theorem gc_eq_rieszIntegral (c : ℂ) (R : ℝ) {A : Matrix ι ι ℂ} (hA : A ∈ goodSet c R) :
    gc c R A = RIESZ.rieszIntegral A (circleMap c R) 0 (2 * Real.pi) := by
  have hγ : IsPiecewiseC1 (circleMap c R) 0 (2 * Real.pi) := isPiecewiseC1_circle c R
  rw [gc, RIESZ.rieszIntegral, matrixPathIntegral_eq_integral hγ (F := fun z => (A - z • 1)⁻¹)]
  · simp only [Matrix.nonsing_inv_eq_ringInverse]
    rfl
  · simpa only [Matrix.nonsing_inv_eq_ringInverse] using
      RIESZ.continuousOn_resolvent hγ.reg.cont hA

end QCertBench.ADIABATIC
