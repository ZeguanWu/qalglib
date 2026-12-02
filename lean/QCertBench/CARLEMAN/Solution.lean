import QCertBench.CARLEMAN.Riccati

/-!
# CARLEMAN: the instance (5.1) and its solutions

* `norm_F2r`, `inner_F1neg`, `Rnum_unit`: the instance is in Problem 1 with `‖F₂‖ = R` and value `R` of
  (2.2) for a unit initial state.
* `solves_usol`: the componentwise (5.2), `usol R φ t = (ric R φ₀ t, ric R φ₁ t)`, solves (5.1) on
  `[0, T]` while both denominators stay positive.
* `eqOn_solves`: any two solutions of (5.1) on `[0, T]` from the same initial state agree there (the
  right-hand side is Lipschitz on bounded sets; Mathlib's `ODE_solution_unique_of_mem_Icc_right`).
-/

namespace QCertBench.CARLEMAN

open QCertBench.CARLEMANLIN Set
open scoped RealInnerProductSpace NNReal

noncomputable section

lemma F2r_apply (R : ℝ) (w : Vec2 2) (i : Fin 2) : F2r R w i = R * w (i, i) :=
  rfl

lemma F1neg_apply (u : Vec 2) : F1neg u = -u := by
  simp [F1neg]

lemma sq_apply (u : Vec 2) (p q : Fin 2) : CARLEMANLIN.sq u (p, q) = u p * u q :=
  rfl

lemma norm_sq_vec (u : Vec 2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

lemma norm_sq_vec2 (w : Vec2 2) :
    ‖w‖ ^ 2 = w (0, 0) ^ 2 + w (0, 1) ^ 2 + w (1, 0) ^ 2 + w (1, 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- `‖F₂‖ = R`. -/
lemma norm_F2r {R : ℝ} (hR : 0 ≤ R) : ‖F2r R‖ = R := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hR fun w => ?_) ?_
  · have h : ‖F2r R w‖ ^ 2 ≤ (R * ‖w‖) ^ 2 := by
      rw [norm_sq_vec, F2r_apply, F2r_apply, show (R * ‖w‖) ^ 2 = R ^ 2 * ‖w‖ ^ 2 by ring,
        norm_sq_vec2]
      nlinarith [sq_nonneg R, sq_nonneg (w (0, 1)), sq_nonneg (w (1, 0)),
        mul_nonneg (sq_nonneg R) (sq_nonneg (w (0, 1))),
        mul_nonneg (sq_nonneg R) (sq_nonneg (w (1, 0)))]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg _))
      two_ne_zero).1 h
  · let w : Vec2 2 := EuclideanSpace.single (0, 0) 1
    have hw : ‖w‖ = 1 := by simp [w]
    have hFw : ‖F2r R w‖ = R := by
      have h2 : ‖F2r R w‖ ^ 2 = R ^ 2 := by
        rw [norm_sq_vec, F2r_apply, F2r_apply]
        simp [w]
      rw [← Real.sqrt_sq (norm_nonneg _), h2, Real.sqrt_sq hR]
    calc R = ‖F2r R w‖ := hFw.symm
      _ ≤ ‖F2r R‖ * ‖w‖ := (F2r R).le_opNorm w
      _ = ‖F2r R‖ := by rw [hw, mul_one]

/-- `⟨v, F₁v⟩ = −‖v‖²`. -/
lemma inner_F1neg (v : Vec 2) : ⟪v, F1neg v⟫ = -1 * ‖v‖ ^ 2 := by
  rw [F1neg_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  ring

/-- For a unit initial state, (2.2) gives `R`. -/
lemma Rnum_unit {R : ℝ} (hR : 0 ≤ R) {uin : Vec 2} (hu : ‖uin‖ = 1) :
    Rnum (F2r R) uin (-1) 0 = R := by
  rw [Rnum, norm_F2r hR, hu]
  simp

/-! ### The explicit solution -/

/-- **(5.2) componentwise**: `(ric R φ₀ t, ric R φ₁ t)`. -/
def usol (R : ℝ) (φ : Vec 2) (t : ℝ) : Vec 2 :=
  WithLp.toLp 2 fun i => ric R (φ i) t

lemma usol_apply (R : ℝ) (φ : Vec 2) (t : ℝ) (i : Fin 2) : usol R φ t i = ric R (φ i) t :=
  rfl

lemma usol_zero (R : ℝ) (φ : Vec 2) : usol R φ 0 = φ := by
  ext i
  simp [usol, ric_zero]

lemma hasDerivAt_usol {R t : ℝ} {φ : Vec 2} (h : ∀ i, den R (φ i) t ≠ 0) :
    HasDerivAt (usol R φ) (F2r R (CARLEMANLIN.sq (usol R φ t)) + F1neg (usol R φ t) + 0) t := by
  have hpi : HasDerivAt (fun s (i : Fin 2) => ric R (φ i) s)
      (fun i => -ric R (φ i) t + R * ric R (φ i) t ^ 2) t :=
    hasDerivAt_pi.2 fun i => hasDerivAt_ric (h i)
  have hc := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
    t hpi
  have hfun : usol R φ = WithLp.toLp 2 ∘ fun s (i : Fin 2) => ric R (φ i) s := rfl
  rw [PiLp.coe_symm_continuousLinearEquiv] at hc
  rw [hfun]
  convert hc using 1
  ext i
  change (F2r R (CARLEMANLIN.sq (usol R φ t)) + F1neg (usol R φ t) + 0) i =
    -ric R (φ i) t + R * ric R (φ i) t ^ 2
  rw [PiLp.add_apply, PiLp.add_apply, F2r_apply, sq_apply, F1neg_apply, PiLp.neg_apply,
    PiLp.zero_apply, usol_apply]
  ring

/-- **(5.2) solves (5.1) on `[0, T]`** while both denominators are nonzero. -/
lemma solves_usol {R T : ℝ} {φ : Vec 2} (h : ∀ t ∈ Icc 0 T, ∀ i, den R (φ i) t ≠ 0) :
    SolvesQuad (F2r R) F1neg (fun _ => 0) φ T (usol R φ) :=
  ⟨usol_zero R φ, fun t ht => (hasDerivAt_usol (h t ht)).hasDerivWithinAt⟩

/-! ### Uniqueness -/

/-- `x ↦ F₂x^{⊗2} − x` is Lipschitz on the ball of radius `M`, with constant `1 + 2RM`. -/
lemma lipschitz_rhs {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) :
    LipschitzOnWith ⟨1 + 2 * R * M, add_nonneg zero_le_one
      (mul_nonneg (mul_nonneg zero_le_two hR) hM)⟩
      (fun x : Vec 2 => F2r R (CARLEMANLIN.sq x) + F1neg x + 0) (Metric.closedBall 0 M) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have hxi : ∀ i, |x i| ≤ M := fun i => (PiLp.norm_apply_le x i).trans hx
  have hyi : ∀ i, |y i| ≤ M := fun i => (PiLp.norm_apply_le y i).trans hy
  have hF : ‖F2r R (CARLEMANLIN.sq x) - F2r R (CARLEMANLIN.sq y)‖ ≤ 2 * R * M * ‖x - y‖ := by
    have hsq : ‖F2r R (CARLEMANLIN.sq x) - F2r R (CARLEMANLIN.sq y)‖ ^ 2 ≤
        (2 * R * M * ‖x - y‖) ^ 2 := by
      rw [norm_sq_vec, mul_pow, norm_sq_vec]
      simp only [PiLp.sub_apply, F2r_apply, sq_apply]
      have k : ∀ i, (R * (x i * x i) - R * (y i * y i)) ^ 2 ≤
          (2 * R * M) ^ 2 * (x i - y i) ^ 2 := by
        intro i
        have hs : |x i + y i| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [hxi i, hyi i])
        have h4 : (x i + y i) ^ 2 ≤ (2 * M) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hs 2
        calc (R * (x i * x i) - R * (y i * y i)) ^ 2
            = R ^ 2 * (x i + y i) ^ 2 * (x i - y i) ^ 2 := by ring
          _ ≤ R ^ 2 * (2 * M) ^ 2 * (x i - y i) ^ 2 := by gcongr
          _ = (2 * R * M) ^ 2 * (x i - y i) ^ 2 := by ring
      nlinarith [k 0, k 1]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hR) hM) (norm_nonneg _)) two_ne_zero).1 hsq
  rw [dist_eq_norm, dist_eq_norm]
  change _ ≤ (1 + 2 * R * M) * _
  calc ‖F2r R (CARLEMANLIN.sq x) + F1neg x + 0 - (F2r R (CARLEMANLIN.sq y) + F1neg y + 0)‖
      = ‖(F2r R (CARLEMANLIN.sq x) - F2r R (CARLEMANLIN.sq y)) - (x - y)‖ := by
        rw [F1neg_apply, F1neg_apply]
        congr 1
        abel
    _ ≤ ‖F2r R (CARLEMANLIN.sq x) - F2r R (CARLEMANLIN.sq y)‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ 2 * R * M * ‖x - y‖ + ‖x - y‖ := by linarith
    _ = (1 + 2 * R * M) * ‖x - y‖ := by ring

lemma continuousOn_of_solves {R T : ℝ} {φ : Vec 2} {u : ℝ → Vec 2}
    (hu : SolvesQuad (F2r R) F1neg (fun _ => 0) φ T u) : ContinuousOn u (Icc 0 T) :=
  fun t ht => (hu.2 t ht).continuousWithinAt

/-- **Uniqueness**: two solutions of (5.1) on `[0, T]` from the same initial state agree on `[0, T]`. -/
lemma eqOn_solves {R T : ℝ} (hR : 0 ≤ R) {φ : Vec 2} {u w : ℝ → Vec 2}
    (hu : SolvesQuad (F2r R) F1neg (fun _ => 0) φ T u)
    (hw : SolvesQuad (F2r R) F1neg (fun _ => 0) φ T w) : EqOn u w (Icc 0 T) := by
  have hcu := continuousOn_of_solves hu
  have hcw := continuousOn_of_solves hw
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hcu
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hcw
  set M := max (max Mu Mw) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hder : ∀ {v : ℝ → Vec 2}, SolvesQuad (F2r R) F1neg (fun _ => 0) φ T v →
      ∀ t ∈ Ico 0 T, HasDerivWithinAt v
        ((fun _ x => F2r R (CARLEMANLIN.sq x) + F1neg x + 0) t (v t)) (Ici t) t := by
    intro v hv t ht
    exact (hv.2 t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ht)
  refine ODE_solution_unique_of_mem_Icc_right (s := fun _ => Metric.closedBall 0 M)
    (fun _ _ => lipschitz_rhs hR hM) hcu (hder hu) (fun t ht => ?_) hcw (hder hw)
    (fun t ht => ?_) (hu.1.trans hw.1.symm)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hMu t (Ico_subset_Icc_self ht)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hMw t (Ico_subset_Icc_self ht)).trans
      ((le_max_right _ _).trans (le_max_left _ _))

end

end QCertBench.CARLEMAN
