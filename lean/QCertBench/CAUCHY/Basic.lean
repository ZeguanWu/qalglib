import QCertBench.CAUCHY.SanityDefs

/-!
# CAUCHY: paths, primitives and the grid of segments

The scalar core of `QCertBench.CAUCHY.Main`. The route is Wedhorn's proof of Thm 3.12: cut the
homotopy into a grid of small cells, each inside a disc in `U`, and compare the polygons of its rows.
Mathlib's primitive on a convex set (`Convex.exists_forall_hasDerivWithinAt`) replaces Wedhorn's
Poincaré lemma.
-/

namespace QCertBench.CAUCHY

open MeasureTheory Set Filter
open scoped Topology Interval

/-- What the proofs use of a piecewise `C¹` path: continuity, a derivative off a countable set, and
an integrable derivative. -/
structure Reg (γ : ℝ → ℂ) (a b : ℝ) : Prop where
  le : a ≤ b
  cont : ContinuousOn γ (Icc a b)
  diff : ∃ P : Set ℝ, P.Countable ∧ ∀ t ∈ Ioo a b, t ∉ P → DifferentiableAt ℝ γ t
  intble : IntervalIntegrable (deriv γ) volume a b

theorem Reg.of_contDiffOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (h : ContDiffOn ℝ 1 γ (Icc a b)) :
    Reg γ a b := by
  have hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t := fun t ht =>
    (h.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  refine ⟨hab, h.continuousOn, ⟨∅, countable_empty, fun t ht _ => hdiff t ht⟩, ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  have hc : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) :=
    h.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) hab
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at hi ⊢
  refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioo
  exact ((hdiff t ht).hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hlt t (Ioo_subset_Icc_self ht)))

theorem IsPiecewiseC1.reg {γ : ℝ → ℂ} {a b : ℝ} (h : IsPiecewiseC1 γ a b) : Reg γ a b := by
  induction h with
  | piece hab h => exact Reg.of_contDiffOn hab h
  | @trans a b c _ _ h₁ h₂ =>
    obtain ⟨P₁, hP₁, hd₁⟩ := h₁.diff
    obtain ⟨P₂, hP₂, hd₂⟩ := h₂.diff
    refine ⟨h₁.le.trans h₂.le, ?_, ⟨P₁ ∪ P₂ ∪ {b}, ((hP₁.union hP₂).union (countable_singleton b)),
      ?_⟩, h₁.intble.trans h₂.intble⟩
    · rw [← Icc_union_Icc_eq_Icc h₁.le h₂.le]
      exact h₁.cont.union_of_isClosed h₂.cont isClosed_Icc isClosed_Icc
    · intro t ht hP
      simp only [mem_union, mem_singleton_iff, not_or] at hP
      rcases lt_or_gt_of_ne hP.2 with hl | hg
      · exact hd₁ t ⟨ht.1, hl⟩ hP.1.1
      · exact hd₂ t ⟨hg, ht.2⟩ hP.1.2

/-- A continuous factor times the derivative of the path is integrable. -/
theorem Reg.integrable_mul {γ : ℝ → ℂ} {a b : ℝ} (h : Reg γ a b) {φ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc a b)) {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d) (hd : d ≤ b) :
    IntervalIntegrable (fun t => φ t * deriv γ t) volume c d := by
  have hi : IntervalIntegrable (deriv γ) volume c d :=
    h.intble.mono_set (by
      rw [uIcc_of_le hcd, uIcc_of_le h.le]
      exact Icc_subset_Icc hc hd)
  refine hi.continuousOn_mul (hφ.mono ?_)
  rw [uIcc_of_le hcd]
  exact Icc_subset_Icc hc hd

/-- The fundamental theorem along a piece of a path, for a primitive on an open set around it. -/
theorem Reg.ftc {γ : ℝ → ℂ} {a b : ℝ} (h : Reg γ a b) {c d : ℝ} (hc : a ≤ c) (hcd : c ≤ d)
    (hd : d ≤ b) {f g : ℂ → ℂ} {V : Set ℂ} (_hV : IsOpen V) (hf : ContinuousOn f V)
    (hg : ∀ z ∈ V, HasDerivAt g (f z) z) (hm : ∀ t ∈ Icc c d, γ t ∈ V) :
    ∫ t in c..d, f (γ t) * deriv γ t = g (γ d) - g (γ c) := by
  have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc hd
  have hγ : ContinuousOn γ (Icc c d) := h.cont.mono hsub
  have hgc : ContinuousOn g V := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hφ : ContinuousOn (fun t => f (γ t)) (Icc c d) :=
    hf.comp hγ hm
  have hcomp : ContinuousOn (fun t => g (γ t)) (Icc c d) := hgc.comp hγ hm
  obtain ⟨P, hP, hdP⟩ := h.diff
  have hi : IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume c d := by
    have hi' : IntervalIntegrable (deriv γ) volume c d :=
      h.intble.mono_set (by
        rw [uIcc_of_le hcd, uIcc_of_le h.le]
        exact hsub)
    refine hi'.continuousOn_mul ?_
    rwa [uIcc_of_le hcd]
  refine integral_eq_of_hasDerivAt_off_countable_of_le (fun t => g (γ t))
    (fun t => f (γ t) * deriv γ t) hcd hP hcomp ?_ hi
  intro t ht
  have htI : t ∈ Ioo c d := ht.1
  have htab : t ∈ Ioo a b := ⟨hc.trans_lt htI.1, htI.2.trans_le hd⟩
  have hγd := (hdP t htab ht.2).hasDerivAt
  have h2 : HasDerivAt (fun t => g (γ t)) (deriv γ t • f (γ t)) t :=
    (hg (γ t) (hm t (Ioo_subset_Icc_self htI))).scomp t hγd
  simpa [smul_eq_mul, mul_comm] using h2

/-- A holomorphic function has a primitive on a convex open set. -/
theorem exists_primitive {V : Set ℂ} (hc : Convex ℝ V) (ho : IsOpen V) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f V) : ∃ g : ℂ → ℂ, ∀ z ∈ V, HasDerivAt g (f z) z := by
  obtain ⟨g, hg⟩ := hc.exists_forall_hasDerivWithinAt hf
  exact ⟨g, fun z hz => (hg z hz).hasDerivAt (ho.mem_nhds hz)⟩

/-- The segment from `x` to `y`, on `[0, 1]`. -/
noncomputable def line (x y : ℂ) : ℝ → ℂ := fun t => x + t * (y - x)

theorem reg_line (x y : ℂ) : Reg (line x y) 0 1 := by
  refine Reg.of_contDiffOn zero_le_one (ContDiff.contDiffOn ?_)
  unfold line
  have : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  exact contDiff_const.add (this.mul contDiff_const)

/-- The integral of `f` along the segment from `x` to `y`. -/
noncomputable def seg (f : ℂ → ℂ) (x y : ℂ) : ℂ := pathIntegral (line x y) 0 1 f

theorem seg_eq {f g : ℂ → ℂ} {V : Set ℂ} (hc : Convex ℝ V) (ho : IsOpen V)
    (hf : ContinuousOn f V) (hg : ∀ z ∈ V, HasDerivAt g (f z) z) {x y : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) : seg f x y = g y - g x := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, line x y t ∈ V := by
    intro t ht
    have := hc.add_smul_sub_mem hx hy ht
    simpa [line, Complex.real_smul] using this
  have := (reg_line x y).ftc le_rfl zero_le_one le_rfl ho hf hg hm
  simpa [seg, pathIntegral, line] using this

theorem seg_self (f : ℂ → ℂ) (x : ℂ) : seg f x x = 0 := by
  have : deriv (line x x) = fun _ => 0 := by
    funext t
    have : line x x = fun _ => x := by
      funext t
      simp [line]
    rw [this]
    simp
  simp [seg, pathIntegral, this]

/-- **Wedhorn Thm 3.12, Cor. 3.14, in one lemma.** If the two sides of a homotopy give the same
segment integrals, the integrals along its bottom and its top agree. -/
theorem grid_core {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {a b : ℝ}
    (hab : a ≤ b) {H : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ Icc 0 1))
    (hm : ∀ t ∈ Icc a b, ∀ s ∈ Icc (0 : ℝ) 1, H t s ∈ U)
    (hside : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      seg f (H a s) (H a s') = seg f (H b s) (H b s'))
    {γ₀ γ₁ : ℝ → ℂ} (h₀ : Reg γ₀ a b) (h₁ : Reg γ₁ a b) (e₀ : ∀ t ∈ Icc a b, H t 0 = γ₀ t)
    (e₁ : ∀ t ∈ Icc a b, H t 1 = γ₁ t) :
    pathIntegral γ₀ a b f = pathIntegral γ₁ a b f := by
  classical
  set R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1 with hRdef
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hK : IsCompact (Function.uncurry H '' R) := hRc.image_of_continuousOn hc
  have hKU : Function.uncurry H '' R ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact hm p.1 hp.1 p.2 hp.2
  obtain ⟨r, hr, hth⟩ := hK.exists_thickening_subset_open hU hKU
  have hballU : ∀ p ∈ R, Metric.ball (Function.uncurry H p) r ⊆ U := fun p hp =>
    (Metric.ball_subset_thickening (mem_image_of_mem _ hp) r).trans hth
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.1
    (hRc.uniformContinuousOn_of_continuous hc) r hr
  obtain ⟨N, hNpos, hNt, hNs⟩ : ∃ N : ℕ, 0 < N ∧ (b - a) / N < δ ∧ 1 / (N : ℝ) < δ := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (b - a) 1 / δ)
    have hmaxpos : 0 < max (b - a) 1 := lt_max_of_lt_right one_pos
    have hNr : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    have hlt : max (b - a) 1 < N * δ := by rwa [div_lt_iff₀ hδ] at hN
    refine ⟨N, by exact_mod_cast hNr, ?_, ?_⟩
    · rw [div_lt_iff₀ hNr]
      nlinarith [le_max_left (b - a) 1]
    · rw [div_lt_iff₀ hNr]
      nlinarith [le_max_right (b - a) 1]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.2 hab) hNr.le
  set τ : ℕ → ℝ := fun i => a + i * ((b - a) / N) with hτ
  set σ : ℕ → ℝ := fun j => j * (1 / (N : ℝ)) with hσ
  have hτ_succ : ∀ i, τ (i + 1) = τ i + (b - a) / N := by
    intro i
    simp only [hτ]
    push_cast
    ring
  have hσ_succ : ∀ j, σ (j + 1) = σ j + 1 / (N : ℝ) := by
    intro j
    simp only [hσ]
    push_cast
    ring
  have hτ_N : τ N = b := by
    simp only [hτ]
    field_simp
    ring
  have hτ_0 : τ 0 = a := by simp [hτ]
  have hσ_N : σ N = 1 := by
    simp only [hσ]
    field_simp
  have hσ_0 : σ 0 = 0 := by simp [hσ]
  have hτ_mem : ∀ i, i ≤ N → τ i ∈ Icc a b := by
    intro i hi
    have hiR : (i : ℝ) ≤ N := by exact_mod_cast hi
    constructor
    · simp only [hτ]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hstep]
    · have : τ i ≤ τ N := by
        simp only [hτ]
        nlinarith
      linarith
  have hσ_mem : ∀ j, j ≤ N → σ j ∈ Icc (0 : ℝ) 1 := by
    intro j hj
    have hjR : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hpos : (0 : ℝ) ≤ 1 / N := by positivity
    constructor
    · simp only [hσ]
      positivity
    · have : σ j ≤ σ N := by
        simp only [hσ]
        nlinarith
      linarith
  -- Points near a grid point stay in the disc around it.
  have hnear : ∀ i j, i ≤ N → j ≤ N → ∀ t s, t ∈ Icc a b → s ∈ Icc (0 : ℝ) 1 →
      |t - τ i| ≤ (b - a) / N → |s - σ j| ≤ 1 / (N : ℝ) →
      H t s ∈ Metric.ball (H (τ i) (σ j)) r := by
    intro i j hi hj t s ht hs h1 h2
    have hd := hdist (t, s) ⟨ht, hs⟩ (τ i, σ j) ⟨hτ_mem i hi, hσ_mem j hj⟩ (by
      rw [Prod.dist_eq]
      exact max_lt (by rw [Real.dist_eq]; exact h1.trans_lt hNt)
        (by rw [Real.dist_eq]; exact h2.trans_lt hNs))
    simpa [Metric.mem_ball, Function.uncurry] using hd
  have hball : ∀ i j, i ≤ N → j ≤ N → Metric.ball (H (τ i) (σ j)) r ⊆ U := fun i j hi hj =>
    hballU (τ i, σ j) ⟨hτ_mem i hi, hσ_mem j hj⟩
  have hprim : ∀ i j, i ≤ N → j ≤ N → ∃ g : ℂ → ℂ,
      ∀ z ∈ Metric.ball (H (τ i) (σ j)) r, HasDerivAt g (f z) z := fun i j hi hj =>
    exists_primitive (convex_ball _ _) Metric.isOpen_ball (hf.mono (hball i j hi hj))
  have hfcont : ∀ i j, i ≤ N → j ≤ N → ContinuousOn f (Metric.ball (H (τ i) (σ j)) r) :=
    fun i j hi hj => hf.continuousOn.mono (hball i j hi hj)
  have habsS : |1 / (N : ℝ)| = 1 / N := abs_of_nonneg (by positivity)
  have habsT : |(b - a) / N| = (b - a) / N := abs_of_nonneg hstep
  have hzero : (0 : ℝ) ≤ 1 / N := by positivity
  -- The four corners of a cell.
  have hcell : ∀ i j, i < N → j < N →
      seg f (H (τ i) (σ j)) (H (τ (i + 1)) (σ j)) + seg f (H (τ (i + 1)) (σ j)) (H (τ (i + 1)) (σ (j + 1))) =
      seg f (H (τ i) (σ j)) (H (τ i) (σ (j + 1))) + seg f (H (τ i) (σ (j + 1))) (H (τ (i + 1)) (σ (j + 1))) := by
    intro i j hi hj
    obtain ⟨g, hg⟩ := hprim i j hi.le hj.le
    have hC := convex_ball (H (τ i) (σ j)) r
    have hO : IsOpen (Metric.ball (H (τ i) (σ j)) r) := Metric.isOpen_ball
    have hF := hfcont i j hi.le hj.le
    have hi' : i + 1 ≤ N := hi
    have hj' : j + 1 ≤ N := hj
    have p00 : H (τ i) (σ j) ∈ Metric.ball (H (τ i) (σ j)) r := Metric.mem_ball_self hr
    have p10 := hnear i j hi.le hj.le (τ (i + 1)) (σ j) (hτ_mem _ hi') (hσ_mem _ hj.le)
      (by rw [hτ_succ, add_sub_cancel_left, habsT]) (by simp)
    have p01 := hnear i j hi.le hj.le (τ i) (σ (j + 1)) (hτ_mem _ hi.le) (hσ_mem _ hj')
      (by simp [hstep]) (by rw [hσ_succ, add_sub_cancel_left, habsS])
    have p11 := hnear i j hi.le hj.le (τ (i + 1)) (σ (j + 1)) (hτ_mem _ hi') (hσ_mem _ hj')
      (by rw [hτ_succ, add_sub_cancel_left, habsT]) (by rw [hσ_succ, add_sub_cancel_left, habsS])
    rw [seg_eq hC hO hF hg p00 p10, seg_eq hC hO hF hg p10 p11, seg_eq hC hO hF hg p00 p01,
      seg_eq hC hO hF hg p01 p11]
    ring
  set S : ℕ → ℂ := fun j => ∑ i ∈ Finset.range N, seg f (H (τ i) (σ j)) (H (τ (i + 1)) (σ j)) with hS
  -- Neighbouring rows have the same polygon integral.
  have hrow : ∀ j, j < N → S j = S (j + 1) := by
    intro j hj
    have hsum := Finset.sum_congr rfl fun i (hi : i ∈ Finset.range N) =>
      hcell i j (Finset.mem_range.1 hi) hj
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have htel : ∑ i ∈ Finset.range N, seg f (H (τ (i + 1)) (σ j)) (H (τ (i + 1)) (σ (j + 1))) =
        ∑ i ∈ Finset.range N, seg f (H (τ i) (σ j)) (H (τ i) (σ (j + 1))) := by
      have h1 := Finset.sum_range_succ (fun i => seg f (H (τ i) (σ j)) (H (τ i) (σ (j + 1)))) N
      have h2 := Finset.sum_range_succ' (fun i => seg f (H (τ i) (σ j)) (H (τ i) (σ (j + 1)))) N
      have hsd := hside (σ j) (hσ_mem _ hj.le) (σ (j + 1)) (hσ_mem _ hj)
      rw [← hτ_0, ← hτ_N] at hsd
      have h3 := h1.symm.trans h2
      rw [← hsd] at h3
      exact (add_right_cancel h3).symm
    rw [htel] at hsum
    simpa [hS, add_comm] using hsum
  have hSS : S 0 = S N := by
    have : ∀ j, j ≤ N → S 0 = S j := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        exact (ih (Nat.le_of_succ_le hj)).trans (hrow j hj)
    exact this N le_rfl
  -- A boundary row is the integral along its path.
  have hedge : ∀ (γ : ℝ → ℂ) (j : ℕ), j ≤ N → Reg γ a b → (∀ t ∈ Icc a b, H t (σ j) = γ t) →
      pathIntegral γ a b f = S j := by
    intro γ j hj hreg he
    have hint : ∀ k < N, IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume (τ k) (τ (k + 1)) := by
      intro k hk
      have hγU : ∀ t ∈ Icc a b, γ t ∈ U := fun t ht => by
        rw [← he t ht]
        exact hm t ht _ (hσ_mem j hj)
      exact hreg.integrable_mul (hf.continuousOn.comp hreg.cont hγU) (hτ_mem k hk.le).1
        (by rw [hτ_succ]; linarith) (hτ_mem _ hk).2
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
    rw [hτ_0, hτ_N] at hsum
    rw [pathIntegral, ← hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    obtain ⟨g, hg⟩ := hprim k j hk'.le hj
    have hle : τ k ≤ τ (k + 1) := by rw [hτ_succ]; linarith
    have hin : ∀ t ∈ Icc (τ k) (τ (k + 1)), γ t ∈ Metric.ball (H (τ k) (σ j)) r := by
      intro t ht
      have htab : t ∈ Icc a b := Icc_subset_Icc (hτ_mem k hk'.le).1 (hτ_mem _ hk').2 ht
      rw [← he t htab]
      refine hnear k j hk'.le hj t (σ j) htab (hσ_mem j hj) ?_ (by simp)
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
      have := ht.2
      rw [hτ_succ] at this
      linarith
    rw [hreg.ftc (hτ_mem k hk'.le).1 hle (hτ_mem _ hk').2 Metric.isOpen_ball
      (hfcont k j hk'.le hj) hg hin]
    have ha := hin (τ k) ⟨le_rfl, hle⟩
    have hb := hin (τ (k + 1)) ⟨hle, le_rfl⟩
    rw [seg_eq (convex_ball _ _) Metric.isOpen_ball (hfcont k j hk'.le hj) hg
      (Metric.mem_ball_self hr) (by rw [he _ (hτ_mem _ hk')]; exact hb),
      he _ (hτ_mem k hk'.le), he _ (hτ_mem _ hk')]
  have hb0 := hedge γ₀ 0 (Nat.zero_le _) h₀ (by rw [hσ_0]; exact e₀)
  have hb1 := hedge γ₁ N le_rfl h₁ (by rw [hσ_N]; exact e₁)
  rw [hb0, hb1, hSS]

end QCertBench.CAUCHY
