import QCertBench.ADIABATIC.Family

/-!
# ADIABATIC: `m(s)` and `g(s)` as functions of `s`

The integrals in JRS07's Theorem 3 (arXiv:quant-ph/0603175v3) contain `m(s)` and `g(s)`. JRS07 say
nothing about their regularity; in Lean the integral of a non-integrable function is `0`, so the
statement claims it (`ITEM.md`, R11). This module proves it:
* `exists_near_eigen`: each eigenvalue of `A'` lies within `‖A - A'‖` of one of `A`;
* `near_eigen`: on `[0, T]` the band matches under this correspondence, by the gap of (iii);
* `count_le_eventually`: `m` is lower semicontinuous (it can only drop at a crossing, not rise);
* `continuousOn_gapAt`: `g` is continuous;
* `integrable_formP`, `integrable_formH`: both integrands are integrable.
-/

namespace QCertBench.ADIABATIC

open Set Matrix Filter Topology MeasureTheory QCertBench.CAUCHY QCertBench.RIESZ
open scoped Matrix.Norms.L2Operator

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local instance : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.complete ℂ _

theorem finite_realSpectrum {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (realSpectrum A).Finite :=
  (finite_range hA.eigenvalues).subset fun _ hx => (mem_realSpectrum_iff hA).1 hx

/-- Each eigenvalue of `A'` lies within `‖A - A'‖` of an eigenvalue of `A`. -/
theorem exists_near_eigen {A A' : Matrix ι ι ℂ} (hA : A.IsHermitian) (hA' : A'.IsHermitian) {y : ℝ}
    (hy : y ∈ realSpectrum A') : ∃ x ∈ realSpectrum A, |x - y| ≤ ‖A - A'‖ := by
  obtain ⟨j', rfl⟩ := (mem_realSpectrum_iff hA').1 hy
  have : Nonempty ι := ⟨j'⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min (fun j => |hA.eigenvalues j - hA'.eigenvalues j'|)
  refine ⟨_, eigenvalue_mem_realSpectrum hA j₀, ?_⟩
  by_contra hlt
  push Not at hlt
  have hd : 0 < |hA.eigenvalues j₀ - hA'.eigenvalues j'| := (norm_nonneg _).trans_lt hlt
  generalize hdd : |hA.eigenvalues j₀ - hA'.eigenvalues j'| = d at hlt hd hj₀
  set y := hA'.eigenvalues j' with hy
  let r : Matrix ι ι ℂ := hermFun hA fun u => (u - (y : ℂ))⁻¹
  have hne : ∀ j, ((hA.eigenvalues j : ℂ) - (y : ℂ)) ≠ 0 := fun j h => by
    have h1 : |hA.eigenvalues j - y| = 0 := by
      rw [abs_eq_zero, sub_eq_zero]
      exact Complex.ofReal_injective (sub_eq_zero.1 h)
    have h2 := hj₀ j
    rw [h1] at h2
    exact absurd hd (not_lt.2 h2)
  have hr : ‖r‖ ≤ d⁻¹ := norm_hermFun_le hA _ (inv_nonneg.2 hd.le) fun j => by
    rw [norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact inv_anti₀ hd (hj₀ j)
  have hrA : r * (A - (y : ℂ) • (1 : Matrix ι ι ℂ)) = 1 := by
    have h1 : A - (y : ℂ) • (1 : Matrix ι ι ℂ) = hermFun hA fun u => u - (y : ℂ) := by
      rw [hermFun_sub hA (fun u => u) (fun _ => (y : ℂ)), hermFun_id, hermFun_const]
    rw [h1, hermFun_mul, ← hermFun_one hA]
    exact hermFun_congr hA fun j => inv_mul_cancel₀ (hne j)
  have hT : ‖r * (A - A')‖ < 1 := by
    calc ‖r * (A - A')‖ ≤ ‖r‖ * ‖A - A'‖ := norm_mul_le _ _
      _ ≤ d⁻¹ * ‖A - A'‖ := by gcongr
      _ < d⁻¹ * d := by
          exact mul_lt_mul_of_pos_left hlt (inv_pos.2 hd)
      _ = 1 := inv_mul_cancel₀ hd.ne'
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hT
  have he : r * (A' - (y : ℂ) • (1 : Matrix ι ι ℂ)) = 1 - r * (A - A') := by
    have : A' - (y : ℂ) • (1 : Matrix ι ι ℂ) = (A - (y : ℂ) • (1 : Matrix ι ι ℂ)) - (A - A') := by
      abel
    rw [this, mul_sub, hrA]
  have hleft : ((↑u⁻¹ : Matrix ι ι ℂ) * r) * (A' - (y : ℂ) • (1 : Matrix ι ι ℂ)) = 1 := by
    rw [mul_assoc, he, ← hu, Units.inv_mul]
  exact not_isUnit_eigen hA' j'
    ((Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hleft))

theorem band_transfer {x y bm bp bm' bp' ε g₀ : ℝ} (hε : 2 * ε ≤ g₀) (hxy : |x - y| ≤ ε)
    (hm : |bm - bm'| ≤ ε) (hp : |bp - bp'| ≤ ε) (h1 : g₀ < |bp' - y|) (h2 : g₀ < |bm' - y|)
    (hy : y ∈ Icc bm' bp') : x ∈ Icc bm bp := by
  obtain ⟨hxy1, hxy2⟩ := abs_le.1 hxy
  obtain ⟨hm1, hm2⟩ := abs_le.1 hm
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  rw [abs_of_nonneg (sub_nonneg.2 hy.2)] at h1
  rw [abs_of_nonpos (sub_nonpos.2 hy.1)] at h2
  constructor <;> linarith

variable {H H' H'' : ℝ → Matrix ι ι ℂ} {bm bp : ℝ → ℝ} {T g₀ : ℝ}

/-- Eigenvalues of `H(s')` and `H(s)` for near `s`, `s'`: within `ε`, and the band matches. -/
theorem near_eigen (hc : GeneralConditions T g₀ H H' H'' bm bp) {s s' ε : ℝ} (hs : s ∈ Icc 0 T)
    (hs' : s' ∈ Icc 0 T) (hH : ‖H s - H s'‖ ≤ ε) (hm : |bm s - bm s'| ≤ ε) (hp : |bp s - bp s'| ≤ ε)
    (hε : 2 * ε ≤ g₀) {y : ℝ} (hy : y ∈ realSpectrum (H s')) :
    ∃ x ∈ realSpectrum (H s), |x - y| ≤ ε ∧ (x ∈ Icc (bm s) (bp s) ↔ y ∈ Icc (bm s') (bp s')) := by
  obtain ⟨x, hx, hxy⟩ := exists_near_eigen (hc.isHermitian s hs) (hc.isHermitian s' hs') hy
  have hxy' := hxy.trans hH
  refine ⟨x, hx, hxy', ?_, ?_⟩
  · intro h
    exact band_transfer hε (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      (hc.gap s hs x hx).1 (hc.gap s hs x hx).2 h
  · intro h
    exact band_transfer hε hxy' hm hp (hc.gap s' hs' y hy).1 (hc.gap s' hs' y hy).2 h

theorem eventually_near (hc : GeneralConditions T g₀ H H' H'' bm bp) {s₀ ε : ℝ}
    (hs₀ : s₀ ∈ Icc 0 T) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Icc 0 T] s₀, s ∈ Icc 0 T ∧ ‖H s - H s₀‖ ≤ ε ∧ |bm s - bm s₀| ≤ ε ∧ |bp s - bp s₀| ≤ ε := by
  have n1 := Metric.continuousWithinAt_iff'.1 (continuousOn_of_isC2 hc.isC2 s₀ hs₀) ε hε
  have n2 := Metric.continuousWithinAt_iff'.1 (hc.continuousOn_bm s₀ hs₀) ε hε
  have n3 := Metric.continuousWithinAt_iff'.1 (hc.continuousOn_bp s₀ hs₀) ε hε
  filter_upwards [n1, n2, n3, self_mem_nhdsWithin] with s h1 h2 h3 hs
  rw [dist_eq_norm] at h1
  rw [Real.dist_eq] at h2 h3
  exact ⟨hs, h1.le, h2.le, h3.le⟩

/-! ### `m(s)` -/

theorem exists_sep {F : Set ℝ} (hF : F.Finite) : ∃ δ > 0, ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ |x - y| := by
  let D : Set ℝ := (fun p : ℝ × ℝ => |p.1 - p.2|) '' {p ∈ F ×ˢ F | p.1 ≠ p.2}
  have hD : D.Finite := ((hF.prod hF).subset (sep_subset _ _)).image _
  by_cases hne : D.Nonempty
  · obtain ⟨d, ⟨⟨a, b⟩, ⟨-, hab⟩, rfl⟩, hmin⟩ := Set.exists_min_image D id hD hne
    refine ⟨_, abs_pos.2 (sub_ne_zero.2 hab), fun x hx y hy hxy => hmin _ ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩⟩
  · refine ⟨1, one_pos, fun x hx y hy hxy => absurd ⟨_, ⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩⟩ hne⟩

/-- `m` can only rise near a point: it is lower semicontinuous. -/
theorem count_le_eventually (hc : GeneralConditions T g₀ H H' H'' bm bp) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc 0 T) : ∀ᶠ s in 𝓝[Icc 0 T] s₀, count H bm bp s₀ ≤ count H bm bp s := by
  have hA₀ := hc.isHermitian s₀ hs₀
  obtain ⟨δ, hδ, hsep⟩ := exists_sep (finite_realSpectrum hA₀)
  have hε : 0 < min (g₀ / 2) (δ / 3) := lt_min (half_pos hc.g₀_pos) (by positivity)
  have hε1 : 2 * min (g₀ / 2) (δ / 3) ≤ g₀ := by
    have := min_le_left (g₀ / 2) (δ / 3)
    linarith
  have hε2 : 2 * min (g₀ / 2) (δ / 3) < δ := by
    have := min_le_right (g₀ / 2) (δ / 3)
    linarith
  generalize min (g₀ / 2) (δ / 3) = ε at hε hε1 hε2
  filter_upwards [eventually_near hc hs₀ hε] with s hs
  obtain ⟨hs, h1, h2, h3⟩ := hs
  have hA := hc.isHermitian s hs
  choose! f hf using fun y (hy : y ∈ realSpectrum (H s₀)) => near_eigen hc hs hs₀ h1 h2 h3 hε1 hy
  simp only [count, Nat.cast_le, bandCount]
  refine Set.ncard_le_ncard_of_injOn f (fun y hy => ?_) (fun y hy y' hy' hff => ?_)
    ((finite_realSpectrum hA).inter_of_left _)
  · exact ⟨(hf y hy.1).1, ((hf y hy.1).2.2).2 hy.2⟩
  · by_contra hne
    have h4 := hsep y hy.1 y' hy'.1 hne
    have h5 := (hf y hy.1).2.1
    have h6 := (hf y' hy'.1).2.1
    rw [hff] at h5
    have h7 : |y - y'| ≤ |f y' - y| + |f y' - y'| := by
      calc |y - y'| = |(f y' - y') - (f y' - y)| := by congr 1; ring
        _ ≤ _ := (abs_sub _ _).trans (by linarith [abs_nonneg (f y' - y)])
    linarith

theorem aemeasurable_count (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    AEMeasurable (count H bm bp) (volume.restrict (Ioc 0 s)) := by
  have hlsc : LowerSemicontinuousOn (count H bm bp) (Icc 0 T) := fun x hx y hy => by
    filter_upwards [count_le_eventually hc hx] with s h
    exact lt_of_lt_of_le hy h
  have hnn : ∀ s, 0 ≤ count H bm bp s := fun s => Nat.cast_nonneg _
  have hM : Measurable ((Icc 0 T).indicator (count H bm bp)) := by
    refine measurable_of_Ioi fun a => ?_
    by_cases ha : a < 0
    · have : (Icc 0 T).indicator (count H bm bp) ⁻¹' Ioi a = univ := by
        ext s
        simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
        exact ha.trans_le (indicator_nonneg (fun s _ => hnn s) s)
      rw [this]
      exact MeasurableSet.univ
    · push Not at ha
      obtain ⟨u, hu, e⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.1 hlsc a
      have : (Icc 0 T).indicator (count H bm bp) ⁻¹' Ioi a = Icc 0 T ∩ u := by
        rw [← e]
        ext s
        by_cases hs : s ∈ Icc 0 T
        · simp [hs]
        · simp [hs, not_lt.2 ha]
      rw [this]
      exact measurableSet_Icc.inter hu.measurableSet
  refine ⟨_, hM, ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
  have hu' : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.trans hs.2⟩
  exact (indicator_of_mem hu' (count H bm bp)).symm

theorem count_nonneg (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (s : ℝ) : 0 ≤ count H bm bp s :=
  Nat.cast_nonneg _

theorem count_le_card (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    count H bm bp s ≤ Fintype.card ι := by
  have := bandCount_le_card (hc.isHermitian s hs) (bm s) (bp s)
  simp only [count]
  exact_mod_cast this

/-! ### `g(s)` -/

theorem gap_approx (hc : GeneralConditions T g₀ H H' H'' bm bp) {s s' ε : ℝ} (hs : s ∈ Icc 0 T)
    (hs' : s' ∈ Icc 0 T) (hH : ‖H s - H s'‖ ≤ ε) (hm : |bm s - bm s'| ≤ ε) (hp : |bp s - bp s'| ≤ ε)
    (hε : 2 * ε ≤ g₀) {d : ℝ} (hd : d ∈ gapSet (H s') (bm s') (bp s')) :
    ∃ d' ∈ gapSet (H s) (bm s) (bp s), |d' - d| ≤ 2 * ε := by
  obtain ⟨x, ⟨hx, hxb⟩, y, ⟨hy, hyb⟩, rfl⟩ := hd
  obtain ⟨x', hx', h1, h2⟩ := near_eigen hc hs hs' hH hm hp hε hx
  obtain ⟨y', hy', h3, h4⟩ := near_eigen hc hs hs' hH hm hp hε hy
  refine ⟨|x' - y'|, ⟨x', ⟨hx', h2.2 hxb⟩, y', ⟨hy', fun h => hyb (h4.1 h)⟩, rfl⟩, ?_⟩
  refine (abs_abs_sub_abs_le _ _).trans ?_
  calc |x' - y' - (x - y)| = |(x' - x) - (y' - y)| := by congr 1; ring
    _ ≤ |x' - x| + |y' - y| := abs_sub _ _
    _ ≤ 2 * ε := by linarith

theorem sInf_close {D D' : Set ℝ} (hb : BddBelow D) (hb' : BddBelow D') {η : ℝ} (hη : 0 ≤ η)
    (h1 : ∀ d ∈ D, ∃ d' ∈ D', |d' - d| ≤ η) (h2 : ∀ d' ∈ D', ∃ d ∈ D, |d - d'| ≤ η) :
    |sInf D - sInf D'| ≤ η := by
  by_cases hne : D.Nonempty
  · obtain ⟨d₀, hd₀⟩ := hne
    obtain ⟨d₀', hd₀', -⟩ := h1 d₀ hd₀
    rw [abs_le]
    constructor
    · have : sInf D' - η ≤ sInf D := le_csInf ⟨d₀, hd₀⟩ fun d hd => by
        obtain ⟨d', hd', h⟩ := h1 d hd
        have h3 := csInf_le hb' hd'
        linarith [(abs_le.1 h).2]
      linarith
    · have : sInf D - η ≤ sInf D' := le_csInf ⟨d₀', hd₀'⟩ fun d' hd' => by
        obtain ⟨d, hd, h⟩ := h2 d' hd'
        have h3 := csInf_le hb hd
        linarith [(abs_le.1 h).2]
      linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    have hne' : D' = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro d' hd'
      obtain ⟨d, hd, -⟩ := h2 d' hd'
      rw [hne] at hd
      exact hd
    rw [hne, hne', Real.sInf_empty, sub_self, abs_zero]
    exact hη

/-- **`g` is continuous** on `[0, T]`. -/
theorem continuousOn_gapAt (hc : GeneralConditions T g₀ H H' H'' bm bp) :
    ContinuousOn (gapAt H bm bp) (Icc 0 T) := by
  intro s₀ hs₀
  refine Metric.continuousWithinAt_iff'.2 fun e he => ?_
  have hε : 0 < min (g₀ / 2) (e / 3) := lt_min (half_pos hc.g₀_pos) (by positivity)
  have hε1 : 2 * min (g₀ / 2) (e / 3) ≤ g₀ := by
    have := min_le_left (g₀ / 2) (e / 3)
    linarith
  have hε2 : 2 * min (g₀ / 2) (e / 3) < e := by
    have := min_le_right (g₀ / 2) (e / 3)
    linarith
  generalize min (g₀ / 2) (e / 3) = ε at hε hε1 hε2
  filter_upwards [eventually_near hc hs₀ hε] with s hs
  obtain ⟨hs, h1, h2, h3⟩ := hs
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (sInf_close (bddBelow_gapSet _ _ _) (bddBelow_gapSet _ _ _) (by positivity)
    (fun d hd => ?_) (fun d' hd' => ?_)) hε2
  · obtain ⟨d', hd', h⟩ := gap_approx hc hs₀ hs (by rwa [norm_sub_rev]) (by rwa [abs_sub_comm])
      (by rwa [abs_sub_comm]) hε1 hd
    exact ⟨d', hd', h⟩
  · exact gap_approx hc hs hs₀ h1 h2 h3 hε1 hd'

theorem gapAt_nonneg (H : ℝ → Matrix ι ι ℂ) (bm bp : ℝ → ℝ) (s : ℝ) : 0 ≤ gapAt H bm bp s :=
  bandGap_nonneg _ _ _

/-- `1/g ≤ 1/g₀`, also when the band or the rest of the spectrum is empty. -/
theorem gapAt_inv_le (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (gapAt H bm bp s)⁻¹ ≤ g₀⁻¹ := by
  by_cases hne : (gapSet (H s) (bm s) (bp s)).Nonempty
  · refine inv_anti₀ hc.g₀_pos (le_csInf hne ?_)
    rintro d ⟨x, ⟨-, hxb⟩, y, ⟨hy, hyb⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hc.gap s hs y hy
    rw [mem_Icc, not_and_or, not_le, not_le] at hyb
    rcases hyb with hyb | hyb
    · rw [abs_of_pos (by linarith [hxb.1])]
      rw [abs_of_nonneg (by linarith)] at h2
      linarith [hxb.1]
    · rw [abs_of_neg (by linarith [hxb.2])]
      rw [abs_of_nonpos (by linarith)] at h1
      linarith [hxb.2]
  · rw [not_nonempty_iff_eq_empty] at hne
    have : gapAt H bm bp s = 0 := by
      show sInf (gapSet (H s) (bm s) (bp s)) = 0
      rw [hne, Real.sInf_empty]
    rw [this, _root_.inv_zero]
    exact (inv_pos.2 hc.g₀_pos).le

/-! ### Integrability -/

theorem integrable_mul {φ c : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hφ : AEStronglyMeasurable φ (volume.restrict (Ioc 0 s))) {K : ℝ}
    (hK : ∀ u ∈ Ioc 0 s, ‖φ u‖ ≤ K) (hc : ContinuousOn c (Icc 0 s)) :
    IntervalIntegrable (fun u => φ u * c u) volume 0 s := by
  obtain ⟨Kc, hKc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs]
  refine Integrable.of_bound
    (hφ.mul ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) (K * Kc) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_
  rw [norm_mul]
  exact mul_le_mul (hK u hu) (hKc u (Ioc_subset_Icc_self hu)) (norm_nonneg _)
    ((norm_nonneg _).trans (hK u hu))

/-- The factors of the integrands: `m^p √m^q (1/g)^r` is measurable and bounded. -/
theorem factor_bound (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T)
    (p q r : ℕ) :
    AEStronglyMeasurable (fun u => count H bm bp u ^ p * √(count H bm bp u) ^ q *
      (gapAt H bm bp u)⁻¹ ^ r) (volume.restrict (Ioc 0 s)) ∧
    ∃ K, ∀ u ∈ Ioc 0 s, ‖count H bm bp u ^ p * √(count H bm bp u) ^ q *
      (gapAt H bm bp u)⁻¹ ^ r‖ ≤ K := by
  have hm := aemeasurable_count hc hs
  have hsub : Ioc 0 s ⊆ Icc 0 T := fun u hu => ⟨hu.1.le, hu.2.trans hs.2⟩
  have hg : AEMeasurable (gapAt H bm bp) (volume.restrict (Ioc 0 s)) :=
    ((continuousOn_gapAt hc).mono hsub).aestronglyMeasurable measurableSet_Ioc |>.aemeasurable
  have hsq : AEMeasurable (fun u => √(count H bm bp u)) (volume.restrict (Ioc 0 s)) :=
    Real.continuous_sqrt.measurable.comp_aemeasurable hm
  refine ⟨((hm.pow_const p).mul (hsq.pow_const q)).mul (hg.inv.pow_const r) |>.aestronglyMeasurable,
    (Fintype.card ι : ℝ) ^ p * √(Fintype.card ι : ℝ) ^ q * g₀⁻¹ ^ r, fun u hu => ?_⟩
  have hu' := hsub hu
  have h1 := count_nonneg H bm bp u
  have h2 := count_le_card hc hu'
  have h3 : 0 ≤ (gapAt H bm bp u)⁻¹ := inv_nonneg.2 (gapAt_nonneg _ _ _ _)
  have h4 := gapAt_inv_le hc hu'
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr

/-- The integrand pieces: `m^p √m^q (1/g)^r c` is integrable for continuous `c`. -/
theorem integrable_factor (hc : GeneralConditions T g₀ H H' H'' bm bp) {s : ℝ} (hs : s ∈ Icc 0 T)
    (p q r : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    IntervalIntegrable (fun u => count H bm bp u ^ p * √(count H bm bp u) ^ q *
      (gapAt H bm bp u)⁻¹ ^ r * f u) volume 0 s := by
  obtain ⟨h1, K, h2⟩ := factor_bound hc hs p q r
  exact integrable_mul hs.1 h1 h2 (hf.mono (Icc_subset_Icc_right hs.2))

end QCertBench.ADIABATIC
