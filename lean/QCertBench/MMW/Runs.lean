import QCertBench.MMW.RunTools

/-!
# MMW: BS16 Theorem 8 and AGGW17 Theorem 5, given Golden–Thompson

* `bsTheorem8` (BS16 pp. 11–12, `ITEM.md` R14): the losses `M_t = (Σ_j y_{t,j}A_j − C + ωI)/2ω` lie in
  `[0, I]` since `‖Σ_j y_{t,j}A_j − C‖ ≤ ω` on `D_α`; (18) gives `Tr(M_t ρ_t) ≥ 1/2` (Eq. (31)); Lemma 7
  bounds `λ_n(Σ_t M_t)` from below (step (i)); and the slack of `ȳ` is
  `(δα/R − ω)I + (2ω/T) Σ_t M_t`, positive semidefinite by `ω ≤ (4/3)R(1 + ε)` and
  `T ≥ 16R⁴ ln(n)/(α²δ²)` (steps (28)–(30)).
* `aggwTheorem5` (R15): the losses `M_t = (Σ_j y_{t,j}A_j − C)/w` lie in `[−I, I]` by the width;
  `Tr(M_t ρ_t) ≥ −ε/(3wR)` and `Tr(M_t² ρ_t) ≤ 1`; for `ε ≤ 3wR`, Theorem 2 with `η = √(ln n/T) ≤ 1`
  gives `λ_min(Σ_t M_t) ≥ −Tε/(3wR) − 2ηT ≥ −Tε/(wR)`; for `ε > 3wR`, `λ_min(Σ_t M_t) ≥ −T` suffices;
  and the slack of `ȳ` is `(ε/R)I + (w/T) Σ_t M_t`. "Higher" is Lemma 3, or the zero scale when `D_α`
  is empty.
-/

namespace QCertBench.MMW

open Matrix QCertBench.DENSITY QCertBench.FLAGGED
open scoped ComplexOrder

universe u v

noncomputable section

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
lemma one_sub_halfShift (S : Matrix ι ι ℂ) {ω : ℝ} (hω : ω ≠ 0) :
    ((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ((1 / (2 * ω) : ℝ) : ℂ) • (S + ((ω : ℝ) : ℂ) • 1) =
      ((1 / (2 * ω) : ℝ) : ℂ) • (((ω : ℝ) : ℂ) • 1 - S) := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> field_simp <;> ring

omit [Fintype ι] in
lemma scaled_add_one (S : Matrix ι ι ℂ) {w : ℝ} (hw : w ≠ 0) :
    ((1 / w : ℝ) : ℂ) • S - ((-1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) =
      ((1 / w : ℝ) : ℂ) • (S + ((w : ℝ) : ℂ) • 1) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> field_simp <;> ring

omit [Fintype ι] in
lemma one_sub_scaled (S : Matrix ι ι ℂ) {w : ℝ} (hw : w ≠ 0) :
    ((1 : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - ((1 / w : ℝ) : ℂ) • S =
      ((1 / w : ℝ) : ℂ) • (((w : ℝ) : ℂ) • 1 - S) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  push_cast
  split_ifs <;> field_simp

end Scale

/-! ## BS16 Theorem 8 -/

theorem bsTheorem8 (hGT : GoldenThompson.{u}) : BSTheorem8.{u, v} := by
  intro ι κ _ _ _ _ _ P j₀ R α δ ω T y hP hA0 hb0 hR _ _ hα hδ hε hω hωD hω43 hT hTL hy
  set ε := δ * α / (2 * R ^ 2) with hεdef
  set M := bsLoss P ω y with hMdef
  set L := Real.log (Fintype.card ι) with hLdef
  have hε0 : 0 < ε := by positivity
  have hM : ∀ t, (M t).IsHermitian := fun t =>
    isHermitian_real_smul ((P.isHermitian_slack hP (y t)).add
      (isHermitian_real_smul isHermitian_one ω)) _
  have hc0 : (0 : ℂ) ≤ ((1 / (2 * ω) : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  have hMI : ∀ t < T, InInterval (M t) 0 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hωD _ (hy t ht).1
    refine ⟨?_, ?_⟩
    · rw [show M t = ((1 / (2 * ω) : ℝ) : ℂ) • (P.slack (y t) + ((ω : ℝ) : ℂ) • 1) from rfl]
      simp only [Complex.ofReal_zero, zero_smul, sub_zero]
      exact h2.smul hc0
    · rw [show M t = ((1 / (2 * ω) : ℝ) : ℂ) • (P.slack (y t) + ((ω : ℝ) : ℂ) • 1) from rfl,
        one_sub_halfShift _ hω.ne']
      exact h1.smul hc0
  have hS : (accLoss M T).IsHermitian := isHermitian_accLoss M hM T
  have hl : ∀ t < T, 1 / 2 ≤ ip (M t) (mmwIterate (-Real.log (1 - ε)) M t) := by
    intro t ht
    have hg := (hy t ht).2
    rw [neg_zero, P.gap_eq_ip] at hg
    rw [show M t = ((1 / (2 * ω) : ℝ) : ℂ) • (P.slack (y t) + ((ω : ℝ) : ℂ) • 1) from rfl,
      ip_real_smul, ip_add, ip_real_smul, ip_iterate_one hM]
    have hg' : 0 ≤ ip (P.slack (y t)) (mmwIterate (-Real.log (1 - ε)) M t) := hg
    rw [show 1 / (2 * ω) * (ip (P.slack (y t)) (mmwIterate (-Real.log (1 - ε)) M t) + ω * 1) =
        ip (P.slack (y t)) (mmwIterate (-Real.log (1 - ε)) M t) / (2 * ω) + 1 / 2 by
      field_simp]
    have : 0 ≤ ip (P.slack (y t)) (mmwIterate (-Real.log (1 - ε)) M t) / (2 * ω) := by positivity
    linarith
  have hSy : ∀ t, P.slack (y t) = ((2 * ω : ℝ) : ℂ) • M t - ((ω : ℝ) : ℂ) • 1 := by
    intro t
    rw [show M t = ((1 / (2 * ω) : ℝ) : ℂ) • (P.slack (y t) + ((ω : ℝ) : ℂ) • 1) from rfl,
      smul_smul, ← Complex.ofReal_mul, show 2 * ω * (1 / (2 * ω)) = 1 by field_simp,
      Complex.ofReal_one, one_smul, add_sub_cancel_right]
  have hslack : P.slack (avgDual j₀ (δ * α / R) y T) =
      ((δ * α / R - ω : ℝ) : ℂ) • 1 + ((2 * ω / T : ℝ) : ℂ) • accLoss M T := by
    rw [P.slack_avgDual hA0 _ y hT]
    have hT0 : (T : ℂ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
    simp only [hSy, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_range,
      accLoss]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply, smul_eq_mul]
    push_cast
    split_ifs <;> field_simp <;> ring
  refine ⟨⟨SDP.avgDual_nonneg (by positivity) y T fun t ht => (hy t ht).1.1, ?_⟩, ?_⟩
  · rw [hslack]
    refine psd_affine hS _ _ fun i => ?_
    have h7 := bs_lemma7 hGT hM T hMI ε hε0 hε hS i
    have hsum : (T : ℝ) / 2 ≤ ∑ t ∈ Finset.range T, ip (M t) (mmwIterate (-Real.log (1 - ε)) M t) := by
      have := Finset.sum_le_sum fun t ht => hl t (Finset.mem_range.1 ht)
      simpa [Finset.sum_const, Finset.card_range, div_eq_mul_inv, mul_comm] using this
    set lam := hS.eigenvalues i
    have hK : (T : ℝ) / 2 - L / ε ≤ (1 + ε) * lam := by linarith
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hL0 : 0 ≤ L := Real.log_natCast_nonneg _
    have hc : δ * α / R = 2 * R * ε := by
      rw [hεdef]
      field_simp
    have hL : L ≤ T * ε ^ 2 / 4 := by
      have h' : 16 * R ^ 4 * L ≤ T * (α ^ 2 * δ ^ 2) := by
        rwa [div_le_iff₀ (by positivity)] at hTL
      have e : T * ε ^ 2 / 4 = T * (α ^ 2 * δ ^ 2) / (16 * R ^ 4) := by
        rw [hεdef]
        field_simp
        ring
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    have key : 0 ≤ ε * (2 * R * ε) * T * (1 + ε) - ω * T * ε ^ 2 - 2 * ω * L := by
      have h1 : 2 * ω * L ≤ ω * (T * ε ^ 2 / 2) := by nlinarith
      have h2 : ω * (T * ε ^ 2) ≤ 4 / 3 * R * (1 + ε) * (T * ε ^ 2) :=
        mul_le_mul_of_nonneg_right hω43 (by positivity)
      nlinarith
    have hpos : 0 < (T : ℝ) * (1 + ε) * ε := by positivity
    rw [← mul_nonneg_iff_of_pos_right hpos]
    have e : (δ * α / R - ω + 2 * ω / T * lam) * (T * (1 + ε) * ε) =
        (2 * R * ε - ω) * T * (1 + ε) * ε + 2 * ω * ε * ((1 + ε) * lam) := by
      rw [hc]
      field_simp
    rw [e]
    have h3 : 2 * ω * ε * ((T : ℝ) / 2 - L / ε) ≤ 2 * ω * ε * ((1 + ε) * lam) :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have e2 : 2 * ω * ε * ((T : ℝ) / 2 - L / ε) = ω * T * ε - 2 * ω * L := by
      field_simp
    nlinarith
  · rw [P.dualValue_avgDual hb0]
    have hsum : ∑ t ∈ Finset.range T, P.dualValue (y t) ≤ T * α := by
      have := Finset.sum_le_sum fun t ht => (hy t (Finset.mem_range.1 ht)).1.2
      simpa [Finset.sum_const, Finset.card_range] using this
    have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have : 1 / (T : ℝ) * ∑ t ∈ Finset.range T, P.dualValue (y t) ≤ α := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hTpos]
      linarith
    have e : δ * α / R * R = δ * α := by field_simp
    rw [e]
    linarith

/-! ## AGGW17 Theorem 5 -/

theorem aggwTheorem5 (hGT : GoldenThompson.{u}) : AGGWTheorem5.{u, v} := by
  intro ι κ _ _ _ _ _ P j₀ R α ε w O y hP hA0 hb0 hR _ _ _ _ hε hO hW hw hn
  set n := Fintype.card ι
  set T := aggwRounds n w R ε with hTdef
  set η := aggwRate n T with hηdef
  set M := aggwLoss P w y with hMdef
  set L := Real.log n with hLdef
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by positivity)))
  have hTge : 9 * w ^ 2 * R ^ 2 * L / ε ^ 2 ≤ T := Nat.le_ceil _
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hM : ∀ t, (M t).IsHermitian := fun t =>
    isHermitian_real_smul (P.isHermitian_slack hP (y t)) _
  have hρ : ∀ t, IsDensity (mmwIterate η M t) := iterate_density hM η
  have hX : ∀ t, (R • mmwIterate η M t).PosSemidef := fun t => by
    rw [real_smul_eq]
    exact (hρ t).1.smul (Complex.zero_le_real.2 hR.le)
  have hc0 : (0 : ℂ) ≤ ((1 / w : ℝ) : ℂ) := Complex.zero_le_real.2 (by positivity)
  refine ⟨fun hrun => ?_, fun t hnone => ?_⟩
  · have hy : ∀ t < T, y t ∈ P.polytope α (ε / 3) (R • mmwIterate η M t) := fun t ht =>
      (hO _ (hX t)).1 _ (hrun t ht)
    have hMI : ∀ t < T, InInterval (M t) (-1) 1 := by
      intro t ht
      obtain ⟨h1, h2⟩ := hW _ (hX t) _ (hrun t ht)
      refine ⟨?_, ?_⟩
      · rw [show M t = ((1 / w : ℝ) : ℂ) • P.slack (y t) from rfl, scaled_add_one _ hw.ne']
        exact h2.smul hc0
      · rw [show M t = ((1 / w : ℝ) : ℂ) • P.slack (y t) from rfl, one_sub_scaled _ hw.ne']
        exact h1.smul hc0
    have hS : (accLoss M T).IsHermitian := isHermitian_accLoss M hM T
    have hl : ∀ t < T, -(ε / (3 * w * R)) ≤ ip (M t) (mmwIterate η M t) := by
      intro t ht
      have hg := (hy t ht).2
      rw [P.gap_eq_ip, ip_smul] at hg
      rw [show M t = ((1 / w : ℝ) : ℂ) • P.slack (y t) from rfl, ip_real_smul]
      have e : -(ε / (3 * w * R)) = 1 / w * (-(ε / 3) / R) := by
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_iff₀ hR]
      linarith
    have hq : ∀ t < T, ip (M t ^ 2) (mmwIterate η M t) ≤ 1 := by
      intro t ht
      have := ip_nonneg (one_sub_sq_psd (hM t) (hMI t ht)) (hρ t).1
      rw [ip_sub, ip_iterate_one hM] at this
      linarith
    have hlam : ∀ i, -(T * ε / (w * R)) ≤ hS.eigenvalues i := by
      intro i
      by_cases hcase : ε ≤ 3 * w * R
      · have hLT : L / T ≤ (ε / (3 * w * R)) ^ 2 := by
          rw [div_le_iff₀ hTpos]
          have e : (ε / (3 * w * R)) ^ 2 * T = T * ε ^ 2 / (9 * w ^ 2 * R ^ 2) := by
            field_simp
            ring
          rw [e, le_div_iff₀ (by positivity)]
          rw [div_le_iff₀ (by positivity)] at hTge
          linarith
        have hη0 : 0 < η := Real.sqrt_pos.2 (by positivity)
        have hη2 : η ^ 2 = L / T := Real.sq_sqrt (by positivity)
        have hηle : η ≤ ε / (3 * w * R) := by
          have := Real.sqrt_le_sqrt hLT
          rwa [Real.sqrt_sq (by positivity)] at this
        have hη1 : η ≤ 1 := hηle.trans ((div_le_one (by positivity)).2 hcase)
        have h2 := aggw_theorem2 hGT hM T hMI η hη0 hη1 hS i
        have hsuml : -(T * (ε / (3 * w * R))) ≤ ∑ t ∈ Finset.range T, ip (M t) (mmwIterate η M t) := by
          have := Finset.sum_le_sum fun t ht => hl t (Finset.mem_range.1 ht)
          simpa [Finset.sum_const, Finset.card_range] using this
        have hsumq : ∑ t ∈ Finset.range T, ip (M t ^ 2) (mmwIterate η M t) ≤ T := by
          have := Finset.sum_le_sum fun t ht => hq t (Finset.mem_range.1 ht)
          simpa [Finset.sum_const, Finset.card_range] using this
        have hLη : L / η = η * T := by
          have hL2 : L = η ^ 2 * T := by
            rw [hη2]
            field_simp
          rw [hL2]
          field_simp
        have hηT : η * T ≤ T * (ε / (3 * w * R)) := by nlinarith
        have h3 : η * ∑ t ∈ Finset.range T, ip (M t ^ 2) (mmwIterate η M t) ≤ η * T :=
          mul_le_mul_of_nonneg_left hsumq hη0.le
        have e : T * ε / (w * R) = 3 * (T * (ε / (3 * w * R))) := by
          field_simp
        rw [e]
        linarith
      · push Not at hcase
        have hpsd := accLoss_sub_psd (M := M) (-1) T fun t ht => (hMI t ht).1
        have h1 := le_eigenvalues_of_psd_sub hS _ hpsd i
        have hge : (1 : ℝ) ≤ ε / (w * R) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have : -(T * ε / (w * R)) ≤ -(T : ℝ) := by
          rw [mul_div_assoc, neg_le_neg_iff]
          nlinarith
        linarith
    have hSy : ∀ t, P.slack (y t) = ((w : ℝ) : ℂ) • M t := by
      intro t
      rw [show M t = ((1 / w : ℝ) : ℂ) • P.slack (y t) from rfl, smul_smul, ← Complex.ofReal_mul,
        show w * (1 / w) = 1 by field_simp, Complex.ofReal_one, one_smul]
    have hslack : P.slack (avgDual j₀ (ε / R) y T) =
        ((ε / R : ℝ) : ℂ) • 1 + ((w / T : ℝ) : ℂ) • accLoss M T := by
      rw [P.slack_avgDual hA0 _ y hT1]
      simp only [hSy, ← Finset.smul_sum]
      rw [← accLoss, smul_smul, ← Complex.ofReal_mul]
      congr 3
      field_simp
    refine ⟨⟨SDP.avgDual_nonneg (by positivity) y T fun t ht => (hy t ht).1.1, ?_⟩, ?_⟩
    · rw [hslack]
      refine psd_affine hS _ _ fun i => ?_
      have h := hlam i
      have e : ε / R + w / T * hS.eigenvalues i = w / T * (hS.eigenvalues i + T * ε / (w * R)) := by
        field_simp
        ring
      rw [e]
      exact mul_nonneg (by positivity) (by linarith)
    · rw [P.dualValue_avgDual hb0]
      have hsum : ∑ t ∈ Finset.range T, P.dualValue (y t) ≤ T * α := by
        have := Finset.sum_le_sum fun t ht => (hy t (Finset.mem_range.1 ht)).1.2
        simpa [Finset.sum_const, Finset.card_range] using this
      have : 1 / (T : ℝ) * ∑ t ∈ Finset.range T, P.dualValue (y t) ≤ α := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hTpos]
        linarith
      have e : ε / R * R = ε := by field_simp
      rw [e]
      linarith
  · have hempty : P.polytope α 0 (R • mmwIterate η M t) = ∅ := (hO _ (hX t)).2 hnone
    have htr : (R • mmwIterate η M t).trace = (R : ℂ) := by
      rw [real_smul_eq, trace_smul, (hρ t).2, smul_eq_mul, mul_one]
    by_cases hbox : (P.dualBox α).Nonempty
    · obtain ⟨s, hs0, hs1, hfeas, hval⟩ :=
        primalFromFailure ι κ P j₀ R α _ hP hA0 hb0 hR (hX t) htr hbox hempty
      exact ⟨s, hs0.le, hs1, fun _ => hs0, hfeas, hval⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hbox
      exact ⟨0, le_rfl, zero_le_one, fun h => absurd hbox (Set.nonempty_iff_ne_empty.1 h),
        P.primalFromFailure_emptyBox α _ hbox⟩

end

end QCertBench.MMW
