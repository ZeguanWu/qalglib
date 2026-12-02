import QCertBench.BSSDP.Step

/-!
# BSSDP: Theorem 4's dual branch, given Golden–Thompson

`theorem4Dual : GoldenThompson → Theorem4Dual` (BS16 pp. 16–18, by the route recorded in `ITEM.md`):
1. every loss `M^{(t)}` actually used lies in `[0, I]` (Eq. (59), with `εN_t < α + ε` and `α ≥ 1 + ε`);
2. on the events of `Run.Succeeds`, `tr(M^{(t)}ρ̃_t) ≥ 1/2 − ε − 1/(4T)` for the exact iterate `ρ̃_t`
   (Eqs. (56)–(57) and (60)–(61): step 2's tests give `tr(M̂^{(t)}ρ^{(t)}) ≥ 1/2 − 3ε/4`, the Hoeffding event
   moves `M̂^{(t)}` to `M^{(t)}` at cost `1/(4T)`, and the Gibbs sampler's error `ε/4` in trace norm moves
   `ρ^{(t)}` to `ρ̃_t` by Hölder's inequality);
3. BS16 Lemma 7 (item MMW, given Golden–Thompson) bounds every eigenvalue of `Σ_t M^{(t)}` from below, and
   the Hoeffding events move the bound to `Σ_t M̂^{(t)}` at cost `1/4` (Eqs. (62)–(64));
4. the slack of `ȳ` is `(δα/2R − 2α)I + (4α/T) Σ_t M̂^{(t)}`, positive semidefinite by the choice of `T`
   (Eqs. (65)–(70) with this route's constants);
5. `b · ȳ ≤ δα/2 + α + (α + ε)(R + 1)ε ≤ (1 + δ)α` (Eqs. (71)–(76)).

This route needs no Lemma 16: it bounds `tr(M̂^{(t)}ρ^{(t)})` from step 2's tests directly (`ITEM.md`).
-/

namespace QCertBench.BSSDP

open Matrix QCertBench.MMW QCertBench.DENSITY QCertBench.TRACEDIST QCertBench.FLAGGED
open scoped ComplexOrder

universe u v

noncomputable section

/-! ## The parameters -/

lemma eps_pos {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) : 0 < eps R δ := by
  have : 0 < R := by linarith
  unfold eps
  positivity

lemma eps_le {R δ : ℝ} (hR : 1 ≤ R) (_hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : eps R δ ≤ 1 / 28 := by
  have h : 1 ≤ R ^ 2 := by nlinarith
  unfold eps
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma log_ge_half {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ Real.log n := by
  have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have := Real.log_two_gt_d9
  linarith

/-- `εN < α + ε` for `N ≤ ⌈α/ε⌉` (step 2). -/
lemma epsN_lt {R α δ : ℝ} (hε : 0 < eps R δ) (hα : 0 ≤ α) {N : ℕ} (hN : N ≤ nMax R α δ) :
    eps R δ * N < α + eps R δ := by
  have h1 : (N : ℝ) < α / eps R δ + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hN) (Nat.ceil_lt_add_one (div_nonneg hα hε.le))
  have h2 := mul_lt_mul_of_pos_left h1 hε
  have h3 : eps R δ * (α / eps R δ) = α := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ _ hε.ne'
  linarith

/-- The arithmetic of step 4 in abstract form: with `a = Tδ/R`, Lemma 7's bound
`T(1/2 − ε) − 1/4 ≤ (1 + ε)λ + L/ε` gives `λ ≥ T/2 − a/8 + 1/4`. -/
lemma lam_core {ε a T L lam : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 28) (ha : 250 ≤ a)
    (hTε : T * ε ≤ a / 28) (hLε : L / ε ≤ 28 * a / 500)
    (h7 : T * (1 / 2 - ε) - 1 / 4 ≤ (1 + ε) * lam + L / ε) :
    T / 2 - a / 8 + 1 / 4 ≤ lam := by
  by_contra h
  push Not at h
  have h1 := mul_lt_mul_of_pos_left h (show 0 < 1 + ε by linarith)
  have h2 : 0 ≤ ε * a := mul_nonneg hε0.le (by linarith)
  linarith

/-- **The arithmetic of step 4**: for `T ≥ 500R³ln(n)/δ²`, Lemma 7's bound on an eigenvalue `λ` of
`Σ_t M^{(t)}` gives `λ ≥ T/2 − Tδ/(8R) + 1/4`. -/
lemma lam_bound {R δ L T lam : ℝ} (hR : 1 ≤ R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hL : 1 / 2 ≤ L)
    (hT : 500 * R ^ 3 * L / δ ^ 2 ≤ T)
    (h7 : T * (1 / 2 - eps R δ) - 1 / 4 ≤ (1 + eps R δ) * lam + L / eps R δ) :
    T / 2 - T * δ / (8 * R) + 1 / 4 ≤ lam := by
  have hR0 : 0 < R := by linarith
  have hT' : 500 * R ^ 3 * L ≤ T * δ ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hTε : T * eps R δ ≤ T * δ / R / 28 := by
    have e1 : T * eps R δ = T * δ / (28 * R ^ 2) := by
      unfold eps
      ring
    have e2 : T * δ / R / 28 = T * δ / (28 * R) := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have hRL : R ^ 2 * L / δ ≤ T * δ / R / 500 := by
    rw [show T * δ / R / 500 = T * δ / (500 * R) by ring, div_le_div_iff₀ hδ0 (by positivity)]
    nlinarith
  have hLε : L / eps R δ ≤ 28 * (T * δ / R) / 500 := by
    have e1 : L / eps R δ = 28 * (R ^ 2 * L / δ) := by
      unfold eps
      field_simp
    rw [e1]
    linarith
  have ha : 250 ≤ T * δ / R := by
    have h1 : L ≤ R ^ 2 * L / δ := by
      rw [le_div_iff₀ hδ0]
      have h2 : δ ≤ R ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ L by linarith)
      linarith
    linarith
  have e : T * δ / (8 * R) = T * δ / R / 8 := by ring
  rw [e]
  exact lam_core (eps_pos hR hδ0) (eps_le hR hδ0 hδ1) ha hTε hLε h7

/-- **The arithmetic of step 5**: `(α + ε)(R + 1)ε ≤ δα/2`. -/
lemma obj_arith {R δ α : ℝ} (hR : 1 ≤ R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hα : 1 ≤ α) :
    (α + eps R δ) * (R + 1) * eps R δ ≤ δ * α / 2 := by
  have hε0 := eps_pos hR hδ0
  have hε1 := eps_le hR hδ0 hδ1
  have hR0 : 0 < R := by linarith
  have h1 : (α + eps R δ) * (R + 1) ≤ (2 * α) * (2 * R) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 : R * eps R δ ≤ δ / 28 := by
    have e : R * eps R δ = δ / (28 * R) := by
      unfold eps
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_left hδ0.le (by norm_num) (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h1 hε0.le
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ α by linarith)
  have h5 : 0 ≤ δ * α := by positivity
  linarith

/-! ## Theorem 4's dual branch -/

/-- **BS16 Theorem 4, the dual branch, assuming the run does not fail**, given Golden–Thompson. -/
theorem theorem4Dual (hGT : GoldenThompson.{u}) : Theorem4Dual.{u, v} := by
  intro ι κ _ _ _ _ P j₀ R α δ M Q r hP hA hC hb1 hbR hA0 hb0 hn hδ0 hδ1 hα hM1 hQ1 hrun
  obtain ⟨hρ0, hrd⟩ := hrun
  set T := rounds (Fintype.card ι) R δ with hTdef
  set ε := eps R δ with hεdef
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hR : 1 ≤ R := hb0 ▸ hb1 j₀
  have hR0 : 0 < R := by linarith
  have hε0 : 0 < ε := eps_pos hR hδ0
  have hε1 : ε ≤ 1 / 28 := eps_le hR hδ0 hδ1
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 < α := by linarith
  have hL : 1 / 2 ≤ Real.log (Fintype.card ι) := log_ge_half hn
  have hTge : 500 * R ^ 3 * Real.log (Fintype.card ι) / δ ^ 2 ≤ T := Nat.le_ceil _
  have hT1 : 1 ≤ T := Nat.one_le_ceil_iff.2 (by positivity)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hT4 : (T : ℝ) * (1 / (4 * T)) = 1 / 4 := by
    rw [mul_one_div, div_eq_iff (by positivity)]
    ring
  -- Step 1: the losses actually used.
  have hMh : ∀ t, (r.loss P ε α t).IsHermitian := fun t => r.isHermitian_loss P hP ε α t
  have hMI : ∀ t < T, InInterval (r.loss P ε α t) 0 1 := by
    intro t ht
    have hNα := epsN_lt hε0 hα0.le (hrd t ht).2.2.2.1
    exact r.inInterval_loss P hA hC hε0.le hQ1 hα0 (by linarith)
  -- Step 2: one round.
  have hlow : ∀ t < T,
      1 / 2 - ε - 1 / (4 * (T : ℝ)) ≤ ip (r.loss P ε α t) (mmwIterate (epsP R δ) (r.loss P ε α) t) := by
    intro t ht
    obtain ⟨hden, hgibbs, hN1, hNmax, hq0, hq1, ht1, ht2, hf, hest, hbacc, hhoeff⟩ := hrd t ht
    have hNα := epsN_lt hε0 hα0.le hNmax
    have hh := r.ip_lossHat_ge P hα1 hε0 hε1 hden (r.gap_y_ge P hε0 hN1 ht1 hf hest hNα)
    have hD := ip_le_of_normLE hhoeff hden.1
    rw [ip_sub, hden.2, Complex.one_re, mul_one] at hD
    have hG : ip (r.loss P ε α t) (r.ρ t) - ε / 4 ≤
        ip (r.loss P ε α t) (mmwIterate (epsP R δ) (r.loss P ε α) t) := by
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        rw [mmwIterate_zero_eq, ← hρ0]
        linarith
      · have hb := abs_ip_le (hden.1.1.sub (iterate_density hMh (epsP R δ) t).1.1)
          (normLE_of_inInterval (hMI t ht))
        rw [ip_sub_right] at hb
        have h1 := hgibbs hpos
        have h2 := (abs_le.1 hb).2
        linarith
    linarith
  -- Step 3: Lemma 7 and the eigenvalues of `Σ_t M^{(t)}` and `Σ_t M̂^{(t)}`.
  have hsum : (T : ℝ) * (1 / 2 - ε) - 1 / 4 ≤
      ∑ t ∈ Finset.range T, ip (r.loss P ε α t) (mmwIterate (epsP R δ) (r.loss P ε α) t) := by
    have := Finset.sum_le_sum fun t ht => hlow t (Finset.mem_range.1 ht)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith
  have hS : (accLoss (r.loss P ε α) T).IsHermitian := isHermitian_accLoss _ hMh T
  have hlam : ∀ i, (T : ℝ) / 2 - T * δ / (8 * R) + 1 / 4 ≤ hS.eigenvalues i := by
    intro i
    have h7 : ∑ t ∈ Finset.range T, ip (r.loss P ε α t) (mmwIterate (epsP R δ) (r.loss P ε α) t) ≤
        (1 + ε) * hS.eigenvalues i + Real.log (Fintype.card ι) / ε :=
      bs_lemma7 hGT hMh T hMI ε hε0 (by linarith) hS i
    exact lam_bound hR hδ0 hδ1 hL hTge (by linarith)
  have hSh : (accLoss (r.lossHat P ε α) T).IsHermitian :=
    isHermitian_accLoss _ (fun t => r.isHermitian_lossHat P hP ε α t) T
  have hdiff : (accLoss (r.lossHat P ε α) T - accLoss (r.loss P ε α) T -
      (((T * (-(1 / (4 * (T : ℝ)))) : ℝ)) : ℂ) • 1).PosSemidef := by
    have h := accLoss_sub_psd (M := fun t => r.lossHat P ε α t - r.loss P ε α t) (-(1 / (4 * (T : ℝ)))) T
      (fun t ht => by
        rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
        exact (hrd t ht).2.2.2.2.2.2.2.2.2.2.2.2)
    have e : accLoss (fun t => r.lossHat P ε α t - r.loss P ε α t) T =
        accLoss (r.lossHat P ε α) T - accLoss (r.loss P ε α) T := by
      simp [accLoss, Finset.sum_sub_distrib]
    rwa [e] at h
  have hlamh : ∀ i, (T : ℝ) / 2 - T * δ / (8 * R) ≤ hSh.eigenvalues i := by
    have hSc := psd_sub_of_le_eigenvalues hS hlam
    have h := hdiff.add hSc
    have e : accLoss (r.lossHat P ε α) T - accLoss (r.loss P ε α) T -
        (((T * (-(1 / (4 * (T : ℝ)))) : ℝ)) : ℂ) • 1 +
        (accLoss (r.loss P ε α) T - (((T : ℝ) / 2 - T * δ / (8 * R) + 1 / 4 : ℝ) : ℂ) • 1) =
        accLoss (r.lossHat P ε α) T - (((T : ℝ) / 2 - T * δ / (8 * R) : ℝ) : ℂ) • 1 := by
      rw [mul_neg, hT4]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      push_cast
      split_ifs <;> ring
    rw [e] at h
    exact le_eigenvalues_of_psd_sub hSh _ h
  -- Step 4: the slack of `ȳ`.
  have hslack : P.slack (r.ybar j₀ R α δ T) =
      ((δ * α / (2 * R) - 2 * α : ℝ) : ℂ) • 1 + ((4 * α / T : ℝ) : ℂ) • accLoss (r.lossHat P ε α) T := by
    rw [Run.ybar, P.slack_avgDual hA0 _ _ hT1, ← hεdef]
    simp only [fun t => r.slack_y_eq P (ε := ε) hα0 t, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_const, Finset.card_range, accLoss]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, one_apply, smul_eq_mul]
    push_cast
    split_ifs <;> field_simp <;> ring
  have hfeas : (P.slack (r.ybar j₀ R α δ T)).PosSemidef := by
    rw [hslack]
    refine psd_affine hSh _ _ fun i => ?_
    have h1 : 4 * α / T * ((T : ℝ) / 2 - T * δ / (8 * R)) = 2 * α - δ * α / (2 * R) := by
      field_simp
      ring
    have h2 := mul_le_mul_of_nonneg_left (hlamh i) (show 0 ≤ 4 * α / (T : ℝ) by positivity)
    linarith
  -- Step 5: the objective.
  have hobj : P.dualValue (r.ybar j₀ R α δ T) ≤ (1 + δ) * α := by
    rw [Run.ybar, P.dualValue_avgDual hb0]
    have hsumD : ∑ t ∈ Finset.range T, P.dualValue (r.y ε t) ≤ T * (α + (α + ε) * (R + 1) * ε) := by
      have := Finset.sum_le_sum fun t ht => by
        obtain ⟨-, -, hN1, hNmax, -, -, -, ht2, -, -, hbacc, -⟩ := hrd t (Finset.mem_range.1 ht)
        exact r.dualValue_y_le P hε0 hN1 hR0.le ht2 hbacc (epsN_lt hε0 hα0.le hNmax)
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    have h1 : 1 / (T : ℝ) * ∑ t ∈ Finset.range T, P.dualValue (r.y ε t) ≤
        α + (α + ε) * (R + 1) * ε := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hTpos]
      linarith
    have h2 := obj_arith hR hδ0 hδ1 hα1
    have h3 : δ * α / (2 * R) * R = δ * α / 2 := by
      field_simp
    linarith
  -- The output `L = ‖ȳ‖₁ > 0` and `p = ȳ/L`.
  have hy0 : ∀ j, 0 ≤ r.ybar j₀ R α δ T j :=
    SDP.avgDual_nonneg (by positivity) _ T fun t ht j => r.y_nonneg hε0.le (hrd t ht).2.2.2.2.1 j
  have hj0 : δ * α / (2 * R) ≤ r.ybar j₀ R α δ T j₀ := by
    have h : 0 ≤ 1 / (T : ℝ) * ∑ t ∈ Finset.range T, r.y ε t j₀ :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht =>
        r.y_nonneg hε0.le (hrd t (Finset.mem_range.1 ht)).2.2.2.2.1 j₀)
    simp only [Run.ybar, avgDual, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Finset.sum_apply]
    linarith
  have hLpos : 0 < ∑ j, r.ybar j₀ R α δ T j :=
    lt_of_lt_of_le (by positivity)
      (hj0.trans (Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ j₀)))
  refine ⟨hLpos, fun j => div_nonneg (hy0 j) hLpos.le, ?_, ?_, ⟨hy0, hfeas⟩, hobj⟩
  · rw [← Finset.sum_div, div_self hLpos.ne']
  · funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp

end

end QCertBench.BSSDP
