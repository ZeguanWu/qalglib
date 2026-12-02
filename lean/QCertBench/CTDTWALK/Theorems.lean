import QCertBench.CTDTWALK.Construct

/-!
# CTDTWALK: Construction, Theorems 1 and 2, the lazy walk and (26)

The claims of `Statement.lean` from the abstract walk (`Walk.lean`, `Spectral.lean`) applied to
Childs's isometry `T` and to the lazy `T_ε` (`Construct.lean`).
-/

namespace QCertBench.CTDTWALK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- **Chi10 (4)–(6)**. -/
theorem construction : Construction := by
  intro ι _ _ H d r h
  exact ⟨isoT_isometry h, isoT_swap h, norm_le_absMat H⟩

/-- **Chi10 Theorem 1** (with the eigenvectors of its proof). -/
theorem theorem1 : Theorem1 := by
  intro ι _ _ H d r l x h hl hx hgx
  exact theorem1_abstract (isoT_isometry h) (isoT_swap h) hl hx hgx

/-- **Chi10 Theorem 2** (with the target its proof gives). -/
theorem theorem2 : Theorem2 := by
  intro ι _ _ H d r τ h
  exact theorem2_abstract (isoT_isometry h) (isoT_swap h) (hNorm_isHermitian h) (norm_hNorm h).le
    (hRatio_le_one h) τ

/-- **Chi10 (24)–(25)**: the lazy walk. -/
theorem lazyWalk : LazyWalk := by
  intro ι _ _ H d r ε h hε0 hε1
  have hT := lazyT_isometry h hε0.le hε1
  have hS := lazyT_swap h hε0.le
  refine ⟨hT, hS, fun l x hl hx hgx => theorem1_abstract hT hS hl hx hgx, fun τ => ?_⟩
  have hg : ((ε : ℂ) • hNorm H).IsHermitian := by
    show _ = _
    rw [conjTranspose_smul, (hNorm_isHermitian h).eq, Complex.star_def, Complex.conj_ofReal]
  have hgn : ‖(ε : ℂ) • hNorm H‖ ≤ ε * hRatio H := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, norm_hNorm h]
  have hρ : ε * hRatio H ≤ 1 := by
    have h1 := hRatio_le_one h
    have h0 := hRatio_nonneg H
    nlinarith
  exact theorem2_abstract hT hS hg hgn hρ τ

/-- **Chi10 (26)**. -/
theorem eq26 : Eq26 := by
  intro ι _ _ H d r t δ τ h ht hδ h1 h2
  have hA := h.2.1
  have hτ : (0 : ℝ) < τ := lt_of_lt_of_le (mul_pos hA ht) h2
  set ε := ‖absMat H‖ * t / τ with hε_def
  have hε0 : 0 < ε := div_pos (mul_pos hA ht) hτ
  have hε1 : ε ≤ 1 := (div_le_one hτ).2 h2
  have hb := (lazyWalk ι H d r ε h hε0 hε1).2.2.2 τ
  have harg : ((τ : ℂ) * Complex.I) • ((ε : ℂ) • hNorm H) = ((t : ℂ) * Complex.I) • H := by
    rw [hNorm, smul_smul, smul_smul]
    congr 1
    rw [hε_def]
    have hA' : (‖absMat H‖ : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    push_cast
    field_simp
  rw [harg] at hb
  refine hb.trans ?_
  have heh : ε * hRatio H = ‖H‖ * t / τ := by
    rw [hε_def, hRatio]
    field_simp
  rw [heh]
  set q := ‖H‖ * t with hq_def
  have hq0 : 0 ≤ q := mul_nonneg (norm_nonneg _) ht.le
  have hpi : 0 ≤ Real.pi / 2 - 1 := by linarith [Real.pi_gt_three]
  have hA' : 0 ≤ 1 + (Real.pi / 2 - 1) * ‖H‖ * t := by
    have : 0 ≤ (Real.pi / 2 - 1) * ‖H‖ * t := by
      have := norm_nonneg H
      positivity
    linarith
  have hsq : q ^ 2 * ((1 + (Real.pi / 2 - 1) * ‖H‖ * t) / δ) ≤ (τ : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at this
  have hsq' : q ^ 2 * (1 + (Real.pi / 2 - 1) * ‖H‖ * t) ≤ δ * (τ : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq hδ.le
    rw [show δ * (q ^ 2 * ((1 + (Real.pi / 2 - 1) * ‖H‖ * t) / δ)) =
      q ^ 2 * (1 + (Real.pi / 2 - 1) * ‖H‖ * t) by field_simp] at this
    exact this
  calc (q / τ) ^ 2 * (1 + (Real.pi / 2 - 1) * (q / τ) * τ)
      = q ^ 2 * (1 + (Real.pi / 2 - 1) * ‖H‖ * t) / (τ : ℝ) ^ 2 := by
        rw [hq_def]; field_simp
    _ ≤ δ := by
        rw [div_le_iff₀ (by positivity)]
        exact hsq'

end

end QCertBench.CTDTWALK
