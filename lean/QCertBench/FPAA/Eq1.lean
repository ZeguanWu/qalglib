import QCertBench.FPAA.Amp

/-!
# FPAA: YLC Eq. (1), the fixed point, no overcooking, Eq. (3), `δ = 1`

On any complex inner product space. For `0 < λ < 1`, `S_L` acts on YLC's plane by the product of
the matrices of `G(α_j, β_j)` (item `PHASEREFL`'s `Plane`), so `Amp.lean` gives Eq. (1). For
`λ = 1`, `|s⟩` is in the target subspace, every iterate multiplies it by a phase, and Eq. (1)'s
right side is `1` because `T_L(0) = 0` for odd `L`. The fixed point, no overcooking and Eq. (3)
follow from Eq. (1) and `Cheb.lean`.
-/

namespace QCertBench.FPAA

open QCertBench.PHASEREFL QCertBench.CIRCUIT Matrix
open scoped InnerProductSpace

noncomputable section

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma actsAs_one (tbar t : E) : ActsAs tbar t 1 1 := fun v => by simp

lemma actsAs_descProd {tbar t : E} {T : ℕ → E →L[ℂ] E} {M : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ j, ActsAs tbar t (T j) (M j)) : ∀ l, ActsAs tbar t (descProd T l) (descProd M l)
  | 0 => actsAs_one tbar t
  | l + 1 => (h (l + 1)).mul (actsAs_descProd h l)

lemma succProb_onPlane (K : Submodule ℂ E) [K.HasOrthogonalProjection] {tbar t : E}
    (htbar : tbar ∈ Kᗮ) (ht : t ∈ K) (hnt : ‖t‖ = 1) (w : Fin 2 → ℂ) :
    ROT2.succProb K (onPlane tbar t w) = ‖w 1‖ ^ 2 := by
  rw [ROT2.succProb, ROT2.good, onPlane, map_add, map_smul, map_smul,
    (Submodule.starProjection_apply_eq_zero_iff K).mpr htbar,
    Submodule.starProjection_eq_self_iff.mpr ht, smul_zero, zero_add, norm_smul, hnt, mul_one]

lemma inner_onPlane {tbar t : E} (h0 : ⟪tbar, t⟫_ℂ = 0) (hnt : ‖t‖ = 1) (w : Fin 2 → ℂ) :
    ⟪t, onPlane tbar t w⟫_ℂ = w 1 := by
  rw [onPlane, inner_add_right, inner_smul_right, inner_smul_right, ← inner_conj_symm, h0,
    map_zero, mul_zero, zero_add, inner_self_of_norm hnt, mul_one]

lemma succProb_le_one (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1) :
    ROT2.succProb K ψ ≤ 1 := by
  have := norm_bad_sq K hψ
  nlinarith [sq_nonneg ‖ROT2.bad K ψ‖]

/-- Eq. (1) for `0 < λ < 1`, from the plane. -/
theorem eq1_plane (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1)
    (h0 : 0 < ROT2.succProb K ψ) (h1 : ROT2.succProb K ψ < 1) (l : ℕ) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    ‖⟪tVec K ψ, seqS K ψ l δ ψ⟫_ℂ‖ ^ 2 = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) ∧
      ROT2.succProb K (seqS K ψ l δ ψ) = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) ∧
      ROT2.succProb K (seqQ K ψ l δ ψ) = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) := by
  obtain ⟨⟨-, hnt, hin, htK, htbK, hψeq, -, -⟩, -, -, hG, hfac⟩ := plane_proof E K ψ hψ h0 h1
  set lam := ROT2.succProb K ψ
  set v : Fin 2 → ℂ := ![(√(1 - lam) : ℂ), (√lam : ℂ)]
  set M := descProd (fun j => Gm lam (alpha l δ j) (beta l δ j)) l
  have hS : seqS K ψ l δ ψ = onPlane (tbarVec K ψ) (tVec K ψ) (M *ᵥ v) := by
    have h := actsAs_descProd (T := fun j => ylcG ψ (tVec K ψ) (alpha l δ j) (beta l δ j))
      (M := fun j => Gm lam (alpha l δ j) (beta l δ j)) (fun j => hG _ _) l v
    rw [← hψeq] at h
    exact h
  have hQ : seqQ K ψ l δ ψ = onPlane (tbarVec K ψ) (tVec K ψ) (M *ᵥ v) := by
    have h := actsAs_descProd (T := fun j => phaseIter K ψ (-alpha l δ j) (beta l δ j))
      (M := fun j => Gm lam (alpha l δ j) (beta l δ j)) (fun j => by
        have := (hfac (-alpha l δ j) (beta l δ j)).2.2
        rwa [neg_neg] at this) l v
    rw [← hψeq] at h
    exact h
  have hA := normSq_amp_one h0.le h1.le l hδ0 hδ1
  refine ⟨?_, ?_, ?_⟩
  · rw [hS, inner_onPlane hin hnt]
    exact hA
  · rw [hS, succProb_onPlane K htbK htK hnt]
    exact hA
  · rw [hQ, succProb_onPlane K htbK htK hnt]
    exact hA

/-- A product of maps that multiply `ψ` by phases multiplies it by their product. -/
lemma descProd_apply_eigen {T : ℕ → E →L[ℂ] E} {ψ : E} {c : ℕ → ℂ} (h : ∀ j, T j ψ = c j • ψ) :
    ∀ l, descProd T l ψ = (∏ j ∈ Finset.range l, c (j + 1)) • ψ
  | 0 => by simp [descProd]
  | l + 1 => by
    rw [descProd]
    change T (l + 1) (descProd T l ψ) = _
    rw [descProd_apply_eigen h l, map_smul, h, smul_smul, Finset.prod_range_succ, mul_comm]

/-- Eq. (1) for `λ = 1`: both sides are `1`. -/
theorem eq1_one (K : Submodule ℂ E) [K.HasOrthogonalProjection] {ψ : E} (hψ : ‖ψ‖ = 1)
    (h1 : ROT2.succProb K ψ = 1) (l : ℕ) (δ : ℝ) :
    ‖⟪tVec K ψ, seqS K ψ l δ ψ⟫_ℂ‖ ^ 2 = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) ∧
      ROT2.succProb K (seqS K ψ l δ ψ) = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) ∧
      ROT2.succProb K (seqQ K ψ l δ ψ) = succFormula (2 * l + 1) δ (ROT2.succProb K ψ) := by
  have hbad : ROT2.bad K ψ = 0 := by
    have := norm_bad_sq K hψ
    rw [h1, sub_self] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hgood : ROT2.good K ψ = ψ := by
    have := ROT2.good_add_bad K ψ
    rwa [hbad, add_zero] at this
  have hmem : ψ ∈ K := by
    rw [← hgood]; exact Submodule.starProjection_apply_mem K ψ
  have ht : tVec K ψ = ψ := by
    rw [tVec, h1, Real.sqrt_one, Complex.ofReal_one, inv_one, one_smul, hgood]
  have hin : ⟪ψ, ψ⟫_ℂ = 1 := inner_self_of_norm hψ
  have hform : succFormula (2 * l + 1) δ (ROT2.succProb K ψ) = 1 := by
    rw [succFormula, h1, sub_self, Real.sqrt_zero, mul_zero, chebT_odd_zero]
    ring
  -- every iterate multiplies `ψ` by a phase
  have hGψ : ∀ j, ylcG ψ (tVec K ψ) (alpha l δ j) (beta l δ j) ψ =
      (-(expI (-alpha l δ j) * expI (beta l δ j))) • ψ := by
    intro j
    rw [ht, ylcG, _root_.neg_apply]
    change -(ylcSs ψ _ (ylcSt ψ _ ψ)) = _
    rw [ylcSt_apply, hin, ylcSs_apply, inner_sub_right, inner_smul_right, inner_smul_right, hin]
    module
  have hQψ : ∀ j, phaseIter K ψ (-alpha l δ j) (beta l δ j) ψ =
      (-(expI (-alpha l δ j) * expI (beta l δ j))) • ψ := by
    intro j
    rw [phaseIter_apply, phaseSub_of_mem _ hmem, phaseState_apply, inner_smul_right, hin]
    module
  have hnorm : ‖∏ j ∈ Finset.range l, -(expI (-alpha l δ (j + 1)) * expI (beta l δ (j + 1)))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => by rw [norm_neg, norm_mul, norm_expI, norm_expI, mul_one]
  have hP : ∀ c : ℂ, ‖c‖ = 1 → ROT2.succProb K (c • ψ) = 1 := by
    intro c hc
    rw [ROT2.succProb, ROT2.good, map_smul, Submodule.starProjection_eq_self_iff.mpr hmem,
      norm_smul, hc, hψ, one_mul, one_pow]
  have hS := descProd_apply_eigen hGψ l
  have hQ := descProd_apply_eigen hQψ l
  rw [hform]
  refine ⟨?_, ?_, ?_⟩
  · rw [show seqS K ψ l δ ψ = _ from hS, ht, inner_smul_right, hin, mul_one, hnorm, one_pow]
  · rw [show seqS K ψ l δ ψ = _ from hS]; exact hP _ hnorm
  · rw [show seqQ K ψ l δ ψ = _ from hQ]; exact hP _ hnorm

end Abstract

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Claim `Eq1`.** -/
theorem eq1_proof : Eq1 E := by
  intro K _ ψ hψ h0 l δ hδ0 hδ1
  rcases lt_or_eq_of_le (succProb_le_one K hψ) with h1 | h1
  · exact eq1_plane K hψ h0 h1 l hδ0 hδ1
  · exact eq1_one K hψ h1 l δ

/-- **Claim `FixedPoint`.** -/
theorem fixedPoint_proof : FixedPoint E := by
  intro K _ ψ hψ h0 l δ hδ0 hδ1 hw
  rw [(eq1_proof E K ψ hψ h0 l δ hδ0 hδ1).2.1]
  exact succFormula_ge (succProb_le_one K hψ) hw

/-- **Claim `NoOvercook`.** -/
theorem noOvercook_proof : NoOvercook E := by
  intro K _ ψ hψ h0 l l' δ hδ0 hδ1 hll h
  rw [(eq1_proof E K ψ hψ h0 l δ hδ0 hδ1).2.1] at h
  rw [(eq1_proof E K ψ hψ h0 l' δ hδ0 hδ1).2.1]
  have hw : width (2 * l + 1) δ ≤ ROT2.succProb K ψ := by
    by_contra hlt
    exact absurd h (not_le.2 (succFormula_lt (by omega) hδ0 (not_le.1 hlt)))
  exact succFormula_ge (succProb_le_one K hψ)
    ((width_anti (by omega) (by omega) hδ0 hδ1).trans hw)

/-- `log(2/δ)/√λ ≤ L` gives `w ≤ λ`. -/
lemma width_le_of_log {L : ℕ} (hL : 1 ≤ L) {δ lam : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 < lam)
    (h : Real.log (2 / δ) / Real.sqrt lam ≤ L) : width L δ ≤ lam := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs := Real.sqrt_pos.2 hlam
  have hlog : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have h1 : Real.log (2 / δ) / L ≤ Real.sqrt lam := by
    rw [div_le_iff₀ hL', mul_comm]
    rwa [div_le_iff₀ hs] at h
  calc width L δ ≤ (Real.log (2 / δ) / L) ^ 2 := widthBound_proof L hL δ hδ0 hδ1
    _ ≤ Real.sqrt lam ^ 2 := pow_le_pow_left₀ (div_nonneg hlog hL'.le) h1 2
    _ = lam := Real.sq_sqrt hlam.le

/-- **Claim `Eq3`.** -/
theorem eq3_proof : Eq3 E := by
  intro K _ ψ hψ h0 l δ hδ0 hδ1 h
  exact fixedPoint_proof E K ψ hψ h0 l δ hδ0 hδ1 (width_le_of_log (by omega) hδ0 hδ1 h0 h)

/-- **Claim `Grover`.** -/
theorem grover_proof : Grover E := by
  intro l j _ _
  have hgam : gam (2 * l + 1) 1 = 1 := by
    rw [gam, inv_one, chebTInv, Real.arcosh_zero, zero_div, Real.cosh_zero, inv_one]
  have hα : ∀ i, alpha l 1 i = Real.pi := by
    intro i
    rw [alpha, hgam, one_pow, sub_self, Real.sqrt_zero, mul_zero, arccot, Real.arctan_zero,
      sub_zero]
    ring
  refine ⟨hα j, by rw [beta, hα], fun s t => ?_⟩
  rw [beta, hα, hα]
  exact (generalizes_proof E).2.2 s t _ _ (Or.inl rfl) (Or.inr rfl)

end

end QCertBench.FPAA
