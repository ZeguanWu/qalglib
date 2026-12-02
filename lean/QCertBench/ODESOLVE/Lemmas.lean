import QCertBench.ODESOLVE.Statement
import QCertBench.ODETAYLORLS.Main

/-!
# ODESOLVE: Lemmas 13–15 and facts about blocks

BCOW17 Appendix B (pp. 19–20).
* `nrm_sub_le` (Lemma 13): `ψ̃ − φ̃ = (ψ − φ)/‖ψ‖ + (1/‖ψ‖ − 1/‖φ‖)φ`, and the second term has norm
  `|‖φ‖ − ‖ψ‖|/‖ψ‖ ≤ ‖ψ − φ‖/‖ψ‖` (Eq. (143)).
* Lemma 15: the first components satisfy `‖αψ₀ − βφ₀‖ ≤ ‖ψ − φ‖ ≤ δ` (Eq. (144)), so
  `β = ‖βφ₀‖ ≥ α − δ` (Eq. (148)).
* Lemma 14: by Lemma 15, `β > 0`; Lemma 13 for `αψ₀` and `βφ₀` gives `‖ψ₀ − φ₀‖ ≤ 2δ/α ≤ 2δ/(α − δ)`.
  (The source's Eq. (147) reaches `2δ/(α − δ)` by a different chain of triangle inequalities.)
* Blocks: `blk` is linear and `‖blk v l‖ ≤ ‖v‖` (ODETAYLORLS's `norm_sq_eq_nb`).
-/

namespace QCertBench.ODESOLVE

open Matrix QCertBench.ODETAYLORLS

noncomputable section

section Nrm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma nrm_eq (v : E) : nrm v = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by
  rw [nrm, Complex.ofReal_inv]

lemma norm_real_smul {r : ℝ} (hr : 0 ≤ r) (v : E) : ‖(r : ℂ) • v‖ = r * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]

lemma norm_nrm' {v : E} (hv : v ≠ 0) : ‖nrm v‖ = 1 := by
  rw [nrm_eq, norm_real_smul (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

lemma nrm_of_norm_one {v : E} (hv : ‖v‖ = 1) : nrm v = v := by
  rw [nrm_eq, hv, inv_one, Complex.ofReal_one, one_smul]

lemma nrm_real_smul {r : ℝ} (hr : 0 < r) (v : E) : nrm ((r : ℂ) • v) = nrm v := by
  rcases eq_or_ne v 0 with h | h
  · simp [h, nrm]
  have hv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [nrm_eq, nrm_eq, smul_smul, norm_real_smul hr.le, ← Complex.ofReal_mul,
    show (r * ‖v‖)⁻¹ * r = ‖v‖⁻¹ by field_simp]

/-- **Lemma 13's estimate** (Eq. (143)). -/
lemma nrm_sub_le {ψ φ : E} {α β : ℝ} (hα : 0 < α) (hαψ : α ≤ ‖ψ‖) (hβ : ‖ψ - φ‖ ≤ β) :
    ‖nrm ψ - nrm φ‖ ≤ 2 * β / α := by
  have hψ : 0 < ‖ψ‖ := hα.trans_le hαψ
  have key : nrm ψ - nrm φ =
      ((‖ψ‖⁻¹ : ℝ) : ℂ) • (ψ - φ) + ((‖ψ‖⁻¹ - ‖φ‖⁻¹ : ℝ) : ℂ) • φ := by
    rw [nrm_eq, nrm_eq, smul_sub, Complex.ofReal_sub, sub_smul]
    abel
  have h1 : ‖((‖ψ‖⁻¹ : ℝ) : ℂ) • (ψ - φ)‖ = ‖ψ - φ‖ / ‖ψ‖ := by
    rw [norm_real_smul (inv_nonneg.2 hψ.le), inv_mul_eq_div]
  have h2 : ‖((‖ψ‖⁻¹ - ‖φ‖⁻¹ : ℝ) : ℂ) • φ‖ ≤ ‖ψ - φ‖ / ‖ψ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rcases eq_or_ne φ 0 with h | h
    · rw [h, norm_zero, mul_zero]
      positivity
    · have hφ : 0 < ‖φ‖ := norm_pos_iff.mpr h
      have e : (‖ψ‖⁻¹ - ‖φ‖⁻¹) * ‖φ‖ = (‖φ‖ - ‖ψ‖) / ‖ψ‖ := by
        field_simp
      calc |‖ψ‖⁻¹ - ‖φ‖⁻¹| * ‖φ‖ = |(‖ψ‖⁻¹ - ‖φ‖⁻¹) * ‖φ‖| := by rw [abs_mul, abs_of_pos hφ]
        _ = |‖φ‖ - ‖ψ‖| / ‖ψ‖ := by rw [e, abs_div, abs_of_pos hψ]
        _ ≤ ‖φ - ψ‖ / ‖ψ‖ := by gcongr; exact abs_norm_sub_norm_le φ ψ
        _ = ‖ψ - φ‖ / ‖ψ‖ := by rw [norm_sub_rev]
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  calc ‖nrm ψ - nrm φ‖ ≤ ‖ψ - φ‖ / ‖ψ‖ + ‖ψ - φ‖ / ‖ψ‖ := by
        rw [key]
        exact (norm_add_le _ _).trans (by rw [h1]; linarith)
    _ = 2 * ‖ψ - φ‖ / ‖ψ‖ := by ring
    _ ≤ 2 * β / α := by
        rw [div_le_div_iff₀ hψ hα]
        have := mul_le_mul hβ hαψ hα.le hβ0
        linarith

end Nrm

/-- **Lemma 13** (p. 19). -/
theorem lemma13 : Lemma13 := fun _ _ _ _ _ _ _ hα hαψ hβ => nrm_sub_le hα hαψ hβ

section Two

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma norm_fst_twoBlock_sub_le (α β : ℝ) (ψ₀ ψ₁ φ₀ φ₁ : E) :
    ‖(α : ℂ) • ψ₀ - (β : ℂ) • φ₀‖ ≤ ‖twoBlock α ψ₀ ψ₁ - twoBlock β φ₀ φ₁‖ :=
  WithLp.norm_fst_le (x := twoBlock α ψ₀ ψ₁ - twoBlock β φ₀ φ₁)

/-- Lemma 15's estimate (Eq. (148)). -/
lemma lemma15_core {ψ₀ ψ₁ φ₀ φ₁ : E} {α β δ : ℝ} (h0 : ‖ψ₀‖ = 1) (g0 : ‖φ₀‖ = 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hd : ‖twoBlock α ψ₀ ψ₁ - twoBlock β φ₀ φ₁‖ ≤ δ) : α - δ ≤ β := by
  have h1 := (norm_fst_twoBlock_sub_le α β ψ₀ ψ₁ φ₀ φ₁).trans hd
  have h2 := norm_sub_norm_le ((α : ℂ) • ψ₀) ((β : ℂ) • φ₀)
  rw [norm_real_smul hα, norm_real_smul hβ, h0, g0, mul_one, mul_one] at h2
  linarith

end Two

/-- **Lemma 15** (p. 20). -/
theorem lemma15 : Lemma15 := by
  intro E _ _ ψ₀ ψ₁ φ₀ φ₁ α β δ h0 _ g0 _ hα hβ hd _
  exact lemma15_core h0 g0 hα.1 hβ.1 hd

/-- **Lemma 14** (p. 20). -/
theorem lemma14 : Lemma14 := by
  intro E _ _ ψ₀ ψ₁ φ₀ φ₁ α β δ h0 _ g0 _ hα hβ hd hδα
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hd
  have hα0 : 0 < α := hδ.trans_lt hδα
  have hβ0 : 0 < β := by have := lemma15_core h0 g0 hα.1 hβ.1 hd; linarith
  have h1 := (norm_fst_twoBlock_sub_le α β ψ₀ ψ₁ φ₀ φ₁).trans hd
  have h2 := nrm_sub_le (ψ := (α : ℂ) • ψ₀) (φ := (β : ℂ) • φ₀) hα0
    (by rw [norm_real_smul hα.1, h0, mul_one]) h1
  rw [nrm_real_smul hα0, nrm_real_smul hβ0, nrm_of_norm_one h0, nrm_of_norm_one g0] at h2
  refine h2.trans ?_
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-! ## Blocks -/

section Blocks

variable {N D : ℕ}

lemma blk_sub (v w : EuclideanSpace ℂ (Fin D × Fin N)) (l : ℕ) :
    blk (v - w) l = blk v l - blk w l := by
  ext a
  by_cases hl : l < D <;> simp [blk, hl]

lemma blk_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin D × Fin N)) (l : ℕ) :
    blk (c • v) l = c • blk v l := by
  ext a
  by_cases hl : l < D <;> simp [blk, hl]

lemma norm_blk_le (v : EuclideanSpace ℂ (Fin D × Fin N)) (l : ℕ) : ‖blk v l‖ ≤ ‖v‖ := by
  by_cases hl : l < D
  · have h := norm_sq_eq_nb v
    have h2 : nb v.ofLp l ^ 2 ≤ ‖v‖ ^ 2 :=
      h ▸ Finset.single_le_sum (f := fun n => nb v.ofLp n ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.2 hl)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  · have : blk v l = 0 := by ext a; simp [blk, hl]
    rw [this, norm_zero]
    exact norm_nonneg _

end Blocks

end

end QCertBench.ODESOLVE
