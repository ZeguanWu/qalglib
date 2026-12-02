import QCertBench.QLSFROMAPPROX.Statement

/-!
# QLSFROMAPPROX: Proposition 9

CKS's proof, (12)–(15), with (15)'s first step repaired (`ITEM.md`, issue (a)): the second term of (12) is
`‖(C − D)ψ‖/‖Dψ‖`, not `|‖Cψ‖ − ‖Dψ‖|/‖Dψ‖`.

* `norm_unitOf_sub_le`: `‖u/‖u‖ − w/‖w‖‖ ≤ 2‖u − w‖/‖w‖` for `w ≠ 0` ((12)–(15): the first term is
  `|‖w‖ − ‖u‖|/‖w‖ ≤ ‖u − w‖/‖w‖`, the second `‖u − w‖/‖w‖`).
* `close_core`: if `‖u‖ ≥ r > 0` and `‖u − w‖ ≤ εr` with `ε < 1/2`, then `w ≠ 0` and the normalized vectors are
  within `4ε` ((13): `‖w‖ ≥ (1 − ε)r ≥ r/2`).
* `prop9`: `‖Cψ‖ ≥ ‖ψ‖` from `‖C⁻¹‖ ≤ 1`, then `close_core` with `u = Cψ`, `w = Dψ`, `r = ‖ψ‖`.
-/

namespace QCertBench.QLSFROMAPPROX

open Matrix

noncomputable section

section Vectors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

lemma unitOf_zero : unitOf (0 : E) = 0 := by
  rw [unitOf, smul_zero]

/-- **(12)–(15), repaired**: `‖u/‖u‖ − w/‖w‖‖ ≤ 2‖u − w‖/‖w‖`. -/
lemma norm_unitOf_sub_le (u w : E) (hw : w ≠ 0) :
    ‖unitOf u - unitOf w‖ ≤ 2 * ‖u - w‖ / ‖w‖ := by
  have hb : 0 < ‖w‖ := norm_pos_iff.2 hw
  have key : unitOf u - unitOf w =
      (((‖u‖ : ℂ))⁻¹ - ((‖w‖ : ℂ))⁻¹) • u + ((‖w‖ : ℂ))⁻¹ • (u - w) := by
    simp only [unitOf, sub_smul, smul_sub]
    abel
  have h1 : ‖(((‖u‖ : ℂ))⁻¹ - ((‖w‖ : ℂ))⁻¹) • u‖ ≤ ‖u - w‖ / ‖w‖ := by
    rw [norm_smul]
    by_cases hu : u = 0
    · rw [hu, norm_zero, mul_zero]
      positivity
    have ha : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hc : ((‖u‖ : ℂ))⁻¹ - ((‖w‖ : ℂ))⁻¹ = ((‖u‖⁻¹ - ‖w‖⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have h2 : |‖u‖⁻¹ - ‖w‖⁻¹| * ‖u‖ = |‖w‖ - ‖u‖| / ‖w‖ := by
      rw [inv_sub_inv ha.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha hb)]
      field_simp
    rw [hc, Complex.norm_real, Real.norm_eq_abs, h2]
    refine div_le_div_of_nonneg_right ?_ hb.le
    rw [norm_sub_rev]
    exact abs_norm_sub_norm_le w u
  have h3 : ‖((‖w‖ : ℂ))⁻¹ • (u - w)‖ = ‖u - w‖ / ‖w‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb, inv_mul_eq_div]
  rw [key]
  calc _ ≤ ‖(((‖u‖ : ℂ))⁻¹ - ((‖w‖ : ℂ))⁻¹) • u‖ + ‖((‖w‖ : ℂ))⁻¹ • (u - w)‖ := norm_add_le _ _
    _ ≤ ‖u - w‖ / ‖w‖ + ‖u - w‖ / ‖w‖ := add_le_add h1 h3.le
    _ = 2 * ‖u - w‖ / ‖w‖ := by ring

/-- **The core of Proposition 9**: `‖u‖ ≥ r > 0`, `‖u − w‖ ≤ εr` and `ε < 1/2` give `w ≠ 0` (indeed
`‖w‖ ≥ r/2`) and `‖u/‖u‖ − w/‖w‖‖ ≤ 4ε`. -/
lemma close_core (u w : E) {r ε : ℝ} (hr : 0 < r) (hu : r ≤ ‖u‖) (huw : ‖u - w‖ ≤ ε * r)
    (hε : ε < 1 / 2) : r / 2 ≤ ‖w‖ ∧ ‖unitOf u - unitOf w‖ ≤ 4 * ε := by
  have hε0 : 0 ≤ ε := by
    by_contra h
    have : ε * r < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) hr
    linarith [norm_nonneg (u - w)]
  have htri : ‖u‖ - ‖w‖ ≤ ‖u - w‖ := norm_sub_norm_le u w
  have hw2 : r / 2 ≤ ‖w‖ := by nlinarith
  have hwpos : 0 < ‖w‖ := by linarith
  refine ⟨hw2, (norm_unitOf_sub_le u w (norm_pos_iff.1 hwpos)).trans ?_⟩
  rw [div_le_iff₀ hwpos]
  nlinarith

/-- **CKS Proposition 9.** -/
theorem prop9 : Prop9 := by
  intro ι _ _ C D ε _ hC hCinv hCD hε ψ hψ
  have hψ0 : 0 < ‖ψ‖ := norm_pos_iff.2 hψ
  have hback : Matrix.toEuclideanCLM (𝕜 := ℂ) C⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℂ) C ψ) = ψ := by
    rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).1 hC),
      map_one, one_apply_eq_self]
  have hlow : ‖ψ‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C ψ‖ := by
    have h := hCinv (Matrix.toEuclideanCLM (𝕜 := ℂ) C ψ)
    rwa [hback] at h
  have hdiff : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) C ψ - Matrix.toEuclideanCLM (𝕜 := ℂ) D ψ‖ ≤ ε * ‖ψ‖ := by
    have h := hCD ψ
    rwa [map_sub, _root_.sub_apply] at h
  exact (close_core _ _ hψ0 hlow hdiff hε).2

end Vectors

end

end QCertBench.QLSFROMAPPROX
