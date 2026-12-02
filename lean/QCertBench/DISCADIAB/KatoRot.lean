import QCertBench.DISCADIAB.Kato

/-!
# DISCADIAB: the statement's `V_T` (CAS22 (23), Lemmas 7 and 8, Proposition 4's ingredients)

For orthogonal projections `P, P'` with `‖P' − P‖ < 1`, the statement's
`katoRot P P' = (√(SS†))⁻¹ S` equals `𝓕 S` with `𝓕 = Fop ((P' − P)²)` (Lemma 7), is unitary,
satisfies `V P = P' V`, and `‖V − I‖ ≤ 𝒟₂(z)` whenever `‖P' − P‖ ≤ z < 1` (Lemma 8 with (D6), (D11)).
-/

namespace QCertBench.DISCADIAB

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Scalar facts about `𝒟₁`, `𝒟₂` -/

/-- `(1 + z)𝒟₁(z) − 1 = 𝒟₂(z)` for `0 ≤ z < 1` (CAS22 (D11)). -/
theorem D₂_eq {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : (1 + z) * D₁ z - 1 = D₂ z := by
  unfold D₁ D₂
  have ha : 0 < 1 - z := by linarith
  have hb : 0 < 1 + z := by linarith
  have e : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
  rw [e, Real.sqrt_mul hb.le, Real.sqrt_div' _ ha.le]
  have hsa : 0 < √(1 - z) := Real.sqrt_pos.mpr ha
  have hsb : 0 < √(1 + z) := Real.sqrt_pos.mpr hb
  have hb2 : √(1 + z) * √(1 + z) = 1 + z := Real.mul_self_sqrt hb.le
  field_simp
  linear_combination -hb2

theorem D₂_nonneg {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : 0 ≤ D₂ z := by
  rw [← D₂_eq h0 h1]
  have := one_le_D₁ (z := z) (by rw [abs_of_nonneg h0]; exact h1)
  nlinarith

/-- `(1 − b)^{−1/2} ≤ 𝒟₁(z)` when `0 ≤ b ≤ z² < 1`. -/
theorem inv_sqrt_le_D₁ {b z : ℝ} (hb : 0 ≤ b) (hbz : b ≤ z ^ 2) (hz : z ^ 2 < 1) :
    1 / √(1 - b) ≤ D₁ z := by
  unfold D₁
  have h0 : 0 < 1 - z ^ 2 := by linarith
  gcongr

/-! ### The rotation -/

section Rot

variable {P P' : Matrix ι ι ℂ} (hP : IsStarProjection P) (hP' : IsStarProjection P')
include hP hP'

theorem sq_isSelfAdjoint : IsSelfAdjoint ((P' - P) * (P' - P)) := by
  have h := sub_isSelfAdjoint hP hP'
  simpa [sq] using h.pow 2

theorem norm_sq_lt (h1 : ‖P' - P‖ < 1) : ‖(P' - P) * (P' - P)‖ < 1 :=
  calc ‖(P' - P) * (P' - P)‖ ≤ ‖P' - P‖ * ‖P' - P‖ := norm_mul_le _ _
    _ < 1 := by nlinarith [norm_nonneg (P' - P)]

/-- **CAS22 Lemma 7**: `V = 𝓕 S = 𝓕[I + D(2P − I)]`. -/
theorem katoRot_eq (h1 : ‖P' - P‖ < 1) :
    katoRot P P' = Fop ((P' - P) * (P' - P)) * overlap P P' := by
  set B := (P' - P) * (P' - P)
  have hB := sq_isSelfAdjoint hP hP'
  have hB1 := norm_sq_lt hP hP' h1
  unfold katoRot
  congr 1
  rw [overlap_mul_star hP hP']
  have e : (1 : Matrix ι ι ℂ) - B = cfc (fun t : ℝ => 1 - t) B := by
    rw [cfc_sub (hf := by fun_prop) (hg := by fun_prop), cfc_const_one ℝ B, cfc_id' ℝ B]
  rw [e, ← cfc_comp Real.sqrt (fun t : ℝ => 1 - t) B (hf := by fun_prop) (hg := by fun_prop)]
  exact Matrix.inv_eq_left_inv (Fop_mul_sqrt hB hB1)

theorem commute_Fop_left : Commute (Fop ((P' - P) * (P' - P))) P :=
  commute_Fop (commute_sq_left hP hP')

theorem commute_Fop_right : Commute (Fop ((P' - P) * (P' - P))) P' :=
  commute_Fop (commute_sq_right hP hP')

/-- `V V† = I`. -/
theorem katoRot_mul_star (h1 : ‖P' - P‖ < 1) : katoRot P P' * star (katoRot P P') = 1 := by
  have hB := sq_isSelfAdjoint hP hP'
  have hB1 := norm_sq_lt hP hP' h1
  set B := (P' - P) * (P' - P)
  have hc : Commute (Fop B) B := commute_Fop (Commute.refl B)
  rw [katoRot_eq hP hP' h1, star_mul, (isSelfAdjoint_Fop B).star_eq, mul_assoc,
    ← mul_assoc (overlap P P'), overlap_mul_star hP hP', ← mul_assoc]
  rw [show Fop B * (1 - B) * Fop B = Fop B * Fop B * (1 - B) by
    rw [mul_assoc, mul_assoc]; congr 1
    rw [mul_sub, sub_mul, mul_one, one_mul, hc.eq]]
  exact Fop_mul_Fop_mul hB hB1

/-- CAS22 Proposition 4: `V_T` is unitary. -/
theorem katoRot_mem_unitary (h1 : ‖P' - P‖ < 1) : katoRot P P' ∈ unitary (Matrix ι ι ℂ) := by
  have h := katoRot_mul_star hP hP' h1
  exact Unitary.mem_iff.mpr ⟨mul_eq_one_comm.mp h, h⟩

/-- `V P = P' V` (used for CAS22 (30)–(31)). -/
theorem katoRot_mul_proj (h1 : ‖P' - P‖ < 1) : katoRot P P' * P = P' * katoRot P P' := by
  rw [katoRot_eq hP hP' h1, mul_assoc, overlap_mul_proj hP hP', ← mul_assoc,
    (commute_Fop_right hP hP').eq, mul_assoc]

/-- CAS22 (D6), (D9): `‖𝓕 − I‖ ≤ 𝒟₁(z) − 1` and `‖𝓕‖ ≤ 𝒟₁(z)` for `‖P' − P‖ ≤ z < 1`. -/
theorem norm_Fop_bounds {z : ℝ} (hz : ‖P' - P‖ ≤ z) (hz1 : z < 1) :
    ‖Fop ((P' - P) * (P' - P)) - 1‖ ≤ D₁ z - 1 ∧ ‖Fop ((P' - P) * (P' - P))‖ ≤ D₁ z := by
  have hz0 : 0 ≤ z := (norm_nonneg _).trans hz
  have h1 : ‖P' - P‖ < 1 := hz.trans_lt hz1
  have hB := sq_isSelfAdjoint hP hP'
  have hB1 := norm_sq_lt hP hP' h1
  have hb : ‖(P' - P) * (P' - P)‖ ≤ z ^ 2 :=
    (norm_mul_le _ _).trans (by rw [sq]; exact mul_le_mul hz hz (norm_nonneg _) hz0)
  have hz2 : z ^ 2 < 1 := by nlinarith
  have key := inv_sqrt_le_D₁ (norm_nonneg _) hb hz2
  exact ⟨(norm_Fop_sub_one_le hB hB1).trans (by linarith), (norm_Fop_le hB hB1).trans key⟩

/-- **CAS22 Lemma 8** with (D6), (D11): `‖V − I‖ ≤ ‖𝓕 − I‖ + ‖D‖‖𝓕‖ ≤ 𝒟₂(z)`. -/
theorem norm_katoRot_sub_one_le {z : ℝ} (hz : ‖P' - P‖ ≤ z) (hz1 : z < 1) :
    ‖katoRot P P' - 1‖ ≤ D₂ z := by
  have hz0 : 0 ≤ z := (norm_nonneg _).trans hz
  have h1 : ‖P' - P‖ < 1 := hz.trans_lt hz1
  obtain ⟨hF1, hF⟩ := norm_Fop_bounds hP hP' hz hz1
  have e : katoRot P P' - 1 = (Fop ((P' - P) * (P' - P)) - 1) +
      Fop ((P' - P) * (P' - P)) * (P' - P) * (2 * P - 1) := by
    rw [katoRot_eq hP hP' h1, overlap_eq hP hP']
    generalize Fop ((P' - P) * (P' - P)) = G
    noncomm_ring
  generalize Fop ((P' - P) * (P' - P)) = F at e hF1 hF
  rw [e, ← D₂_eq hz0 hz1]
  have hR := norm_two_mul_sub_one_le hP
  calc ‖(F - 1) + F * (P' - P) * (2 * P - 1)‖
      ≤ ‖F - 1‖ + ‖F‖ * ‖P' - P‖ * ‖2 * P - 1‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))))
    _ ≤ (D₁ z - 1) + D₁ z * z * 1 :=
        add_le_add hF1 (mul_le_mul (mul_le_mul hF hz (norm_nonneg _) (D₁_nonneg z)) hR
          (norm_nonneg _) (mul_nonneg (D₁_nonneg z) hz0))
    _ = (1 + z) * D₁ z - 1 := by ring

end Rot

end QCertBench.DISCADIAB
