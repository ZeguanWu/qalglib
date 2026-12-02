import QCertBench.DISCADIAB.Lemma14

/-!
# DISCADIAB: the wave operator (Proposition 5, (86)–(91)) and the diagonal terms (App. D1)

`Ω(m) = U^A(m)†U(m)`; `Ω(m) − I = ∑_{n=1}^m U^A(n)†(V(n−1)† − I)U^A(n)Ω(n−1)` (Proposition 5 with
(36), (37), as in (86)); `‖U(m) − U^A(m)‖ = ‖Ω(m) − I‖` (17). The diagonal terms (88)–(89) are bounded
by `∑_{n<m} (‖𝓕 − I‖(1 + ‖DP‖) + 3‖DP‖²)` ((D5)), hence by (94).
-/

namespace QCertBench.DISCADIAB

open Finset
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The wave operator `Ω(m) = U^A(m)†U(m)`, CAS22 (27). -/
noncomputable def wave (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (m : ℕ) : Matrix ι ι ℂ :=
  star (adiabaticEvolution W σP m) * evolution W m

/-- `t(n) = U^A(n)†(V(n−1)† − I)U^A(n)`. -/
noncomputable def tterm (W : ℕ → Matrix ι ι ℂ) (σP : ℕ → Set ℂ) (n : ℕ) : Matrix ι ι ℂ :=
  star (adiabaticEvolution W σP n) * (star (Vop W σP (n - 1)) - 1) * adiabaticEvolution W σP n

theorem norm_starProj_le {p : Matrix ι ι ℂ} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have h : ‖p‖ * ‖p‖ = ‖p‖ := by
    rw [← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

/-- The overlap is symmetric in `P ↔ Q`: `S(Q, Q') = S(P, P')`. -/
theorem overlap_one_sub (P P' : Matrix ι ι ℂ) : overlap (1 - P) (1 - P') = overlap P P' := by
  unfold overlap; noncomm_ring

theorem katoRot_one_sub (P P' : Matrix ι ι ℂ) : katoRot (1 - P) (1 - P') = katoRot P P' := by
  unfold katoRot; rw [overlap_one_sub]

/-! ### The diagonal term for one step -/

/-- `p'(2p − I)(p' − p)p' = −p'(p' − p)²p'` for projections `p, p'`. -/
theorem proj_reflect_identity {p p' : Matrix ι ι ℂ} (hp : p * p = p) (hp' : p' * p' = p') :
    p' * (2 * p - 1) * (p' - p) * p' = -(p' * ((p' - p) * (p' - p)) * p') := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hp, hp',
    idem_word hp, idem_word hp']
  noncomm_ring

/-- CAS22 (D2)–(D5), one step: `‖P'(V† − I)P'‖ ≤ (𝒟₁(z) − 1)(1 + z) + 3z²` for `‖P' − P‖ ≤ z < 1`. -/
theorem norm_diag_le {p p' : Matrix ι ι ℂ} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    {z : ℝ} (hz : ‖p' - p‖ ≤ z) (hz1 : z < 1) :
    ‖p' * (star (katoRot p p') - 1) * p'‖ ≤ (D₁ z - 1) * (1 + z) + 3 * z ^ 2 := by
  have hz0 : 0 ≤ z := (norm_nonneg _).trans hz
  obtain ⟨hF1, -⟩ := norm_Fop_bounds hp hp' hz hz1
  have e := katoRot_eq hp hp' (hz.trans_lt hz1)
  have hFs := isSelfAdjoint_Fop ((p' - p) * (p' - p))
  have hDs := (sub_isSelfAdjoint hp hp').star_eq
  set F := Fop ((p' - p) * (p' - p))
  have hRs : star (2 * p - 1) = 2 * p - 1 := by
    rw [show (2 : Matrix ι ι ℂ) * p - 1 = p - (1 - p) by noncomm_ring, star_sub, star_sub, star_one,
      hp.isSelfAdjoint.star_eq]
  have estar : star (katoRot p p') - 1 = (F - 1) + (2 * p - 1) * (p' - p) * (F - 1) + (2 * p - 1) * (p' - p) := by
    rw [e, overlap_eq hp hp', star_mul, hFs.star_eq, star_add, star_one, star_mul, hDs, hRs]
    noncomm_ring
  have hpn := norm_starProj_le hp'
  have hR := norm_two_mul_sub_one_le hp
  have iden := proj_reflect_identity hp.isIdempotentElem.eq hp'.isIdempotentElem.eq
  have expand : p' * (star (katoRot p p') - 1) * p' =
      p' * (F - 1) * p' + p' * (2 * p - 1) * (p' - p) * (F - 1) * p' +
        -(p' * ((p' - p) * (p' - p)) * p') := by
    rw [estar, ← iden]; noncomm_ring
  rw [expand]
  have b1 : ‖p' * (F - 1) * p'‖ ≤ ‖F - 1‖ :=
    calc _ ≤ ‖p'‖ * ‖F - 1‖ * ‖p'‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖F - 1‖ * 1 := by gcongr
      _ = _ := by ring
  have b2 : ‖p' * (2 * p - 1) * (p' - p) * (F - 1) * p'‖ ≤ z * ‖F - 1‖ :=
    calc _ ≤ ‖p'‖ * ‖2 * p - 1‖ * ‖p' - p‖ * ‖F - 1‖ * ‖p'‖ := by
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))
      _ ≤ 1 * 1 * z * ‖F - 1‖ * 1 := by gcongr
      _ = _ := by ring
  have b3 : ‖-(p' * ((p' - p) * (p' - p)) * p')‖ ≤ z ^ 2 := by
    rw [norm_neg]
    calc _ ≤ ‖p'‖ * (‖p' - p‖ * ‖p' - p‖) * ‖p'‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)))
            (norm_nonneg _))
      _ ≤ 1 * (z * z) * 1 := by gcongr
      _ = _ := by ring
  have hD1 : 0 ≤ D₁ z - 1 := by
    have := one_le_D₁ (z := z) (by rw [abs_of_nonneg hz0]; exact hz1); linarith
  calc _ ≤ ‖p' * (F - 1) * p'‖ + ‖p' * (2 * p - 1) * (p' - p) * (F - 1) * p'‖ +
          ‖-(p' * ((p' - p) * (p' - p)) * p')‖ := norm_add₃_le
    _ ≤ ‖F - 1‖ + z * ‖F - 1‖ + z ^ 2 := add_le_add (add_le_add b1 b2) b3
    _ ≤ (D₁ z - 1) + z * (D₁ z - 1) + z ^ 2 := by gcongr
    _ ≤ (D₁ z - 1) * (1 + z) + 3 * z ^ 2 := by nlinarith [sq_nonneg z]

/-- The scalar inequality of (94): `[(1 − z²)^{−1/2} − 1](1 + z) ≤ z²/[2(1 − z)]`. -/
theorem D₁_sub_one_mul_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    (D₁ z - 1) * (1 + z) ≤ z ^ 2 / (2 * (1 - z)) := by
  unfold D₁
  have ha : 0 < 1 - z ^ 2 := by nlinarith
  set s := √(1 - z ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr ha
  have hs2 : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt ha.le
  have hs1 : s ≤ 1 := by
    rw [hs, Real.sqrt_le_one]; nlinarith
  have hz1 : 0 < 1 - z := by linarith
  rw [div_sub_one hs0.ne', div_mul_eq_mul_div, div_le_div_iff₀ hs0 (by positivity)]
  -- `(1 − s)(1 + z) · 2(1 − z) ≤ z² s`, with `z² = 1 − s²`
  have hz2 : z ^ 2 = (1 - s) * (1 + s) := by nlinarith
  rw [hz2]
  have : 0 ≤ 1 - s := by linarith
  nlinarith [mul_nonneg this hs0.le, mul_nonneg this (mul_nonneg hs0.le hs0.le)]

end QCertBench.DISCADIAB
