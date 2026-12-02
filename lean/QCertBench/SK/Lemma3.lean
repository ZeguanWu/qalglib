import QCertBench.SK.ExpBounds
import QCertBench.SK.Lemma1

/-!
# SK: DN05 Lemma 3 (the group commutator of exponentials)

DN05: "This is easily verified using the standard series expansion for matrix exponentials." A
local derivation (rule 4; issue SK-6), with our own constant `c₁ = 100` (DN05's `c₁ ≈ 4` is not
claimed). With `X = iF`, `Y = iG` (`‖X‖, ‖Y‖ ≤ δ`), `exp(i × i[F, G]) = exp(XY − YX)`.

* For `δ ≤ 1/2`: each factor is `exp(±Z) = p(±Z) + O(δ³)` with `p(Z) = I + Z + Z²/2`
  (`norm_exp_sub_quad_le`); `p(X) p(Y) p(−X) p(−Y) = I + (XY − YX) + O(δ³)` (the expansion
  below, where the second-order terms cancel to the commutator); and
  `exp(XY − YX) = I + (XY − YX) + O(δ⁴)`.
* For `δ > 1/2`: both matrices are unitary, so their distance is at most `2 ≤ 100 δ³`.
-/

namespace QCertBench.SK

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {d : ℕ}

/-- The second-order Taylor polynomial `I + Z + Z²/2`. -/
def quad (Z : Mat d) : Mat d := 1 + Z + (1 / 2 : ℂ) • (Z * Z)

theorem telescope4 (e₁ e₂ e₃ e₄ p₁ p₂ p₃ p₄ : Mat d) :
    e₁ * e₂ * e₃ * e₄ - p₁ * p₂ * p₃ * p₄ =
      (e₁ - p₁) * e₂ * e₃ * e₄ + p₁ * (e₂ - p₂) * e₃ * e₄ + p₁ * p₂ * (e₃ - p₃) * e₄ +
        p₁ * p₂ * p₃ * (e₄ - p₄) := by
  noncomm_ring

theorem expand4 (a b a' b' : Mat d) :
    (1 + a) * (1 + b) * (1 + a') * (1 + b') =
      1 + (a + b + a' + b') + (a * b + a * a' + a * b' + b * a' + b * b' + a' * b') +
        (a * b * a' + a * b * b' + a * a' * b' + b * a' * b') + a * b * a' * b' := by
  noncomm_ring

theorem second_order (X Y u w : Mat d) :
    ((X + u) + (Y + w) + (-X + u) + (-Y + w)) +
      ((X + u) * (Y + w) + (X + u) * (-X + u) + (X + u) * (-Y + w) + (Y + w) * (-X + u) +
        (Y + w) * (-Y + w) + (-X + u) * (-Y + w)) - (X * Y - Y * X) =
      ((u + u - X * X) + (w + w - Y * Y) + (X * u - u * X) + (Y * w - w * Y)) +
        (X * w - u * Y + (u * w + u * w + u * w) + u * u + Y * u - w * X + w * u + w * w) := by
  noncomm_ring

/-- The polynomial part: `‖p(X) p(Y) p(−X) p(−Y) − I − (XY − YX)‖ ≤ 23 δ³` for
`‖X‖, ‖Y‖ ≤ δ ≤ 1`. -/
theorem quad_product_bound {X Y : Mat d} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hX : ‖X‖ ≤ δ)
    (hY : ‖Y‖ ≤ δ) :
    ‖quad X * quad Y * quad (-X) * quad (-Y) - (1 + (X * Y - Y * X))‖ ≤ 23 * δ ^ 3 := by
  set u : Mat d := (1 / 2 : ℂ) • (X * X) with hu
  set w : Mat d := (1 / 2 : ℂ) • (Y * Y) with hw
  have hqX : quad X = 1 + (X + u) := by rw [quad]; abel
  have hqY : quad Y = 1 + (Y + w) := by rw [quad]; abel
  have hqX' : quad (-X) = 1 + (-X + u) := by rw [quad, neg_mul_neg]; abel
  have hqY' : quad (-Y) = 1 + (-Y + w) := by rw [quad, neg_mul_neg]; abel
  have hu2 : u + u = X * X := by rw [hu, ← add_smul]; norm_num
  have hw2 : w + w = Y * Y := by rw [hw, ← add_smul]; norm_num
  have hXu : X * u = u * X := by rw [hu, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hYw : Y * w = w * Y := by rw [hw, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have nu : ‖u‖ ≤ δ ^ 2 / 2 := by
    rw [hu, norm_smul]
    have : ‖X * X‖ ≤ δ * δ := (norm_mul_le _ _).trans (by gcongr)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]; nlinarith [norm_nonneg (X * X)]
  have nw : ‖w‖ ≤ δ ^ 2 / 2 := by
    rw [hw, norm_smul]
    have : ‖Y * Y‖ ≤ δ * δ := (norm_mul_le _ _).trans (by gcongr)
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]; nlinarith [norm_nonneg (Y * Y)]
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have na : ‖X + u‖ ≤ 3 / 2 * δ := (norm_add_le _ _).trans (by linarith)
  have nb : ‖Y + w‖ ≤ 3 / 2 * δ := (norm_add_le _ _).trans (by linarith)
  have na' : ‖-X + u‖ ≤ 3 / 2 * δ := (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  have nb' : ‖-Y + w‖ ≤ 3 / 2 * δ := (norm_add_le _ _).trans (by rw [norm_neg]; linarith)
  rw [hqX, hqY, hqX', hqY', expand4]
  have key : 1 + ((X + u) + (Y + w) + (-X + u) + (-Y + w)) +
      ((X + u) * (Y + w) + (X + u) * (-X + u) + (X + u) * (-Y + w) + (Y + w) * (-X + u) +
        (Y + w) * (-Y + w) + (-X + u) * (-Y + w)) +
      ((X + u) * (Y + w) * (-X + u) + (X + u) * (Y + w) * (-Y + w) +
        (X + u) * (-X + u) * (-Y + w) + (Y + w) * (-X + u) * (-Y + w)) +
      (X + u) * (Y + w) * (-X + u) * (-Y + w) - (1 + (X * Y - Y * X)) =
      (X * w - u * Y + (u * w + u * w + u * w) + u * u + Y * u - w * X + w * u + w * w) +
      ((X + u) * (Y + w) * (-X + u) + (X + u) * (Y + w) * (-Y + w) +
        (X + u) * (-X + u) * (-Y + w) + (Y + w) * (-X + u) * (-Y + w)) +
      (X + u) * (Y + w) * (-X + u) * (-Y + w) := by
    have h2 := second_order X Y u w
    rw [hu2, hw2, hXu, hYw, sub_self, sub_self, sub_self, sub_self, add_zero, add_zero, add_zero,
      zero_add] at h2
    rw [← h2]; abel
  rw [key]
  -- the second-order remainder
  have r1 : ‖X * w‖ ≤ δ * (δ ^ 2 / 2) := (norm_mul_le _ _).trans (by gcongr)
  have r2 : ‖u * Y‖ ≤ δ ^ 2 / 2 * δ := (norm_mul_le _ _).trans (by gcongr)
  have r3 : ‖u * w‖ ≤ δ ^ 2 / 2 * (δ ^ 2 / 2) := (norm_mul_le _ _).trans (by gcongr)
  have r4 : ‖u * u‖ ≤ δ ^ 2 / 2 * (δ ^ 2 / 2) := (norm_mul_le _ _).trans (by gcongr)
  have r5 : ‖Y * u‖ ≤ δ * (δ ^ 2 / 2) := (norm_mul_le _ _).trans (by gcongr)
  have r6 : ‖w * X‖ ≤ δ ^ 2 / 2 * δ := (norm_mul_le _ _).trans (by gcongr)
  have r7 : ‖w * u‖ ≤ δ ^ 2 / 2 * (δ ^ 2 / 2) := (norm_mul_le _ _).trans (by gcongr)
  have r8 : ‖w * w‖ ≤ δ ^ 2 / 2 * (δ ^ 2 / 2) := (norm_mul_le _ _).trans (by gcongr)
  have hR2 : ‖X * w - u * Y + (u * w + u * w + u * w) + u * u + Y * u - w * X + w * u + w * w‖ ≤
      2 * δ ^ 3 + 6 * (δ ^ 2 / 2 * (δ ^ 2 / 2)) := by
    have s1 := norm_add_le (X * w - u * Y + (u * w + u * w + u * w) + u * u + Y * u - w * X +
      w * u) (w * w)
    have s2 := norm_add_le (X * w - u * Y + (u * w + u * w + u * w) + u * u + Y * u - w * X)
      (w * u)
    have s3 := norm_sub_le (X * w - u * Y + (u * w + u * w + u * w) + u * u + Y * u) (w * X)
    have s4 := norm_add_le (X * w - u * Y + (u * w + u * w + u * w) + u * u) (Y * u)
    have s5 := norm_add_le (X * w - u * Y + (u * w + u * w + u * w)) (u * u)
    have s6 := norm_add_le (X * w - u * Y) (u * w + u * w + u * w)
    have s7 := norm_sub_le (X * w) (u * Y)
    have s8 := norm_add3_le' (u * w) (u * w) (u * w)
    nlinarith
  -- the third- and fourth-order terms
  have t1 : ‖(X + u) * (Y + w) * (-X + u)‖ ≤ 3 / 2 * δ * (3 / 2 * δ) * (3 / 2 * δ) :=
    (norm_mul3_le _ _ _).trans (by gcongr)
  have t2 : ‖(X + u) * (Y + w) * (-Y + w)‖ ≤ 3 / 2 * δ * (3 / 2 * δ) * (3 / 2 * δ) :=
    (norm_mul3_le _ _ _).trans (by gcongr)
  have t3 : ‖(X + u) * (-X + u) * (-Y + w)‖ ≤ 3 / 2 * δ * (3 / 2 * δ) * (3 / 2 * δ) :=
    (norm_mul3_le _ _ _).trans (by gcongr)
  have t4 : ‖(Y + w) * (-X + u) * (-Y + w)‖ ≤ 3 / 2 * δ * (3 / 2 * δ) * (3 / 2 * δ) :=
    (norm_mul3_le _ _ _).trans (by gcongr)
  have t5 : ‖(X + u) * (Y + w) * (-X + u) * (-Y + w)‖ ≤
      3 / 2 * δ * (3 / 2 * δ) * (3 / 2 * δ) * (3 / 2 * δ) :=
    (norm_mul4_le _ _ _ _).trans (by gcongr)
  have s9 := norm_add4_le' ((X + u) * (Y + w) * (-X + u)) ((X + u) * (Y + w) * (-Y + w))
    ((X + u) * (-X + u) * (-Y + w)) ((Y + w) * (-X + u) * (-Y + w))
  have s10 := norm_add3_le'
    (X * w - u * Y + (u * w + u * w + u * w) + u * u + Y * u - w * X + w * u + w * w)
    ((X + u) * (Y + w) * (-X + u) + (X + u) * (Y + w) * (-Y + w) +
        (X + u) * (-X + u) * (-Y + w) + (Y + w) * (-X + u) * (-Y + w))
    ((X + u) * (Y + w) * (-X + u) * (-Y + w))
  have hδ4 : δ ^ 4 ≤ δ ^ 3 := pow_le_pow_of_le_one hδ0 hδ1 (by norm_num)
  have hδ3 : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
  linarith

/-- **DN05 Lemma 3, Eq. (32)**, with `c₁ = 100`. -/
theorem lemma3 : Lemma3 := by
  refine ⟨100, ?_⟩
  intro d F G δ hF hG hFδ hGδ
  have hδ0 : 0 < δ := (norm_nonneg F).trans_lt hFδ
  have hX : ‖Complex.I • F‖ ≤ δ := by rw [norm_smul, Complex.norm_I, one_mul]; exact hFδ.le
  have hY : ‖Complex.I • G‖ ≤ δ := by rw [norm_smul, Complex.norm_I, one_mul]; exact hGδ.le
  have hX' : ‖-(Complex.I • F)‖ ≤ δ := by rw [norm_neg]; exact hX
  have hY' : ‖-(Complex.I • G)‖ ≤ δ := by rw [norm_neg]; exact hY
  have eF' : (-Complex.I) • F = -(Complex.I • F) := neg_smul _ _
  have eG' : (-Complex.I) • G = -(Complex.I • G) := neg_smul _ _
  have eZ : Complex.I • (Complex.I • (F * G - G * F)) =
      Complex.I • F * (Complex.I • G) - Complex.I • G * (Complex.I • F) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
  unfold opDist
  rw [eF', eG', eZ]
  set X := Complex.I • F
  set Y := Complex.I • G
  have uX : NormedSpace.exp X ∈ unitaryGroup (Fin d) ℂ := by
    have := exp_I_smul_mem_unitary hF 1; simpa using this
  have uY : NormedSpace.exp Y ∈ unitaryGroup (Fin d) ℂ := by
    have := exp_I_smul_mem_unitary hG 1; simpa using this
  have uX' : NormedSpace.exp (-X) ∈ unitaryGroup (Fin d) ℂ := by
    have := exp_I_smul_mem_unitary hF (-1); simpa [X, neg_smul] using this
  have uY' : NormedSpace.exp (-Y) ∈ unitaryGroup (Fin d) ℂ := by
    have := exp_I_smul_mem_unitary hG (-1); simpa [Y, neg_smul] using this
  have hXh : Xᴴ = -X := by
    simp only [X, conjTranspose_smul, hF.eq, ← neg_smul]; congr 1; simp
  have hYh : Yᴴ = -Y := by
    simp only [Y, conjTranspose_smul, hG.eq, ← neg_smul]; congr 1; simp
  have uZ : NormedSpace.exp (X * Y - Y * X) ∈ unitaryGroup (Fin d) ℂ := by
    refine exp_mem_unitary_of_skew ?_
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hXh, hYh]; noncomm_ring
  have nE : ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) *
      NormedSpace.exp (-Y)‖ ≤ 1 :=
    norm_le_one_of_unitary (mul_mem (mul_mem (mul_mem uX uY) uX') uY')
  have nZ := norm_le_one_of_unitary uZ
  by_cases hδ : δ ≤ 1 / 2
  swap
  · push Not at hδ
    have h8 : (1 / 8 : ℝ) < δ ^ 3 := by
      have := pow_lt_pow_left₀ hδ (by norm_num) (by norm_num : (3 : ℕ) ≠ 0); norm_num at this ⊢
      linarith
    calc _ ≤ ‖NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) *
          NormedSpace.exp (-Y)‖ + ‖NormedSpace.exp (X * Y - Y * X)‖ := norm_sub_le _ _
      _ ≤ 100 * δ ^ 3 := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  -- the exponentials against their quadratic Taylor polynomials
  have qX := norm_exp_sub_quad_le X (hX.trans hδ1)
  have qY := norm_exp_sub_quad_le Y (hY.trans hδ1)
  have qX' := norm_exp_sub_quad_le (-X) (hX'.trans hδ1)
  have qY' := norm_exp_sub_quad_le (-Y) (hY'.trans hδ1)
  simp only [neg_mul_neg] at qX' qY'
  have p3 : ∀ {Z : Mat d}, ‖Z‖ ≤ δ → ‖Z‖ ^ 3 ≤ δ ^ 3 := fun h => pow_le_pow_left₀ (norm_nonneg _) h 3
  have hδ3 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have nRX : ‖NormedSpace.exp X - quad X‖ ≤ δ ^ 3 := qX.trans (p3 hX)
  have nRY : ‖NormedSpace.exp Y - quad Y‖ ≤ δ ^ 3 := qY.trans (p3 hY)
  have nRX' : ‖NormedSpace.exp (-X) - quad (-X)‖ ≤ δ ^ 3 := by
    rw [quad, neg_mul_neg]; exact qX'.trans (p3 hX')
  have nRY' : ‖NormedSpace.exp (-Y) - quad (-Y)‖ ≤ δ ^ 3 := by
    rw [quad, neg_mul_neg]; exact qY'.trans (p3 hY')
  have nqX : ‖quad X‖ ≤ 2 := by
    have := norm_sub_norm_le (quad X) (NormedSpace.exp X)
    rw [norm_sub_rev] at this; linarith [norm_le_one_of_unitary uX]
  have nqY : ‖quad Y‖ ≤ 2 := by
    have := norm_sub_norm_le (quad Y) (NormedSpace.exp Y)
    rw [norm_sub_rev] at this; linarith [norm_le_one_of_unitary uY]
  have nqX' : ‖quad (-X)‖ ≤ 2 := by
    have := norm_sub_norm_le (quad (-X)) (NormedSpace.exp (-X))
    rw [norm_sub_rev] at this; linarith [norm_le_one_of_unitary uX']
  have neY := norm_le_one_of_unitary uY
  have neX' := norm_le_one_of_unitary uX'
  have neY' := norm_le_one_of_unitary uY'
  have hT := telescope4 (NormedSpace.exp X) (NormedSpace.exp Y) (NormedSpace.exp (-X))
    (NormedSpace.exp (-Y)) (quad X) (quad Y) (quad (-X)) (quad (-Y))
  have e1 : ‖(NormedSpace.exp X - quad X) * NormedSpace.exp Y * NormedSpace.exp (-X) *
      NormedSpace.exp (-Y)‖ ≤ δ ^ 3 * 1 * 1 * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have e2 : ‖quad X * (NormedSpace.exp Y - quad Y) * NormedSpace.exp (-X) *
      NormedSpace.exp (-Y)‖ ≤ 2 * δ ^ 3 * 1 * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have e3 : ‖quad X * quad Y * (NormedSpace.exp (-X) - quad (-X)) * NormedSpace.exp (-Y)‖ ≤
      2 * 2 * δ ^ 3 * 1 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have e4 : ‖quad X * quad Y * quad (-X) * (NormedSpace.exp (-Y) - quad (-Y))‖ ≤
      2 * 2 * 2 * δ ^ 3 := (norm_mul4_le _ _ _ _).trans (by gcongr)
  have sT := norm_add4_le' ((NormedSpace.exp X - quad X) * NormedSpace.exp Y *
      NormedSpace.exp (-X) * NormedSpace.exp (-Y))
    (quad X * (NormedSpace.exp Y - quad Y) * NormedSpace.exp (-X) * NormedSpace.exp (-Y))
    (quad X * quad Y * (NormedSpace.exp (-X) - quad (-X)) * NormedSpace.exp (-Y))
    (quad X * quad Y * quad (-X) * (NormedSpace.exp (-Y) - quad (-Y)))
  rw [← hT] at sT
  -- the polynomial part
  have hP := quad_product_bound hδ0.le hδ1 hX hY
  -- `exp(XY − YX)` against `I + (XY − YX)`
  have nZc : ‖X * Y - Y * X‖ ≤ 2 * δ ^ 2 := by
    have h1 : ‖X * Y‖ ≤ δ * δ := (norm_mul_le _ _).trans (by gcongr)
    have h2 : ‖Y * X‖ ≤ δ * δ := (norm_mul_le _ _).trans (by gcongr)
    have := norm_sub_le (X * Y) (Y * X)
    linarith
  have hδsq : δ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hδ0.le hδ 2
  have hZ1 : ‖X * Y - Y * X‖ ≤ 1 := by linarith
  have hL := norm_exp_sub_lin_le (X * Y - Y * X) hZ1
  have hL' : ‖X * Y - Y * X‖ ^ 2 ≤ 4 * δ ^ 4 :=
    calc ‖X * Y - Y * X‖ ^ 2 ≤ (2 * δ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) nZc 2
      _ = 4 * δ ^ 4 := by ring
  have hδ4 : δ ^ 4 ≤ δ ^ 3 / 2 :=
    calc δ ^ 4 = δ * δ ^ 3 := by ring
      _ ≤ 1 / 2 * δ ^ 3 := mul_le_mul_of_nonneg_right hδ (pow_nonneg hδ0.le 3)
      _ = δ ^ 3 / 2 := by ring
  have split : NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) *
      NormedSpace.exp (-Y) - NormedSpace.exp (X * Y - Y * X) =
      (NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
        quad X * quad Y * quad (-X) * quad (-Y)) +
      (quad X * quad Y * quad (-X) * quad (-Y) - (1 + (X * Y - Y * X))) -
      (NormedSpace.exp (X * Y - Y * X) - (1 + (X * Y - Y * X))) := by abel
  rw [split]
  have s1 := norm_sub_le
    ((NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
        quad X * quad Y * quad (-X) * quad (-Y)) +
      (quad X * quad Y * quad (-X) * quad (-Y) - (1 + (X * Y - Y * X))))
    (NormedSpace.exp (X * Y - Y * X) - (1 + (X * Y - Y * X)))
  have s2 := norm_add_le
    (NormedSpace.exp X * NormedSpace.exp Y * NormedSpace.exp (-X) * NormedSpace.exp (-Y) -
        quad X * quad Y * quad (-X) * quad (-Y))
    (quad X * quad Y * quad (-X) * quad (-Y) - (1 + (X * Y - Y * X)))
  have hδ3' : 0 ≤ δ ^ 3 := pow_nonneg hδ0.le 3
  linarith

end

end QCertBench.SK
