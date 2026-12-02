import QCertBench.AAEXACT.Statement

/-!
# AAEXACT: the angles of §2.1 and the count bounds

`angles_proof : Angles` and `countBounds_proof : CountBounds`, with the facts about `θ_a`, `m̃`,
`m̄`, `⌊m̃⌋`, `θ̄_a` and `ā` that the other modules use.
* `√a ≤ θ_a ≤ (π/2)√a` (`sin x ≤ x` and Jordan's inequality `(2/π)x ≤ sin x`, Mathlib's
  `Real.sin_le` and `Real.mul_le_sin`).
* `(2m̃ + 1)θ_a = π/2`, so `θ̄_a ≤ θ_a` from `m̄ ≥ m̃`, and `(2m̄ + 1)θ̄_a = π/2` by definition.
* The count `2m̄ + 1` lies between `2m̃ + 1 = π/(2θ_a) ≥ 1/√a` and `2m̃ + 3 ≤ (π/2 + 2)/√a ≤ 4/√a`.
-/

namespace QCertBench.AAEXACT

noncomputable section

variable {a : ℝ}

/-! ## `θ_a` -/

lemma sqrt_le_one' (h1 : a ≤ 1) : Real.sqrt a ≤ 1 :=
  Real.sqrt_le_one.mpr h1

lemma sin_thetaA (h1 : a ≤ 1) : Real.sin (thetaA a) = Real.sqrt a :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg a]) (sqrt_le_one' h1)

lemma sin_sq_thetaA (h0 : 0 ≤ a) (h1 : a ≤ 1) : Real.sin (thetaA a) ^ 2 = a := by
  rw [sin_thetaA h1, Real.sq_sqrt h0]

lemma cos_thetaA (h0 : 0 ≤ a) : Real.cos (thetaA a) = Real.sqrt (1 - a) := by
  rw [thetaA, Real.cos_arcsin, Real.sq_sqrt h0]

lemma thetaA_pos (h0 : 0 < a) : 0 < thetaA a :=
  Real.arcsin_pos.2 (Real.sqrt_pos.2 h0)

lemma thetaA_le : thetaA a ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

lemma sqrt_le_thetaA (h1 : a ≤ 1) : Real.sqrt a ≤ thetaA a := by
  have h := Real.sin_le (Real.arcsin_nonneg.2 (Real.sqrt_nonneg a))
  rwa [← thetaA, sin_thetaA h1] at h

lemma thetaA_le_mul (h1 : a ≤ 1) : thetaA a ≤ Real.pi / 2 * Real.sqrt a := by
  have h := Real.mul_le_sin (Real.arcsin_nonneg.2 (Real.sqrt_nonneg a)) (Real.arcsin_le_pi_div_two _)
  rw [← thetaA, sin_thetaA h1] at h
  have hpi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi] at h
  nlinarith

/-- `θ_a < π/2` for `a < 1`. -/
lemma thetaA_lt (h0 : 0 ≤ a) (h1 : a < 1) : thetaA a < Real.pi / 2 := by
  refine lt_of_le_of_ne thetaA_le fun h => ?_
  have hs := sin_thetaA h1.le
  rw [h, Real.sin_pi_div_two] at hs
  have : a = 1 := by
    have := congrArg (· ^ 2) hs
    simp only [one_pow, Real.sq_sqrt h0] at this
    exact this.symm
  linarith

/-! ## `m̃`, `m̄`, `⌊m̃⌋` -/

lemma mTilde_nonneg (h0 : 0 < a) : 0 ≤ mTilde a := by
  have hθ := thetaA_pos h0
  have hle : thetaA a ≤ Real.pi / 2 := thetaA_le
  rw [mTilde, sub_nonneg, le_div_iff₀ (by positivity)]
  linarith

/-- `(2m̃ + 1)θ_a = π/2`. -/
lemma two_mTilde_mul (h0 : 0 < a) : (2 * mTilde a + 1) * thetaA a = Real.pi / 2 := by
  have hθ := (thetaA_pos h0).ne'
  rw [mTilde]
  field_simp
  ring

lemma mTilde_le_mBar (a : ℝ) : mTilde a ≤ mBar a :=
  Nat.le_ceil _

lemma mBar_lt (h0 : 0 < a) : (mBar a : ℝ) < mTilde a + 1 :=
  Nat.ceil_lt_add_one (mTilde_nonneg h0)

lemma mFloor_le (h0 : 0 < a) : (mFloor a : ℝ) ≤ mTilde a :=
  Nat.floor_le (mTilde_nonneg h0)

lemma lt_mFloor_add_one (a : ℝ) : mTilde a < mFloor a + 1 :=
  Nat.lt_floor_add_one _

/-- If `m̃` is not an integer, `⌊m̃⌋ < m̃`. -/
lemma mFloor_lt (h0 : 0 < a) (hk : ∀ k : ℤ, mTilde a ≠ k) : (mFloor a : ℝ) < mTilde a :=
  lt_of_le_of_ne (mFloor_le h0) fun h => hk (mFloor a) (by rw [← h]; norm_cast)

/-- If `m̃` is not an integer, `⌊m̃⌋ + 1 = ⌈m̃⌉`. -/
lemma mFloor_add_one (h0 : 0 < a) (hk : ∀ k : ℤ, mTilde a ≠ k) : mFloor a + 1 = mBar a := by
  have hlt := mFloor_lt h0 hk
  have hlt' := lt_mFloor_add_one a
  symm
  rw [mBar, Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
  constructor
  · simpa using hlt
  · push_cast
    exact hlt'.le

/-! ## `θ̄_a` and `ā` -/

lemma thetaBar_pos (a : ℝ) : 0 < thetaBar a := by
  rw [thetaBar]
  positivity

lemma thetaBar_le (a : ℝ) : thetaBar a ≤ Real.pi / 2 := by
  rw [thetaBar, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_pos, (Nat.cast_nonneg (mBar a) : (0 : ℝ) ≤ mBar a)]

lemma two_mBar_mul (a : ℝ) : (2 * (mBar a : ℝ) + 1) * thetaBar a = Real.pi / 2 := by
  rw [thetaBar]
  have : (4 * (mBar a : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma thetaBar_le_thetaA (h0 : 0 < a) : thetaBar a ≤ thetaA a := by
  have hθ := thetaA_pos h0
  have hm := mTilde_le_mBar a
  have key := two_mTilde_mul h0
  rw [thetaBar, div_le_iff₀ (by positivity)]
  nlinarith

lemma aBar_pos (a : ℝ) : 0 < aBar a := by
  have h := thetaBar_pos a
  have h' := thetaBar_le a
  rw [aBar]
  exact pow_pos (Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos])) 2

lemma aBar_le (h0 : 0 < a) (h1 : a ≤ 1) : aBar a ≤ a := by
  have hb0 := (thetaBar_pos a).le
  have hle := thetaBar_le_thetaA h0
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) thetaA_le hle
  have hs0 : 0 ≤ Real.sin (thetaBar a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [thetaBar_le a, Real.pi_pos])
  rw [aBar]
  calc Real.sin (thetaBar a) ^ 2 ≤ Real.sin (thetaA a) ^ 2 := pow_le_pow_left₀ hs0 hs 2
    _ = a := sin_sq_thetaA h0.le h1

/-- `ā = sin²(π/(4m̄ + 2))`. -/
lemma aBar_eq (a : ℝ) : aBar a = Real.sin (Real.pi / (4 * (mBar a : ℝ) + 2)) ^ 2 :=
  rfl

/-! ## The claims -/

/-- **`Angles`**. -/
theorem angles_proof : Angles := fun _ h0 h1 =>
  ⟨sin_sq_thetaA h0.le h1, thetaA_pos h0, thetaA_le, mTilde_nonneg h0, thetaBar_le_thetaA h0,
    two_mBar_mul _, aBar_pos _, aBar_le h0 h1⟩

lemma count_lower (h0 : 0 < a) (h1 : a ≤ 1) : 1 / Real.sqrt a ≤ 2 * (mBar a : ℝ) + 1 := by
  have hs := Real.sqrt_pos.2 h0
  have hle := thetaA_le_mul h1
  have hm := mTilde_le_mBar a
  have key := two_mTilde_mul h0
  have h2 : 0 ≤ 2 * mTilde a + 1 := by linarith [mTilde_nonneg h0]
  have h3 : (2 * mTilde a + 1) * thetaA a ≤ (2 * mTilde a + 1) * (Real.pi / 2 * Real.sqrt a) :=
    mul_le_mul_of_nonneg_left hle h2
  rw [key] at h3
  have h4 : 1 ≤ (2 * mTilde a + 1) * Real.sqrt a := by
    by_contra hc
    have hc' := lt_of_not_ge hc
    nlinarith [Real.pi_pos]
  rw [div_le_iff₀ hs]
  nlinarith

lemma count_upper (h0 : 0 < a) (h1 : a ≤ 1) : 2 * (mBar a : ℝ) + 1 ≤ 4 / Real.sqrt a := by
  have hs := Real.sqrt_pos.2 h0
  have hs1 := sqrt_le_one' h1
  have hge := sqrt_le_thetaA h1
  have hlt := mBar_lt h0
  have key := two_mTilde_mul h0
  have h2 : 0 ≤ 2 * mTilde a + 1 := by linarith [mTilde_nonneg h0]
  have h3 : (2 * mTilde a + 1) * Real.sqrt a ≤ (2 * mTilde a + 1) * thetaA a :=
    mul_le_mul_of_nonneg_left hge h2
  rw [le_div_iff₀ hs]
  nlinarith [Real.pi_le_four]

/-- **`CountBounds`**. -/
theorem countBounds_proof : CountBounds := fun _ h0 h1 =>
  ⟨count_lower h0 h1, count_upper h0 h1⟩

end

end QCertBench.AAEXACT
