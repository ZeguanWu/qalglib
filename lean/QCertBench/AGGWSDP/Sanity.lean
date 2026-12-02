import QCertBench.AGGWSDP.Statement

/-!
# AGGWSDP: sanity checks

Not part of the proof. They check that the hypotheses of each claim can hold together and that the algorithm
behaves as AGGW17 describes on small cases:

* **Lemma 6 and the bullets**: the SDP `max Tr(X/2)` subject to `Tr X ≤ 1` on `ℂ¹` (`C = I/2`, `A₀ = I`,
  `b₀ = 1`), the candidate `X = I` (`Tr X = R = 1`), `r = 1`, `θ = 0`, exact `ã₀ = 1`, `c̃ = 1/2`, `α = 1`:
  every hypothesis holds, `c' = 1/2 > 0`, and `P_0(X) ∩ {Σ_j y_j ≤ 1}` contains `y = 1`.
* **The algorithm** (case (b): `α = −1`, `c' = 0`, `r = 1`, corner `(−1, 0)`, `G = {x ≤ −1, y ≥ 0}`):
  * step 1 returns `0` when `α ≥ 0`, `c' ≤ 0`;
  * step 2 returns `e₀` for the point `(−2, 1) ∈ G`;
  * step 3: for `p₀ = (−2, −1)` and `p₁ = (0, 1)`, both outside `G`, the angles are `∠ℓ₀L₁ = π/4`, `∠L₂ℓ₁ = π/4`,
    `∠L₁L₂ = π/2` (sum `π`), and the algorithm returns `q = (1/2, 1/2)`, whose point is the corner;
  * with `p₀` alone it fails (`π/4 + π/2 + 5π/4 > π`).
-/

namespace QCertBench.AGGWSDP

open Matrix QCertBench.MMW
open scoped ComplexOrder

noncomputable section

/-! ## Lemma 6 and the bullets -/

/-- `max Tr(X/2)` subject to `Tr X ≤ 1` on `ℂ¹`. -/
def sdpHalf : SDP (Fin 1) (Fin 1) :=
  ⟨((1 / 2 : ℝ) : ℂ) • 1, fun _ => 1, fun _ => 1⟩

theorem ip_one_one' : ip (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 = 1 := by
  simp [ip, Matrix.trace_one]

theorem normalized_one : normalized (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
  simp [normalized, Matrix.trace_one]

theorem sdpHalf_hermitian : sdpHalf.IsHermitianData := by
  refine ⟨?_, fun _ => isHermitian_one⟩
  show (((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ = _
  rw [conjTranspose_smul, conjTranspose_one]
  simp [sdpHalf]

theorem normLE_smul_one' (c w : ℝ) (h1 : c ≤ w) (h2 : -w ≤ c) :
    NormLE (((c : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) w := by
  refine ⟨?_, ?_⟩
  · have : ((w : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) - ((c : ℝ) : ℂ) • 1 = (((w - c : ℝ)) : ℂ) • 1 := by
      rw [← sub_smul]
      push_cast
      rfl
    rw [this]
    exact PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
  · have : ((c : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) + (w : ℂ) • 1 = (((c + w : ℝ)) : ℂ) • 1 := by
      rw [← add_smul]
      push_cast
      rfl
    rw [this]
    exact PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))

/-- **The hypotheses of `Lemma6` and `Bullets` hold together**, with `c' = 1/2 > 0` and a point of
`P_0(X) ∩ {Σ_j y_j ≤ 1}`. -/
theorem lemma6_hypotheses :
    sdpHalf.IsHermitianData ∧ (∀ j, NormLE (sdpHalf.A j) 1) ∧ NormLE sdpHalf.C 1 ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef ∧ 0 < (1 : Matrix (Fin 1) (Fin 1) ℂ).trace.re ∧
      (1 : Matrix (Fin 1) (Fin 1) ℂ).trace.re ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 0 ∧
      IsApprox sdpHalf 1 0 (fun _ => 1) (1 / 2) ∧ (0 : ℝ) < 1 / 2 - (1 + 1) * 0 ∧
      (fun _ => (1 : ℝ)) ∈ sdpHalf.polytope 1 0 1 ∩ sumAtMost 1 := by
  have hA : ∀ j, NormLE (sdpHalf.A j) 1 := fun _ => by
    have := normLE_smul_one' 1 1 le_rfl (by norm_num)
    simpa [sdpHalf] using this
  refine ⟨sdpHalf_hermitian, hA, ?_, PosSemidef.one, by simp [Matrix.trace_one], by simp [Matrix.trace_one],
    le_rfl, le_rfl, ⟨fun _ => ?_, ?_⟩, by norm_num, ⟨⟨⟨fun _ => zero_le_one, ?_⟩, ?_⟩, ?_⟩⟩
  · exact normLE_smul_one' (1 / 2) 1 (by norm_num) (by norm_num)
  · simp [sdpHalf, normalized_one, ip_one_one']
  · simp [sdpHalf, normalized_one, ip, Matrix.trace_one]
  · simp [SDP.dualValue, sdpHalf]
  · simp [SDP.gap, sdpHalf, ip, Matrix.trace_one]
    norm_num
  · simp [sumAtMost]

/-! ## The algorithm -/

/-- **Step 1**: for `α ≥ 0` and `c' ≤ 0` the algorithm returns `q = 0` at once. -/
theorem oracle2_step1 {m : ℕ} (b ã : Fin m → ℝ) (r : ℝ) :
    (oracle2 b ã 1 0 r).out = some 0 := by
  simp [oracle2]

/-- **Step 2**: in case (b) (`α = −1`, `c' = 0`, `r = 1`) the point `(−2, 1)` lies in `G` and is returned. -/
theorem oracle2_step2 :
    (oracle2 (m := 1) (fun _ => -2) (fun _ => 1) (-1) 0 1).out = some (Pi.single 0 1) := by
  have h : inGTest (-1) 0 1 (toC ((fun _ : Fin 1 => (-2 : ℝ)) 0, (fun _ : Fin 1 => (1 : ℝ)) 0)) := by
    simp [inGTest, cross, edgeL1, edgeL2, corner, toC]
  simp [oracle2, searchStep, List.finRange, h]
  norm_num

/-- `arg (1 + i) = π/4`. -/
theorem arg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
  have h : (1 + Complex.I) = ((Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.cos ((Real.pi / 4 : ℝ) : ℂ) + Complex.sin ((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;> simp <;> field_simp <;> norm_num
  rw [h, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
  constructor <;> linarith [Real.pi_pos]

/-- `arg (−1 − i) = −3π/4`. -/
theorem arg_neg_one_sub_I : Complex.arg (-1 - Complex.I) = -(3 * Real.pi / 4) := by
  have hc : Real.cos (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [Real.cos_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs : Real.sin (-(3 * Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
    rw [Real.sin_neg, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have h : (-1 - Complex.I) = ((Real.sqrt 2 : ℝ) : ℂ) *
      (Complex.cos ((-(3 * Real.pi / 4) : ℝ) : ℂ) + Complex.sin ((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    apply Complex.ext <;> simp <;> field_simp <;> norm_num
  rw [h, Complex.arg_mul_cos_add_sin_mul_I (by positivity)]
  constructor <;> linarith [Real.pi_pos]

/-- The four angles of the step-3 example (`ccwAngle` values). -/
theorem example_angles :
    ccwAngle (-1) (toC (-2, -1) - corner (-1) 0 1) = Real.pi / 4 ∧
      ccwAngle (-1) (toC (0, 1) - corner (-1) 0 1) = 5 * Real.pi / 4 ∧
      ccwAngle (toC (-2, -1) - corner (-1) 0 1) Complex.I = 5 * Real.pi / 4 ∧
      ccwAngle (toC (0, 1) - corner (-1) 0 1) Complex.I = Real.pi / 4 ∧
      ccwAngle Complex.I (-1) = Real.pi / 2 := by
  have e0 : toC (-2, -1) - corner (-1) 0 1 = -1 - Complex.I := by
    apply Complex.ext
    · simp [toC, corner]
      norm_num
    · simp [toC, corner]
  have e1 : toC (0, 1) - corner (-1) 0 1 = 1 + Complex.I := by
    apply Complex.ext <;> simp [toC, corner]
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have small : ∀ x : ℝ, 0 ≤ x → x < 2 * Real.pi → toIcoMod Real.two_pi_pos 0 x = x := fun x h0 h1 =>
    (toIcoMod_eq_self _).2 ⟨h0, by simpa using h1⟩
  have big : toIcoMod Real.two_pi_pos 0 (-(3 * Real.pi / 4)) = 5 * Real.pi / 4 := by
    rw [← toIcoMod_add_right Real.two_pi_pos 0 (-(3 * Real.pi / 4))]
    rw [show -(3 * Real.pi / 4) + 2 * Real.pi = 5 * Real.pi / 4 by ring]
    exact small _ (by positivity) (by linarith [Real.pi_pos])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ccwAngle, e0, show (-1 - Complex.I) * (starRingEnd ℂ) (-1) = 1 + Complex.I by
      simp; ring, arg_one_add_I]
    exact small _ (by positivity) (by linarith [Real.pi_pos])
  · rw [ccwAngle, e1, show (1 + Complex.I) * (starRingEnd ℂ) (-1) = -1 - Complex.I by simp; ring,
      arg_neg_one_sub_I, big]
  · rw [ccwAngle, e0, show Complex.I * (starRingEnd ℂ) (-1 - Complex.I) = -1 - Complex.I by
      simp [Complex.ext_iff], arg_neg_one_sub_I, big]
  · rw [ccwAngle, e1, show Complex.I * (starRingEnd ℂ) (1 + Complex.I) = 1 + Complex.I by
      simp [Complex.ext_iff], arg_one_add_I]
    exact small _ (by positivity) (by linarith [Real.pi_pos])
  · rw [ccwAngle, show (-1 : ℂ) * (starRingEnd ℂ) Complex.I = Complex.I by simp, Complex.arg_I]
    exact small _ (by positivity) (by linarith [Real.pi_pos])
/-- **Step 3**: for `p₀ = (−2, −1)` and `p₁ = (0, 1)` (case (b), `G = {x ≤ −1, y ≥ 0}`) the algorithm returns
`q = (1/2, 1/2)`, whose point `(−1, 0)` is the corner of `G`. -/
theorem oracle2_step3 :
    (oracle2 (m := 2) ![-2, 0] ![-1, 1] (-1) 0 1).out = some ![1 / 2, 1 / 2] := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := example_angles
  have hL1 : edgeL1 (-1) 0 = -1 := by simp [edgeL1]
  have hL2 : edgeL2 (-1) 0 = Complex.I := by simp [edgeL2]
  have d0 : dir (-1) 0 1 ![-2, 0] ![-1, 1] 0 = toC (-2, -1) - corner (-1) 0 1 := rfl
  have d1 : dir (-1) 0 1 ![-2, 0] ![-1, 1] 1 = toC (0, 1) - corner (-1) 0 1 := rfl
  have nG0 : ¬ inGTest (-1) 0 1 (toC (![-2, 0] 0, ![-1, 1] 0)) := by
    simp [inGTest, cross, edgeL1, edgeL2, corner, toC]
  have nG1 : ¬ inGTest (-1) 0 1 (toC (![-2, 0] 1, ![-1, 1] 1)) := by
    simp [inGTest, cross, edgeL1, edgeL2, corner, toC]
  have hfin : List.finRange 2 = [0, 1] := by decide
  have hs : searchStep (-1) 0 1 ![-2, 0] ![-1, 1] (List.finRange 2) = ⟨none, 2, 2⟩ := by
    rw [hfin]
    simp only [searchStep, nG0, nG1, ite_false]
  have ha1 : argminStep (fun j => ccwAngle (edgeL1 (-1) 0) (dir (-1) 0 1 ![-2, 0] ![-1, 1] j))
      (List.finRange 2) = ⟨some 0, 2, 4⟩ := by
    have hle : Real.pi / 4 ≤ 5 * Real.pi / 4 := by linarith [Real.pi_pos]
    rw [hfin]
    simp only [argminStep, hL1, d0, d1, h0, h1, hle, ite_true]
  have ha2 : argminStep (fun k => ccwAngle (dir (-1) 0 1 ![-2, 0] ![-1, 1] k) (edgeL2 (-1) 0))
      (List.finRange 2) = ⟨some 1, 2, 4⟩ := by
    have hlt : ¬ (5 * Real.pi / 4 ≤ Real.pi / 4) := by linarith [Real.pi_pos]
    rw [hfin]
    simp only [argminStep, hL2, d0, d1, h2, h3, hlt, ite_false]
  have hc0 : cross (-1) (toC (-2, -1) - corner (-1) 0 1) = 1 := by
    simp [cross, toC, corner]
  have hc1 : cross (-1) (toC (0, 1) - corner (-1) 0 1) = -1 := by
    simp [cross, toC, corner]
  have hsum : Real.pi / 4 + Real.pi / 2 + Real.pi / 4 ≤ Real.pi := by linarith
  have hstep1 : ¬ ((0 : ℝ) ≤ -1 ∧ (0 : ℝ) ≤ 0) := by norm_num
  rw [oracle2]
  simp only [eq_false hstep1, ↓reduceIte]
  simp only [hs, ha1, ha2]
  rw [hL1, hL2, h4, d0, d1, h0, h3]
  simp only [eq_true hsum, ↓reduceIte]
  simp only [comboTwo, hL1, d0, d1, hc0, hc1]
  congr 1
  funext i
  fin_cases i <;> simp <;> norm_num

/-- **Fail**: `p₀ = (−2, −1)` alone gives `π/4 + π/2 + 5π/4 > π`. -/
theorem oracle2_fail : (oracle2 (m := 1) ![-2] ![-1] (-1) 0 1).out = none := by
  obtain ⟨h0, -, h2, -, h4⟩ := example_angles
  have hL1 : edgeL1 (-1) 0 = -1 := by simp [edgeL1]
  have hL2 : edgeL2 (-1) 0 = Complex.I := by simp [edgeL2]
  have d0 : dir (-1) 0 1 ![-2] ![-1] 0 = toC (-2, -1) - corner (-1) 0 1 := rfl
  have nG0 : ¬ inGTest (-1) 0 1 (toC (![-2] 0, ![-1] 0)) := by
    simp [inGTest, cross, edgeL1, edgeL2, corner, toC]
  have hfin : List.finRange 1 = [0] := by decide
  have hs : searchStep (-1) 0 1 ![-2] ![-1] (List.finRange 1) = ⟨none, 1, 1⟩ := by
    rw [hfin]
    simp only [searchStep, nG0, ite_false]
  have ha1 : argminStep (fun j => ccwAngle (edgeL1 (-1) 0) (dir (-1) 0 1 ![-2] ![-1] j))
      (List.finRange 1) = ⟨some 0, 1, 2⟩ := by
    rw [hfin]
    rfl
  have ha2 : argminStep (fun k => ccwAngle (dir (-1) 0 1 ![-2] ![-1] k) (edgeL2 (-1) 0))
      (List.finRange 1) = ⟨some 0, 1, 2⟩ := by
    rw [hfin]
    rfl
  have hgt : ¬ (Real.pi / 4 + Real.pi / 2 + 5 * Real.pi / 4 ≤ Real.pi) := by linarith [Real.pi_pos]
  have hstep1 : ¬ ((0 : ℝ) ≤ -1 ∧ (0 : ℝ) ≤ 0) := by norm_num
  rw [oracle2]
  simp only [eq_false hstep1, ↓reduceIte]
  simp only [hs, ha1, ha2]
  rw [hL1, hL2, h4, d0, h0, h2]
  simp only [eq_false hgt, ↓reduceIte]

end

end QCertBench.AGGWSDP
