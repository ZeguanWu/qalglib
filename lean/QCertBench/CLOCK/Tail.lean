import QCertBench.CLOCK.Closed

/-!
# CLOCK: the tail (A32)

HHL p. 11: "Following [5, 7], we make the assumption that `2π ≤ δ ≤ T/10`. Further using
`α − α³/6 ≤ sin α ≤ α` and ignoring phases we find" (A32).
* `sin_prod_ge`: with `x± = (δ ± π)/2T`, `sin x₊ sin x₋ ≥ (x₊ − x₊³/6)(x₋ − x₋³/6)
  ≥ x₊x₋(1 − (x₊² + x₋²)/6) ≥ (δ² − π²)(1 − (δ² + π²)/(3T²))/(4T²)`
  (Mathlib's `Real.sin_ge_sub_cube`; the middle term gives `12T²`, and HHL's `3T²` is looser).
* `tail`: `|α| = |cos(δ/2)| |cos(δ/2T)| · 2 sin(π/2T)/(√2 T sin x₊ sin x₋)` by `closedForm`, with
  `|cos| ≤ 1` and `sin(π/2T) ≤ π/2T`; this is at most `4π/(√2 D) ≤ 4π√2/D` with
  `D = (δ² − π²)(1 − (δ² + π²)/(3T²))`. Then `4π√2/D ≤ 8π/δ²` from `δ² − π² ≥ 3δ²/4` and
  `(δ² + π²)/(3T²) ≤ 1/240`, and the square.
-/

namespace QCertBench.CLOCK

noncomputable section

/-- The two sines of (A31) on HHL's range, by `α − α³/6 ≤ sin α`. -/
lemma sin_prod_ge (T δ : ℝ) (hT : 0 < T) (h1 : 2 * Real.pi ≤ δ) (h2 : δ ≤ T / 10) :
    (δ ^ 2 - Real.pi ^ 2) * (1 - (δ ^ 2 + Real.pi ^ 2) / (3 * T ^ 2)) / (4 * T ^ 2) ≤
      Real.sin ((δ + Real.pi) / (2 * T)) * Real.sin ((δ - Real.pi) / (2 * T)) := by
  have hπ := Real.pi_pos
  have hxx : (δ + Real.pi) / (2 * T) * ((δ - Real.pi) / (2 * T)) =
      (δ ^ 2 - Real.pi ^ 2) / (4 * T ^ 2) := by
    rw [div_mul_div_comm]
    congr 1 <;> ring
  have hsq : (((δ + Real.pi) / (2 * T)) ^ 2 + ((δ - Real.pi) / (2 * T)) ^ 2) / 6 =
      (δ ^ 2 + Real.pi ^ 2) / (12 * T ^ 2) := by
    field_simp
    ring
  set xp := (δ + Real.pi) / (2 * T) with hxp
  set xm := (δ - Real.pi) / (2 * T) with hxm
  have hxp0 : 0 ≤ xp := div_nonneg (by linarith) (by positivity)
  have hxm0 : 0 ≤ xm := div_nonneg (by linarith) (by positivity)
  have hxp1 : xp ≤ 1 := by rw [hxp, div_le_iff₀ (by positivity)]; linarith
  have hxm1 : xm ≤ 1 := by rw [hxm, div_le_iff₀ (by positivity)]; linarith
  have hap : 0 ≤ xp - xp ^ 3 / 6 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hxp0 hxp1 : xp ^ 2 ≤ 1) hxp0
    have : xp ^ 3 = xp * xp ^ 2 := by ring
    linarith
  have ham : 0 ≤ xm - xm ^ 3 / 6 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ hxm0 hxm1 : xm ^ 2 ≤ 1) hxm0
    have : xm ^ 3 = xm * xm ^ 2 := by ring
    linarith
  have hsp := Real.sin_ge_sub_cube hxp0
  have hsm := Real.sin_ge_sub_cube hxm0
  have hprod : (xp - xp ^ 3 / 6) * (xm - xm ^ 3 / 6) ≤ Real.sin xp * Real.sin xm :=
    mul_le_mul hsp hsm ham (hap.trans hsp)
  have hexp : (xp - xp ^ 3 / 6) * (xm - xm ^ 3 / 6) =
      xp * xm * (1 - (xp ^ 2 + xm ^ 2) / 6) + xp ^ 3 * xm ^ 3 / 36 := by ring
  have hcube : 0 ≤ xp ^ 3 * xm ^ 3 / 36 := by positivity
  have hr : (δ ^ 2 + Real.pi ^ 2) / (12 * T ^ 2) ≤ (δ ^ 2 + Real.pi ^ 2) / (3 * T ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [sq_nonneg T])
  have hxx0 : 0 ≤ xp * xm := mul_nonneg hxp0 hxm0
  calc (δ ^ 2 - Real.pi ^ 2) * (1 - (δ ^ 2 + Real.pi ^ 2) / (3 * T ^ 2)) / (4 * T ^ 2)
      = xp * xm * (1 - (δ ^ 2 + Real.pi ^ 2) / (3 * T ^ 2)) := by rw [hxx]; ring
    _ ≤ xp * xm * (1 - (xp ^ 2 + xm ^ 2) / 6) := by
        apply mul_le_mul_of_nonneg_left _ hxx0
        rw [hsq]
        linarith
    _ ≤ (xp - xp ^ 3 / 6) * (xm - xm ^ 3 / 6) := by rw [hexp]; linarith
    _ ≤ Real.sin xp * Real.sin xm := hprod

/-- **(A32)** on HHL's range `2π ≤ δ ≤ T/10`, and its square `|α|² ≤ 64π²/δ⁴`. -/
theorem tail : Tail := by
  intro T θ k h1 h2
  have hcf := closedForm T θ k
  generalize delta θ (k : ℕ) = δ at h1 h2 hcf ⊢
  have hT : 0 < T := k.pos
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hπ := Real.pi_pos
  have hδ0 : 0 < δ := by linarith
  -- the range
  have hπδ : Real.pi ^ 2 ≤ δ ^ 2 / 4 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ / 2 - Real.pi)
      (by linarith : (0 : ℝ) ≤ δ / 2 + Real.pi)]
  have hδT : δ ^ 2 ≤ T ^ 2 / 100 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ T / 10 - δ) (by linarith : (0 : ℝ) ≤ T / 10 + δ)]
  have hr240 : (δ ^ 2 + Real.pi ^ 2) / (3 * T ^ 2) ≤ 1 / 240 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hA : 3 / 4 * δ ^ 2 ≤ δ ^ 2 - Real.pi ^ 2 := by linarith
  have hδ2 : 0 < δ ^ 2 := pow_pos hδ0 2
  set D := (δ ^ 2 - Real.pi ^ 2) * (1 - (δ ^ 2 + Real.pi ^ 2) / (3 * T ^ 2)) with hD
  have hD0 : 0 < D := mul_pos (by linarith) (by linarith)
  -- the sines of (A31)
  have h2T : (0 : ℝ) < 2 * T := by positivity
  have hpi2T : 3 * (2 * T) < Real.pi * (2 * T) := mul_lt_mul_of_pos_right Real.pi_gt_three h2T
  have hsp : 0 < Real.sin ((δ + Real.pi) / (2 * T)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith) h2T) ?_
    rw [div_lt_iff₀ h2T]
    linarith
  have hsm : 0 < Real.sin ((δ - Real.pi) / (2 * T)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (by linarith) h2T) ?_
    rw [div_lt_iff₀ h2T]
    linarith
  have hsπ0 : 0 ≤ Real.sin (Real.pi / (2 * T)) := by
    refine (Real.sin_pos_of_pos_of_lt_pi (div_pos hπ h2T) ?_).le
    rw [div_lt_iff₀ h2T]
    nlinarith
  have hsπ : Real.sin (Real.pi / (2 * T)) ≤ Real.pi / (2 * T) := Real.sin_le (by positivity)
  have hprod := sin_prod_ge T δ hTr h1 h2
  -- |α| from the closed form
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  set sp := Real.sin ((δ + Real.pi) / (2 * T)) with hspdef
  set sm := Real.sin ((δ - Real.pi) / (2 * T)) with hsmdef
  set Y := 2 * Real.sin (Real.pi / (2 * T)) / (Real.sqrt 2 * T * (sp * sm)) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hnorm : ‖amp T θ k‖ = |Real.cos (δ / 2)| * |Real.cos (δ / (2 * T))| * Y := by
    rw [hcf hsp.ne' hsm.ne', norm_neg, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_real, Real.norm_eq_abs,
      show Real.cos (δ / 2) / (Real.sqrt 2 * T) *
          (2 * Real.cos (δ / (2 * T)) * Real.sin (Real.pi / (2 * T))) / (sp * sm) =
        Real.cos (δ / 2) * Real.cos (δ / (2 * T)) * Y by rw [hY]; ring,
      abs_mul, abs_mul, abs_of_nonneg hY0]
  have hcc : |Real.cos (δ / 2)| * |Real.cos (δ / (2 * T))| ≤ 1 := by
    have a1 := Real.abs_cos_le_one (δ / 2)
    have a2 := Real.abs_cos_le_one (δ / (2 * T))
    have a3 := abs_nonneg (Real.cos (δ / 2))
    have a4 := abs_nonneg (Real.cos (δ / (2 * T)))
    nlinarith
  have hαY : ‖amp T θ k‖ ≤ Y := by
    rw [hnorm]
    calc |Real.cos (δ / 2)| * |Real.cos (δ / (2 * T))| * Y ≤ 1 * Y :=
          mul_le_mul_of_nonneg_right hcc hY0
      _ = Y := one_mul Y
  have hYle : Y ≤ 2 * (Real.pi / (2 * T)) / (Real.sqrt 2 * T * (D / (4 * T ^ 2))) := by
    rw [hY]
    refine div_le_div₀ (by positivity) (by linarith) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  have hYval : 2 * (Real.pi / (2 * T)) / (Real.sqrt 2 * T * (D / (4 * T ^ 2))) =
      4 * Real.pi / (Real.sqrt 2 * D) := by
    field_simp
  have hfirst : 4 * Real.pi / (Real.sqrt 2 * D) ≤ 4 * Real.pi * Real.sqrt 2 / D := by
    rw [div_le_div_iff₀ (by positivity) hD0]
    have : 4 * Real.pi * Real.sqrt 2 * (Real.sqrt 2 * D) = 8 * Real.pi * D := by
      rw [show 4 * Real.pi * Real.sqrt 2 * (Real.sqrt 2 * D) =
        4 * Real.pi * (Real.sqrt 2 * Real.sqrt 2) * D by ring, hs2]
      ring
    rw [this]
    nlinarith
  have hA32 : ‖amp T θ k‖ ≤ 4 * Real.pi * Real.sqrt 2 / D :=
    hαY.trans (hYle.trans (hYval.le.trans hfirst))
  -- the second inequality of (A32)
  have hsqrt : Real.sqrt 2 < 1.42 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2D : 239 / 160 * δ ^ 2 ≤ 2 * D := by
    have hB : (239 : ℝ) / 240 ≤ 1 - (δ ^ 2 + Real.pi ^ 2) / (3 * T ^ 2) := by linarith
    have := mul_le_mul hA hB (by norm_num) (by linarith)
    rw [hD]
    linarith
  have hsecond : 4 * Real.pi * Real.sqrt 2 / D ≤ 8 * Real.pi / δ ^ 2 := by
    rw [div_le_div_iff₀ hD0 hδ2]
    have e1 := mul_le_mul_of_nonneg_left hsqrt.le (by positivity : (0 : ℝ) ≤ 4 * Real.pi * δ ^ 2)
    have e2 := mul_le_mul_of_nonneg_left h2D (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
    nlinarith
  refine ⟨hA32, hsecond, ?_⟩
  -- the square
  calc ‖amp T θ k‖ ^ 2 ≤ (8 * Real.pi / δ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hA32.trans hsecond) 2
    _ = 64 * Real.pi ^ 2 / δ ^ 4 := by ring

end

end QCertBench.CLOCK
