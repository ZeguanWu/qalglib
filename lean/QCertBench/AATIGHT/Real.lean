import QCertBench.AATIGHT.Statement

/-!
# AATIGHT: the real inequality (`RealForm`)

With `N = 2k + 1` and `A = arcsin α`, under `N A ≤ π/2`:
* `cond_iff`: the printed `k ≤ π/(4A) − 1/2` is `N A ≤ π/2`;
* `aa03_bound`: AA03's chain `sin²(N A) ≥ sin²(N α) ≥ (N α − (N α)³/6)² ≥ N²α² − N⁴α⁴/3`, with
  the two unstated steps (AATIGHT-2): `N α ≤ N A ≤ π/2`, and `N α − (N α)³/6 ≥ 0` because
  `(N α)² ≤ π²/4 < 6`;
* `amp_bound`: CGJ Lemma 20's form, the square root of `aa03_bound`;
* `cor21_bound`: CGJ's proof of Corollary 21 with `7/4` in place of its `5/3` (AATIGHT-1):
  `1/√(1 − x) ≤ 1 + (7/4)x` for `x = (N A)²/3 ≤ π²/12`, Jordan's `N A ≤ (π/2) sin(N A)`, and
  `7π²/48 ≤ 3/2`.
-/

namespace QCertBench.AATIGHT

noncomputable section

/-- `π` between `3.1415` and `3.15`, as fractions. -/
lemma pi_bounds : (6283 : ℝ) / 2000 < Real.pi ∧ Real.pi < (63 : ℝ) / 20 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d2
  norm_num at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The printed condition `k ≤ π/(4 arcsin α) − 1/2` is CGJ's `(2k + 1) arcsin α ≤ π/2`. -/
theorem cond_iff {α : ℝ} (h0 : 0 < α) (k : ℕ) :
    (k : ℝ) ≤ Real.pi / (4 * Real.arcsin α) - 1 / 2 ↔
      (2 * (k : ℝ) + 1) * Real.arcsin α ≤ Real.pi / 2 := by
  have hA : 0 < Real.arcsin α := Real.arcsin_pos.mpr h0
  rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos (by norm_num) hA)]
  constructor <;> intro h <;> linarith

/-- `α ≤ arcsin α` on `[0, 1]`. -/
theorem le_arcsin_self {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : α ≤ Real.arcsin α := by
  have h := Real.sin_le (Real.arcsin_nonneg.mpr h0)
  rwa [Real.sin_arcsin (by linarith) h1] at h

/-- Under the condition, `0 ≤ N α ≤ N arcsin α ≤ π/2` and `(N α)² < 3`. -/
theorem small {α N : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hN : 0 ≤ N)
    (hc : N * Real.arcsin α ≤ Real.pi / 2) :
    0 ≤ N * α ∧ N * α ≤ N * Real.arcsin α ∧ (N * α) ^ 2 < 3 := by
  have hx0 : 0 ≤ N * α := mul_nonneg hN h0.le
  have hxA : N * α ≤ N * Real.arcsin α := mul_le_mul_of_nonneg_left (le_arcsin_self h0.le h1) hN
  have hx2 : (N * α) ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ hx0 (hxA.trans hc) 2
  have hπ := pi_bounds.2
  have hπ0 := Real.pi_pos
  refine ⟨hx0, hxA, ?_⟩
  nlinarith

/-- **AA03's chain** (the proof of Lemma 9 after Lemma 8), with `ε = α²`:
`(1 − N²α²/3) N²α² ≤ sin²(N arcsin α)`. -/
theorem aa03_bound {α N : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hN : 0 ≤ N)
    (hc : N * Real.arcsin α ≤ Real.pi / 2) :
    (1 - N ^ 2 / 3 * α ^ 2) * N ^ 2 * α ^ 2 ≤ Real.sin (N * Real.arcsin α) ^ 2 := by
  obtain ⟨hx0, hxA, hx3⟩ := small h0 h1 hN hc
  -- the monotonicity of `sin` on `[−π/2, π/2]`
  have hmono : Real.sin (N * α) ≤ Real.sin (N * Real.arcsin α) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hc hxA
  -- `sin x ≥ x − x³/6` for `x ≥ 0`
  have hcube := Real.sin_ge_sub_cube hx0
  -- the right side is nonnegative, so the inequality can be squared
  have hpos : 0 ≤ N * α - (N * α) ^ 3 / 6 := by
    have : N * α - (N * α) ^ 3 / 6 = (N * α) * (1 - (N * α) ^ 2 / 6) := by ring
    rw [this]
    exact mul_nonneg hx0 (by linarith)
  have hsq : (N * α - (N * α) ^ 3 / 6) ^ 2 ≤ Real.sin (N * Real.arcsin α) ^ 2 :=
    pow_le_pow_left₀ hpos (hcube.trans hmono) 2
  have hexp : (1 - N ^ 2 / 3 * α ^ 2) * N ^ 2 * α ^ 2 =
      (N * α - (N * α) ^ 3 / 6) ^ 2 - (N * α) ^ 6 / 36 := by ring
  rw [hexp]
  have : 0 ≤ (N * α) ^ 6 / 36 := by positivity
  linarith

/-- `0 ≤ sin(N arcsin α)` under the condition. -/
theorem sin_nonneg' {α N : ℝ} (h0 : 0 < α) (hN : 0 ≤ N)
    (hc : N * Real.arcsin α ≤ Real.pi / 2) : 0 ≤ Real.sin (N * Real.arcsin α) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hN (Real.arcsin_nonneg.mpr h0.le))
    (by linarith [Real.pi_pos])

/-- **CGJ Lemma 20's form**: `√(1 − N²α²/3) N α ≤ sin(N arcsin α)`. -/
theorem amp_bound {α N : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hN : 0 ≤ N)
    (hc : N * Real.arcsin α ≤ Real.pi / 2) :
    Real.sqrt (1 - N ^ 2 * α ^ 2 / 3) * N * α ≤ Real.sin (N * Real.arcsin α) := by
  obtain ⟨hx0, _, _⟩ := small h0 h1 hN hc
  have hb := aa03_bound h0 h1 hN hc
  have hs0 := sin_nonneg' h0 hN hc
  calc Real.sqrt (1 - N ^ 2 * α ^ 2 / 3) * N * α
      = Real.sqrt (1 - N ^ 2 * α ^ 2 / 3) * Real.sqrt ((N * α) ^ 2) := by
        rw [Real.sqrt_sq hx0]
        ring
    _ = Real.sqrt ((1 - N ^ 2 * α ^ 2 / 3) * (N * α) ^ 2) :=
        (Real.sqrt_mul' _ (sq_nonneg _)).symm
    _ ≤ Real.sqrt (Real.sin (N * Real.arcsin α) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have : (1 - N ^ 2 * α ^ 2 / 3) * (N * α) ^ 2 = (1 - N ^ 2 / 3 * α ^ 2) * N ^ 2 * α ^ 2 := by
          ring
        rw [this]
        exact hb
    _ = Real.sin (N * Real.arcsin α) := Real.sqrt_sq hs0

/-- The step of CGJ's proof, repaired (AATIGHT-1): `1 ≤ (1 − x)(1 + (7/4)x)²` on `[0, 0.83]`,
that is `1/√(1 − x) ≤ 1 + (7/4)x` there. CGJ print `5/3`, which fails above `(√85 − 1)/10`. -/
theorem step_seven_fourths {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 83 / 100) :
    1 ≤ (1 - x) * (1 + 7 / 4 * x) ^ 2 := by
  have h : 0 ≤ 40 - 7 * x - 49 * x ^ 2 := by nlinarith
  have hexp : (1 - x) * (1 + 7 / 4 * x) ^ 2 = 1 + x * (40 - 7 * x - 49 * x ^ 2) / 16 := by ring
  rw [hexp]
  have : 0 ≤ x * (40 - 7 * x - 49 * x ^ 2) / 16 := by positivity
  linarith

/-- `1 ≤ P` from `1 ≤ P²` and `0 ≤ P`. -/
theorem one_le_of_one_le_sq {P : ℝ} (h0 : 0 ≤ P) (h : 1 ≤ P ^ 2) : 1 ≤ P := by
  nlinarith

/-- **CGJ Corollary 21's inequality** for `N ≥ 1`:
`N/(sin(N arcsin α)/α) ≤ 1 + (3/2) sin²(N arcsin α)`. CGJ's route, with `7/4` for `5/3`. -/
theorem cor21_bound {α N : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) (hN : 1 ≤ N)
    (hc : N * Real.arcsin α ≤ Real.pi / 2) :
    N / (Real.sin (N * Real.arcsin α) / α) ≤ 1 + 3 / 2 * Real.sin (N * Real.arcsin α) ^ 2 := by
  have hN0 : 0 ≤ N := by linarith
  obtain ⟨hx0, hxA, hx3⟩ := small h0 h1 hN0 hc
  have hamp := amp_bound h0 h1 hN0 hc
  obtain ⟨hπ1, hπ2⟩ := pi_bounds
  have hπ0 := Real.pi_pos
  set A := Real.arcsin α with hAdef
  set s := Real.sin (N * A) with hsdef
  set r := Real.sqrt (1 - N ^ 2 * α ^ 2 / 3) with hrdef
  have hA0 : 0 < A := Real.arcsin_pos.mpr h0
  have hy0 : 0 ≤ N * A := mul_nonneg hN0 hA0.le
  -- `r² = 1 − N²α²/3 > 0`
  have hr2 : r ^ 2 = 1 - N ^ 2 * α ^ 2 / 3 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  -- `s > 0`
  have hs : 0 < s := lt_of_lt_of_le (mul_pos (mul_pos hr0 (by linarith)) h0) hamp
  -- Jordan's inequality: `N A ≤ (π/2) s`
  have hJ : N * A ≤ Real.pi / 2 * s := by
    have h := Real.mul_le_sin hy0 hc
    rw [div_mul_eq_mul_div, div_le_iff₀ hπ0] at h
    linarith
  -- `x = (N A)²/3`, with `x ≤ π²/12 < 0.83` and `x ≤ (π²/12) s²`
  set x := (N * A) ^ 2 / 3 with hxdef
  have hx0' : 0 ≤ x := by rw [hxdef]; positivity
  have hxu : x ≤ 83 / 100 := by
    have : (N * A) ^ 2 ≤ (Real.pi / 2) ^ 2 := pow_le_pow_left₀ hy0 hc 2
    nlinarith
  have hxs : x ≤ Real.pi ^ 2 / 12 * s ^ 2 := by
    have : (N * A) ^ 2 ≤ (Real.pi / 2 * s) ^ 2 := pow_le_pow_left₀ hy0 hJ 2
    nlinarith
  -- `1 + (7/4) x ≤ 1 + (3/2) s²`, as `7π²/48 ≤ 3/2`
  have hB : 1 + 7 / 4 * x ≤ 1 + 3 / 2 * s ^ 2 := by
    have : 7 / 4 * (Real.pi ^ 2 / 12) ≤ 3 / 2 := by nlinarith
    nlinarith [sq_nonneg s]
  -- `1 − x ≤ r²`, as `N α ≤ N A`
  have hrx : 1 - x ≤ r ^ 2 := by
    rw [hr2]
    have : (N * α) ^ 2 ≤ (N * A) ^ 2 := pow_le_pow_left₀ hx0 hxA 2
    nlinarith
  -- `P = r (1 + (3/2) s²) ≥ 1`, from `P² ≥ (1 − x)(1 + (7/4)x)² ≥ 1`
  have hP2 : 1 ≤ (r * (1 + 3 / 2 * s ^ 2)) ^ 2 := by
    have hsq : (1 + 7 / 4 * x) ^ 2 ≤ (1 + 3 / 2 * s ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB 2
    calc (1 : ℝ) ≤ (1 - x) * (1 + 7 / 4 * x) ^ 2 := step_seven_fourths hx0' hxu
      _ ≤ r ^ 2 * (1 + 3 / 2 * s ^ 2) ^ 2 :=
          mul_le_mul hrx hsq (by positivity) (by positivity)
      _ = (r * (1 + 3 / 2 * s ^ 2)) ^ 2 := by ring
  have hP0 : 0 ≤ r * (1 + 3 / 2 * s ^ 2) := mul_nonneg hr0.le (by positivity)
  have hP : 1 ≤ r * (1 + 3 / 2 * s ^ 2) := one_le_of_one_le_sq hP0 hP2
  -- `N α ≤ N α · P = (r N α)(1 + (3/2)s²) ≤ s (1 + (3/2)s²)`
  have hmain : N * α ≤ (1 + 3 / 2 * s ^ 2) * s := by
    have e1 : N * α ≤ N * α * (r * (1 + 3 / 2 * s ^ 2)) := le_mul_of_one_le_right hx0 hP
    have e2 : N * α * (r * (1 + 3 / 2 * s ^ 2)) = (r * N * α) * (1 + 3 / 2 * s ^ 2) := by ring
    have e3 : (r * N * α) * (1 + 3 / 2 * s ^ 2) ≤ s * (1 + 3 / 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right hamp (by positivity)
    linarith
  rw [div_div_eq_mul_div, div_le_iff₀ hs]
  exact hmain

/-- **`RealForm`.** -/
theorem realForm_proof : RealForm := by
  intro α h0 h1 k
  have hN0 : (0 : ℝ) ≤ 2 * (k : ℝ) + 1 := by positivity
  have hN1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  exact ⟨cond_iff h0 k, fun hc =>
    ⟨aa03_bound h0 h1 hN0 hc, amp_bound h0 h1 hN0 hc, cor21_bound h0 h1 hN1 hc⟩⟩

end

end QCertBench.AATIGHT
