import QCertBench.CLOCK.Statement
import QCertBench.DFT.Basic

/-!
# CLOCK: sanity checks

* **`T ≥ 2` is needed** for (A1): `‖|Ψ₀⟩‖ = √2` for `T = 1` (`norm_clockState_one`).
* **The amplitude at one point.** For `T = 2`, `θ = 0`, `k = 0`: `α = 1` (`amp_two_zero_zero`).
* **CLOCK-1: the printed (A31) is false.** At that point the printed closed form (`printedA31`) is
  `−2` (`printedA31_two_zero`), so it is not the amplitude (`printedA31_false`). The frozen
  `ClosedForm` (whose right side is `closedRHS`, `closedForm_iff`) gives `1` there
  (`closedRHS_two_zero`).
* **HI9: `α` is periodic in `λt₀` with period `2πT`** (`amp_add_period`). So "`|α|² ≤ 64π²/δ²`
  whenever `|k − λ_j t₀/2π| ≥ 1`" is false: `T = 2`, `λ_j t₀ = 12π`, `k = 0` give `δ = 12π` and
  `|α|² = 1` (`printed_tail_false`). The corrected power `δ⁴` fails there too
  (`printed_tail_false_four`).
* **The reflection behind negative `δ`** (a remark, not a claim): `α(−θ, 0) = conj α(θ, 0)`
  (`amp_neg_zero`).
* **The hypotheses can hold.** `Normalized` and `Amplitude` hold for every `T ≥ 2` and every `T`.
  For `Tail` and `ClosedForm`: every `δ` is `delta θ k` for some `θ`, for each `k`
  (`delta_realize`); and for every `T ≥ 63` and every outcome `k`, `θ = 2π(k + 1)` gives `δ = 2π`,
  inside `2π ≤ δ ≤ T/10`, away from the poles (`tail_hyps`).
-/

namespace QCertBench.CLOCK

open Matrix

noncomputable section

/-- `amp` written out: `α = ∑_τ conj(F_T)_{τk} Ψ_θ(τ)`. -/
lemma amp_eq_sum (T : ℕ) (θ : ℝ) (k : Fin T) :
    amp T θ k = ∑ τ : Fin T, star (DFT.dft T τ k) * evolved T θ τ := by
  simp only [amp, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]

lemma clockAmp_one (τ : Fin 1) : clockAmp 1 τ = Real.sqrt 2 := by
  have h : Real.pi * (((τ : ℕ) : ℝ) + 1 / 2) / ((1 : ℕ) : ℝ) = Real.pi / 2 := by
    rw [Fin.val_eq_zero τ]; push_cast; ring
  rw [clockAmp, h, Real.sin_pi_div_two, mul_one, Nat.cast_one, div_one]

/-- (A1) is not a unit vector for `T = 1`. -/
theorem norm_clockState_one : ‖clockState 1‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [clockState, PiLp.toLp_apply, clockAmp_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma clockAmp_two (τ : Fin 2) : clockAmp 2 τ = Real.sqrt 2 / 2 := by
  have h1 : Real.sqrt (2 / ((2 : ℕ) : ℝ)) = 1 := by norm_num
  rw [clockAmp, h1, one_mul]
  have hτ : (τ : ℕ) = 0 ∨ (τ : ℕ) = 1 := by have := τ.isLt; omega
  rcases hτ with h | h
  · rw [h, show Real.pi * (((0 : ℕ) : ℝ) + 1 / 2) / ((2 : ℕ) : ℝ) = Real.pi / 4 by push_cast; ring,
      Real.sin_pi_div_four]
  · rw [h, show Real.pi * (((1 : ℕ) : ℝ) + 1 / 2) / ((2 : ℕ) : ℝ) = Real.pi - Real.pi / 4 by
      push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_four]

lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

/-- `α = 1` for `T = 2`, `θ = 0`, `k = 0`. -/
theorem amp_two_zero_zero : amp 2 0 0 = 1 := by
  rw [amp_eq_sum, Fin.sum_univ_two]
  simp only [evolved, clockAmp_two, DFT.dft_apply, zero_mul, zero_div, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul, Fin.val_zero, pow_zero, mul_one, DFT.star_scale]
  rw [DFT.scale, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [sqrt_two_ne_zero_complex]
  ring_nf

/-- The right side of the frozen `ClosedForm`, as a function of `T` and `δ`. -/
def closedRHS (T : ℕ) (δ : ℝ) : ℂ :=
  -(Complex.exp (Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ)) *
    ((Real.cos (δ / 2) / (Real.sqrt 2 * T) *
      (2 * Real.cos (δ / (2 * T)) * Real.sin (Real.pi / (2 * T))) /
      (Real.sin ((δ + Real.pi) / (2 * T)) * Real.sin ((δ - Real.pi) / (2 * T))) : ℝ) : ℂ))

theorem closedForm_iff :
    ClosedForm ↔ ∀ (T : ℕ) (θ : ℝ) (k : Fin T),
      Real.sin ((delta θ k + Real.pi) / (2 * T)) ≠ 0 →
      Real.sin ((delta θ k - Real.pi) / (2 * T)) ≠ 0 →
      amp T θ k = closedRHS T (delta θ k) :=
  Iff.rfl

/-- The printed (A31): `e^{i(δ/2)(1−1/T)} (√2 cos(δ/2)/T) · 2cos(δ/2T) sin(π/2T) /
(sin((δ+π)/2T) sin((δ−π)/2T))`. -/
def printedA31 (T : ℕ) (δ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((δ / 2 * (1 - 1 / (T : ℝ)) : ℝ) : ℂ)) *
    ((Real.sqrt 2 * Real.cos (δ / 2) / T *
      (2 * Real.cos (δ / (2 * T)) * Real.sin (Real.pi / (2 * T))) /
      (Real.sin ((δ + Real.pi) / (2 * T)) * Real.sin ((δ - Real.pi) / (2 * T))) : ℝ) : ℂ)

/-- The real factors of both closed forms at `T = 2`, `δ = 0`. -/
lemma trig_two_zero :
    Real.cos ((0 : ℝ) / 2) = 1 ∧ Real.cos ((0 : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 1 ∧
      Real.sin (Real.pi / (2 * ((2 : ℕ) : ℝ))) = Real.sqrt 2 / 2 ∧
      Real.sin ((0 + Real.pi) / (2 * ((2 : ℕ) : ℝ))) = Real.sqrt 2 / 2 ∧
      Real.sin ((0 - Real.pi) / (2 * ((2 : ℕ) : ℝ))) = -(Real.sqrt 2 / 2) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · rw [show Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by push_cast; ring, Real.sin_pi_div_four]
  · rw [show (0 + Real.pi) / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by push_cast; ring,
      Real.sin_pi_div_four]
  · rw [show (0 - Real.pi) / (2 * ((2 : ℕ) : ℝ)) = -(Real.pi / 4) by push_cast; ring, Real.sin_neg,
      Real.sin_pi_div_four]

lemma phase_two_zero :
    Complex.exp (Complex.I * (((0 : ℝ) / 2 * (1 - 1 / ((2 : ℕ) : ℝ)) : ℝ) : ℂ)) = 1 := by
  simp

lemma sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

/-- The printed (A31) is `−2` at `T = 2`, `δ = 0`. -/
theorem printedA31_two_zero : printedA31 2 0 = -2 := by
  obtain ⟨c1, c2, s1, s2, s3⟩ := trig_two_zero
  rw [printedA31, phase_two_zero, one_mul, c1, c2, s1, s2, s3]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have : Real.sqrt 2 * 1 / ((2 : ℕ) : ℝ) * (2 * 1 * (Real.sqrt 2 / 2)) /
      (Real.sqrt 2 / 2 * -(Real.sqrt 2 / 2)) = -2 := by
    push_cast
    field_simp
  rw [this]; push_cast; ring

/-- The frozen closed form gives `1 = α` at `T = 2`, `δ = 0`. -/
theorem closedRHS_two_zero : closedRHS 2 0 = 1 := by
  obtain ⟨c1, c2, s1, s2, s3⟩ := trig_two_zero
  rw [closedRHS, phase_two_zero, one_mul, c1, c2, s1, s2, s3]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have : 1 / (Real.sqrt 2 * ((2 : ℕ) : ℝ)) * (2 * 1 * (Real.sqrt 2 / 2)) /
      (Real.sqrt 2 / 2 * -(Real.sqrt 2 / 2)) = -1 := by
    push_cast
    field_simp
    nlinarith [sqrt_two_sq]
  rw [this]; push_cast; ring

/-- **CLOCK-1.** The printed (A31) is not the amplitude. -/
theorem printedA31_false :
    ¬ ∀ (T : ℕ) (θ : ℝ) (k : Fin T),
      Real.sin ((delta θ k + Real.pi) / (2 * T)) ≠ 0 →
      Real.sin ((delta θ k - Real.pi) / (2 * T)) ≠ 0 →
      amp T θ k = printedA31 T (delta θ k) := by
  intro h
  have hd : delta 0 ((0 : Fin 2) : ℕ) = 0 := by simp [delta]
  obtain ⟨-, -, -, s2, s3⟩ := trig_two_zero
  have hs : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
  have := h 2 0 0 (by rw [hd, s2]; exact hs.ne') (by rw [hd, s3]; exact (neg_neg_of_pos hs).ne)
  rw [amp_two_zero_zero, hd, printedA31_two_zero] at this
  norm_num at this

/-- **HI9.** `α` is periodic in `θ = λ_j t₀` with period `2πT`. -/
theorem amp_add_period (T : ℕ) (hT : T ≠ 0) (θ : ℝ) (m : ℤ) (k : Fin T) :
    amp T (θ + 2 * Real.pi * T * m) k = amp T θ k := by
  have hT' : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hT
  have he : evolved T (θ + 2 * Real.pi * T * m) = evolved T θ := by
    funext τ
    simp only [evolved]
    congr 1
    have : Complex.I * ((((θ + 2 * Real.pi * T * m) * (τ : ℝ) / T : ℝ)) : ℂ) =
        Complex.I * (((θ * (τ : ℝ) / T : ℝ)) : ℂ) +
          ((m * (τ : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [amp, he]

lemma amp_twelve_pi : amp 2 (12 * Real.pi) 0 = 1 := by
  have h := amp_add_period 2 (by norm_num) 0 3 0
  rw [show (0 : ℝ) + 2 * Real.pi * ((2 : ℕ) : ℝ) * ((3 : ℤ) : ℝ) = 12 * Real.pi by push_cast; ring]
    at h
  rw [h, amp_two_zero_zero]

lemma far_twelve_pi : 1 ≤ |(((0 : Fin 2) : ℕ) : ℝ) - 12 * Real.pi / (2 * Real.pi)| := by
  rw [show 12 * Real.pi / (2 * Real.pi) = 6 by field_simp; ring]
  norm_num

lemma delta_twelve_pi : delta (12 * Real.pi) ((0 : Fin 2) : ℕ) = 12 * Real.pi := by
  simp [delta]

/-- **HI9.** HHL's "`|α_{k|j}|² ≤ 64π²/δ²` whenever `|k − λ_j t₀/2π| ≥ 1`" (p. 11) is false:
`T = 2`, `λ_j t₀ = 12π`, `k = 0`. -/
theorem printed_tail_false :
    ¬ ∀ (T : ℕ) (θ : ℝ) (k : Fin T), 1 ≤ |(k : ℝ) - θ / (2 * Real.pi)| →
      ‖amp T θ k‖ ^ 2 ≤ 64 * Real.pi ^ 2 / delta θ k ^ 2 := by
  intro h
  have h1 := h 2 (12 * Real.pi) 0 far_twelve_pi
  rw [amp_twelve_pi, delta_twelve_pi, norm_one, one_pow,
    show 64 * Real.pi ^ 2 / (12 * Real.pi) ^ 2 = 4 / 9 by field_simp; ring] at h1
  norm_num at h1

/-- **HI9.** The corrected power does not help off HHL's range: `|α|² ≤ 64π²/δ⁴` fails at the same
point. -/
theorem printed_tail_false_four :
    ¬ ∀ (T : ℕ) (θ : ℝ) (k : Fin T), 1 ≤ |(k : ℝ) - θ / (2 * Real.pi)| →
      ‖amp T θ k‖ ^ 2 ≤ 64 * Real.pi ^ 2 / delta θ k ^ 4 := by
  intro h
  have h1 := h 2 (12 * Real.pi) 0 far_twelve_pi
  rw [amp_twelve_pi, delta_twelve_pi, norm_one, one_pow,
    show 64 * Real.pi ^ 2 / (12 * Real.pi) ^ 4 = 1 / (324 * Real.pi ^ 2) by field_simp; ring] at h1
  have hπ : 1 < 324 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [le_div_iff₀ (by positivity)] at h1
  linarith

/-- The reflection behind negative `δ` (a remark): `α(−θ, 0) = conj α(θ, 0)`. -/
theorem amp_neg_zero (T : ℕ) (hT : 0 < T) (θ : ℝ) :
    amp T (-θ) ⟨0, hT⟩ = star (amp T θ ⟨0, hT⟩) := by
  rw [amp_eq_sum, amp_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [DFT.dft_apply, mul_zero, pow_zero, mul_one, DFT.star_scale, star_mul', evolved,
    Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 3
  push_cast
  ring

/-- Every `δ` is `delta θ k` for some `θ`, for each outcome `k`. -/
theorem delta_realize (δ : ℝ) (k : ℕ) : delta (δ + 2 * Real.pi * k) k = δ := by
  simp [delta]

/-- For every `T ≥ 63` and every outcome `k`, `θ = 2π(k + 1)` satisfies the hypotheses of `Tail`
and `ClosedForm`. -/
theorem tail_hyps (T : ℕ) (hT : 63 ≤ T) (k : Fin T) :
    delta (2 * Real.pi * ((k : ℕ) + 1)) k = 2 * Real.pi ∧
      2 * Real.pi ≤ delta (2 * Real.pi * ((k : ℕ) + 1)) k ∧
      delta (2 * Real.pi * ((k : ℕ) + 1)) k ≤ T / 10 ∧
      Real.sin ((delta (2 * Real.pi * ((k : ℕ) + 1)) k + Real.pi) / (2 * T)) ≠ 0 ∧
      Real.sin ((delta (2 * Real.pi * ((k : ℕ) + 1)) k - Real.pi) / (2 * T)) ≠ 0 := by
  have hd : delta (2 * Real.pi * ((k : ℕ) + 1)) k = 2 * Real.pi := by
    simp only [delta]; ring
  have hT' : (63 : ℝ) ≤ T := by exact_mod_cast hT
  have hπ := Real.pi_pos
  have hπ' := Real.pi_lt_d2
  have hpos : (0 : ℝ) < 2 * T := by linarith
  refine ⟨hd, hd.ge, ?_, ?_, ?_⟩
  · rw [hd]; linarith
  · rw [hd]
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ hpos]; nlinarith
  · rw [hd]
    refine (Real.sin_pos_of_pos_of_lt_pi (by apply div_pos <;> linarith) ?_).ne'
    rw [div_lt_iff₀ hpos]; nlinarith

end

end QCertBench.CLOCK
