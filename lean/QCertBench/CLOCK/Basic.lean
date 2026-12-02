import QCertBench.CLOCK.Statement
import QCertBench.DFT.Basic

/-!
# CLOCK: the normalization of (A1) and the amplitude (A23)

* `sum_cos_odd`: `∑_{τ<T} cos((2τ + 1)π/T) = 0` for `T ≥ 2`, by telescoping
  `2 sin(π/T) cos((2τ + 1)π/T) = sin(2(τ + 1)π/T) − sin(2τπ/T)`.
* `normalized`: `‖|Ψ₀⟩‖² = (2/T) ∑_τ sin²(π(τ + ½)/T) = (2/T)(T/2 − ½ ∑_τ cos((2τ + 1)π/T)) = 1`.
* `amp_eq` (`amplitude`): `α = ∑_τ conj(F_T)_{τk} Ψ_θ(τ)` with
  `conj(F_T)_{τk} = (1/√T) e^{−2πiτk/T}` and `(1/√T) √(2/T) = √2/T`.
-/

namespace QCertBench.CLOCK

open Matrix

noncomputable section

/-- `∑_{τ<T} cos((2τ + 1)π/T) = 0` for `T ≥ 2`. -/
lemma sum_cos_odd (T : ℕ) (hT : 2 ≤ T) :
    ∑ τ ∈ Finset.range T, Real.cos ((2 * (τ : ℝ) + 1) * (Real.pi / T)) = 0 := by
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  set a := Real.pi / T with ha
  have hs : Real.sin a ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hTpos) ?_).ne'
    rw [div_lt_iff₀ hTpos]
    nlinarith [Real.pi_pos]
  set f : ℕ → ℝ := fun n => Real.sin (2 * (n : ℝ) * a) with hf
  have key : ∀ τ : ℕ, 2 * Real.sin a * Real.cos ((2 * (τ : ℝ) + 1) * a) = f (τ + 1) - f τ := by
    intro τ
    simp only [hf]
    push_cast
    rw [show 2 * ((τ : ℝ) + 1) * a = (2 * τ + 1) * a + a by ring,
      show 2 * (τ : ℝ) * a = (2 * τ + 1) * a - a by ring, Real.sin_add, Real.sin_sub]
    ring
  have hfT : f T = 0 := by
    simp only [hf]
    rw [show 2 * (T : ℝ) * a = 2 * Real.pi by rw [ha]; field_simp]
    exact Real.sin_two_pi
  have hf0 : f 0 = 0 := by simp [hf]
  have hsum : 2 * Real.sin a * ∑ τ ∈ Finset.range T, Real.cos ((2 * (τ : ℝ) + 1) * a) = 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun τ _ => key τ, Finset.sum_range_sub, hfT, hf0,
      sub_zero]
  exact (mul_eq_zero.1 hsum).resolve_left (mul_ne_zero two_ne_zero hs)

/-- **(A1) is a state** for `T ≥ 2`. -/
theorem normalized : Normalized := by
  intro T hT
  have hTpos : (0 : ℝ) < T := by
    have : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [clockState, PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, clockAmp,
    mul_pow, Real.sq_sqrt (div_nonneg zero_le_two hTpos.le)]
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun τ => Real.sin (Real.pi * ((τ : ℝ) + 1 / 2) / T) ^ 2)]
  simp_rw [Real.sin_sq_eq_half_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    Finset.sum_congr rfl fun (τ : ℕ) _ => (show Real.cos (2 * (Real.pi * ((τ : ℝ) + 1 / 2) / T)) =
      Real.cos ((2 * (τ : ℝ) + 1) * (Real.pi / T)) by congr 1; ring),
    sum_cos_odd T hT, Finset.sum_const, Finset.card_range, nsmul_eq_mul, zero_div, sub_zero]
  field_simp

/-- `conj(F_T)_{τk} = (1/√T) e^{−2πiτk/T}`. -/
lemma star_dft_apply (T : ℕ) (τ k : Fin T) :
    star (DFT.dft T τ k) =
      DFT.scale T * Complex.exp (-(Complex.I * ((2 * Real.pi * (τ : ℕ) * (k : ℕ) / T : ℝ) : ℂ))) := by
  rw [DFT.dft_apply, star_mul', DFT.star_scale, DFT.root, ← Complex.exp_nat_mul, Complex.star_def,
    ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_div₀, map_natCast, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  push_cast
  ring

/-- `(1/√T) √(2/T) = √2/T`. -/
lemma inv_sqrt_mul_sqrt_two_div (T : ℕ) (hT : 0 < T) :
    (Real.sqrt T)⁻¹ * Real.sqrt (2 / T) = Real.sqrt 2 / T := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) T,
    show (Real.sqrt T)⁻¹ * (Real.sqrt 2 / Real.sqrt T) = Real.sqrt 2 / Real.sqrt T ^ 2 by ring,
    Real.sq_sqrt hT'.le]

/-- **(A23).** -/
theorem amp_eq (T : ℕ) (θ : ℝ) (k : Fin T) :
    amp T θ k = ((Real.sqrt 2 / T : ℝ) : ℂ) *
      ∑ τ : Fin T, Complex.exp (Complex.I * (((τ : ℝ) * delta θ k / T : ℝ) : ℂ)) *
        ((Real.sin (Real.pi * ((τ : ℝ) + 1 / 2) / T) : ℝ) : ℂ) := by
  have hT : 0 < T := k.pos
  have hs : DFT.scale T * ((Real.sqrt (2 / T) : ℝ) : ℂ) = ((Real.sqrt 2 / T : ℝ) : ℂ) := by
    rw [DFT.scale, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_sqrt_mul_sqrt_two_div T hT]
  rw [Finset.mul_sum]
  simp only [amp, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have he : Complex.exp (-(Complex.I * ((2 * Real.pi * (τ : ℕ) * (k : ℕ) / T : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((θ * (τ : ℕ) / T : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((((τ : ℕ) : ℝ) * delta θ k / T : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [delta]
    push_cast
    ring
  rw [star_dft_apply, evolved, clockAmp, Complex.ofReal_mul, ← hs, ← he]
  ring

theorem amplitude : Amplitude :=
  amp_eq

end

end QCertBench.CLOCK
