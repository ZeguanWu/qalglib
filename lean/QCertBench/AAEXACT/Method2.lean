import QCertBench.AAEXACT.Method1
import QCertBench.PHASEREFL.Main

/-!
# AAEXACT: Method 2 (BHMT pp. 11–12)

* `eq11Certain_proof`: after `⌊m̃⌋` rounds the state is `s|Ψ₁⟩ + c|Ψ₀⟩` (Eq. (8), item `ROT2`);
  by Lemma 5 (item `PHASEREFL`) the `|Ψ₀⟩`-coefficient of `Q(𝒜, χ, ϕ, φ)` applied to it is
  `s e^{iφ}(1 − e^{iϕ})a − c((1 − e^{iϕ})a + e^{iϕ})`, the difference of the two sides of Eq. (11).
* `eq11Iff12_proof`: with `θ = θ_a`, `L = (2⌊m̃⌋ + 1)θ_a`, `E = e^{iϕ}` and `D = −cos 2θ + i cot(ϕ/2)`,
  `i cot(ϕ/2)(1 − E) = 1 + E`, so `2 cos θ ((11)'s left − right) = (1 − E)(e^{iφ} sin 2θ sin L −
  D cos L)`; Eq. (12) is the same equation divided by `sin L` and `D`.
* `eq12Range_proof`: `cot(ϕ/2) = √(sin²2θ/‖z‖² − cos²2θ)` gives `‖D‖ = sin 2θ/‖z‖`, and `e^{iφ}` is
  the phase of `zD/sin 2θ`.
* `eq12Lhs_proof`: `π/2 − 2θ < L < π/2`, so `cot L = tan(π/2 − L) < tan 2θ` for `θ < π/4`; for
  `θ > π/4`, `⌊m̃⌋ = 0`, `L = θ` and `cot θ ≤ −tan 2θ`.
* `method2_proof`: the left side of Eq. (12) is in the range, so the phases exist.
-/

namespace QCertBench.AAEXACT

open QCertBench.CIRCUIT QCertBench.Query QCertBench.AA QCertBench.PHASEREFL Matrix
open scoped InnerProductSpace

noncomputable section

variable {a : ℝ}

/-! ## The angle `L = (2⌊m̃⌋ + 1)θ_a` -/

lemma angleL_pos (h0 : 0 < a) : 0 < angleL a := by
  have := thetaA_pos h0
  rw [angleL]
  positivity

lemma angleL_lt (h0 : 0 < a) (hk : ∀ k : ℤ, mTilde a ≠ k) : angleL a < Real.pi / 2 := by
  have hθ := thetaA_pos h0
  have hlt := mFloor_lt h0 hk
  have key := two_mTilde_mul h0
  rw [angleL]
  nlinarith

lemma angleL_gt (h0 : 0 < a) : Real.pi / 2 - 2 * thetaA a < angleL a := by
  have hθ := thetaA_pos h0
  have hlt := lt_mFloor_add_one a
  have key := two_mTilde_mul h0
  rw [angleL]
  nlinarith

lemma sin_angleL_pos (h0 : 0 < a) (hk : ∀ k : ℤ, mTilde a ≠ k) : 0 < Real.sin (angleL a) :=
  Real.sin_pos_of_pos_of_lt_pi (angleL_pos h0) (by linarith [angleL_lt h0 hk, Real.pi_pos])

lemma cos_angleL_pos (h0 : 0 < a) (hk : ∀ k : ℤ, mTilde a ≠ k) : 0 < Real.cos (angleL a) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [angleL_pos h0, Real.pi_pos], angleL_lt h0 hk⟩

/-! ## `Eq12Lhs` -/

/-- **`Eq12Lhs`**. -/
theorem eq12Lhs_proof : Eq12Lhs := by
  intro a h0 h1 hk
  have hθ0 := thetaA_pos h0
  have hθ1 := thetaA_lt h0.le h1
  have hL0 := angleL_pos h0
  have hL1 := angleL_lt h0 hk
  have hcot : 0 < Real.cot (angleL a) := by
    rw [Real.cot_eq_cos_div_sin]
    exact div_pos (cos_angleL_pos h0 hk) (sin_angleL_pos h0 hk)
  refine ⟨hcot, ?_⟩
  rcases lt_trichotomy (thetaA a) (Real.pi / 4) with hlt | heq | hgt
  · right
    have hx1 : Real.pi / 2 - angleL a < 2 * thetaA a := by linarith [angleL_gt h0]
    have h2θ : 2 * thetaA a < Real.pi / 2 := by linarith
    have hcot' : Real.cot (angleL a) = Real.tan (Real.pi / 2 - angleL a) := by
      rw [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
        Real.cos_pi_div_two_sub]
    have htan : Real.tan (Real.pi / 2 - angleL a) < Real.tan (2 * thetaA a) :=
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) h2θ hx1
    rw [hcot', abs_of_pos (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) h2θ)]
    exact htan.le
  · exact Or.inl heq
  · right
    have hm : mTilde a < 1 := by
      rw [mTilde, sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hk0 : mFloor a = 0 := Nat.floor_eq_zero.2 hm
    have hL : angleL a = thetaA a := by
      rw [angleL, hk0]
      simp
    have hs : 0 < Real.sin (thetaA a) :=
      Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_pos])
    have hc : 0 < Real.cos (thetaA a) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
    have hc2 : Real.cos (2 * thetaA a) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (2 * thetaA a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have htan : Real.tan (2 * thetaA a) < 0 := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_neg_of_pos_of_neg hs2 hc2
    have hkey : -Real.tan (2 * thetaA a) =
        2 * Real.sin (thetaA a) * Real.cos (thetaA a) / -Real.cos (2 * thetaA a) := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, div_neg]
    rw [hL, abs_of_neg htan, hkey, Real.cot_eq_cos_div_sin,
      div_le_div_iff₀ hs (neg_pos.2 hc2), Real.cos_two_mul]
    have h3 : (Real.sin (thetaA a) ^ 2 + Real.cos (thetaA a) ^ 2) * Real.cos (thetaA a) =
        Real.cos (thetaA a) := by
      rw [Real.sin_sq_add_cos_sq, one_mul]
    nlinarith [h3, hc]

/-! ## `Eq12Range` -/

/-- **`Eq12Range`**. -/
theorem eq12Range_proof : Eq12Range := by
  intro θ h0 h1 z hz hb
  have hs2 : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hrad : Real.cos (2 * θ) ^ 2 ≤ Real.sin (2 * θ) ^ 2 / ‖z‖ ^ 2 := by
    rcases hb with h | h
    · have : Real.cos (2 * θ) = 0 := by
        rw [h, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      rw [this, zero_pow two_ne_zero]
      positivity
    · rw [le_div_iff₀ (by positivity)]
      rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hs2] at h
      rcases eq_or_ne (Real.cos (2 * θ)) 0 with hc | hc
      · rw [hc, zero_pow two_ne_zero, zero_mul]
        positivity
      · have hca : 0 < |Real.cos (2 * θ)| := abs_pos.2 hc
        rw [le_div_iff₀ hca] at h
        have h2 := pow_le_pow_left₀ (by positivity) h 2
        rw [mul_pow, sq_abs] at h2
        linarith
  set c : ℝ := Real.sqrt (Real.sin (2 * θ) ^ 2 / ‖z‖ ^ 2 - Real.cos (2 * θ) ^ 2) with hcdef
  have hcsq : c ^ 2 = Real.sin (2 * θ) ^ 2 / ‖z‖ ^ 2 - Real.cos (2 * θ) ^ 2 :=
    Real.sq_sqrt (by linarith)
  have hat0 := Real.neg_pi_div_two_lt_arctan c
  have hat1 := Real.arctan_lt_pi_div_two c
  have hcot : Real.cot ((Real.pi - 2 * Real.arctan c) / 2) = c := by
    rw [show (Real.pi - 2 * Real.arctan c) / 2 = Real.pi / 2 - Real.arctan c by ring,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  set D : ℂ := -(Real.cos (2 * θ) : ℂ) + Complex.I * (c : ℂ) with hDdef
  have hDre : D.re = -Real.cos (2 * θ) := by
    rw [hDdef]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    ring
  have hDim : D.im = c := by
    rw [hDdef]
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    ring
  have hDsq : ‖D‖ ^ 2 = (Real.sin (2 * θ) / ‖z‖) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hDre, hDim, div_pow]
    linear_combination hcsq
  have hDn : ‖D‖ = Real.sin (2 * θ) / ‖z‖ := by
    rw [← Real.sqrt_sq (norm_nonneg D), hDsq, Real.sqrt_sq (by positivity)]
  have hD : D ≠ 0 := by
    intro h
    rw [h, norm_zero] at hDn
    have : 0 < Real.sin (2 * θ) / ‖z‖ := by positivity
    linarith
  set w : ℂ := z * D / (Real.sin (2 * θ) : ℂ) with hwdef
  have hw : ‖w‖ = 1 := by
    rw [hwdef, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs2.le, hDn]
    field_simp
  have hwarg : expI (Complex.arg w) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h
    exact h
  have harg0 := Complex.neg_pi_lt_arg w
  have harg1 := Complex.arg_le_pi w
  set φ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi with hφdef
  have hexp : expI φ = w := by
    rw [hφdef]
    split_ifs
    · exact hwarg
    · rw [expI_add, hwarg]
      have h2 : expI (2 * Real.pi) = 1 := by
        rw [expI]
        push_cast
        exact Complex.exp_two_pi_mul_I
      rw [h2, mul_one]
  refine ⟨Real.pi - 2 * Real.arctan c, φ, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [hφdef]
    split_ifs with h
    · exact h
    · linarith
  · rw [hφdef]
    split_ifs with h
    · linarith [Real.pi_pos]
    · linarith
  · rw [rhs12, hcot, hexp]
    show z * D / (Real.sin (2 * θ) : ℂ) * (Real.sin (2 * θ) : ℂ) * D⁻¹ = z
    have hs2' : (Real.sin (2 * θ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs2.ne'
    field_simp

/-! ## `Eq11Iff12` -/

/-- `i cot(ϕ/2)(1 − e^{iϕ}) = 1 + e^{iϕ}` for `0 < ϕ < 2π`. -/
lemma I_cot_mul {φ₀ : ℝ} (h0 : 0 < φ₀) (h1 : φ₀ < 2 * Real.pi) :
    Complex.I * (Real.cot (φ₀ / 2) : ℂ) * (1 - expI φ₀) = 1 + expI φ₀ := by
  obtain ⟨h, rfl⟩ : ∃ h, φ₀ = 2 * h := ⟨φ₀ / 2, by ring⟩
  have hs : Real.sin h ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  have hE : expI (2 * h) = (Real.cos (2 * h) : ℂ) + (Real.sin (2 * h) : ℂ) * Complex.I := by
    rw [expI, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hE, show 2 * h / 2 = h by ring, Real.cot_eq_cos_div_sin]
  have hpy := Real.sin_sq_add_cos_sq h
  have hr1 : Real.cos h / Real.sin h * Real.sin (2 * h) = 1 + Real.cos (2 * h) := by
    rw [div_mul_eq_mul_div, div_eq_iff hs, Real.sin_two_mul, Real.cos_two_mul]
    ring
  have hr2 : Real.cos h / Real.sin h * (1 - Real.cos (2 * h)) = Real.sin (2 * h) := by
    rw [div_mul_eq_mul_div, div_eq_iff hs, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-2 * Real.cos h) * hpy
  have hr1' : ((Real.cos h / Real.sin h : ℝ) : ℂ) * (Real.sin (2 * h) : ℂ) =
      1 + (Real.cos (2 * h) : ℂ) := by
    rw [← Complex.ofReal_mul, hr1, Complex.ofReal_add, Complex.ofReal_one]
  have hr2' : ((Real.cos h / Real.sin h : ℝ) : ℂ) * (1 - (Real.cos (2 * h) : ℂ)) =
      (Real.sin (2 * h) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, hr2]
  linear_combination Complex.I * hr2' + hr1' -
    (((Real.cos h / Real.sin h : ℝ) : ℂ) * (Real.sin (2 * h) : ℂ)) * Complex.I_sq

/-- **`Eq11Iff12`**. -/
theorem eq11Iff12_proof : Eq11Iff12 := by
  intro a h0 h1 hk
  have hθ0 := thetaA_pos h0
  have hθ1 := thetaA_lt h0.le h1
  have hsθ : Real.sin (thetaA a) = Real.sqrt a := sin_thetaA h1.le
  have hcθ : Real.cos (thetaA a) = Real.sqrt (1 - a) := cos_thetaA h0.le
  have hcθp : 0 < Real.cos (thetaA a) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ1⟩
  have hsL := sin_angleL_pos h0 hk
  have hcL := cos_angleL_pos h0 hk
  have ha : (a : ℂ) = (Real.sin (thetaA a) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, sin_sq_thetaA h0.le h1.le]
  have hq : ((1 / Real.sqrt (1 - a) : ℝ) : ℂ) * (Real.cos (thetaA a) : ℂ) = 1 := by
    rw [hcθ, ← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by rw [← hcθ]; exact hcθp.ne'),
      Complex.ofReal_one]
  constructor
  · intro φ₀ φ h11 hE
    rw [Eq11, hE] at h11
    have h' : ((1 / Real.sqrt (1 - a) : ℝ) : ℂ) * (Real.cos (angleL a) : ℂ) = 0 := by
      linear_combination -h11
    rw [← Complex.ofReal_mul, Complex.ofReal_eq_zero, mul_eq_zero] at h'
    rcases h' with h' | h'
    · rw [one_div, inv_eq_zero, ← hcθ] at h'
      exact hcθp.ne' h'
    · exact hcL.ne' h'
  · intro φ₀ φ hφ0 hφ1
    have hI := I_cot_mul hφ0 hφ1
    have hE1 : 1 - expI φ₀ ≠ 0 := by
      intro h
      have h2 : expI φ₀ = 1 := by linear_combination -h
      rw [h, mul_zero, h2] at hI
      norm_num at hI
    -- `Z' = e^{iφ} sin 2θ sin L − D cos L`
    set D : ℂ := -(Real.cos (2 * thetaA a) : ℂ) + Complex.I * (Real.cot (φ₀ / 2) : ℂ) with hDdef
    have hc2 : Real.cos (2 * thetaA a) = 1 - 2 * Real.sin (thetaA a) ^ 2 := by
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    have hkey : (expI φ * (1 - expI φ₀) * (Real.sqrt a : ℂ) * (Real.sin (angleL a) : ℂ) -
        ((1 - expI φ₀) * (a : ℂ) + expI φ₀) * ((1 / Real.sqrt (1 - a) : ℝ) : ℂ) *
          (Real.cos (angleL a) : ℂ)) * (2 * (Real.cos (thetaA a) : ℂ)) =
        (1 - expI φ₀) * (expI φ * (Real.sin (2 * thetaA a) : ℂ) * (Real.sin (angleL a) : ℂ) -
          D * (Real.cos (angleL a) : ℂ)) := by
      rw [hDdef, ← hsθ, ha, hc2, Real.sin_two_mul]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
      linear_combination
        (-2 * ((1 - expI φ₀) * (Real.sin (thetaA a) : ℂ) ^ 2 + expI φ₀) *
          (Real.cos (angleL a) : ℂ)) * hq + (Real.cos (angleL a) : ℂ) * hI
    have hS : (Real.sin (angleL a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hsL.ne'
    have hC : (Real.cos (angleL a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcL.ne'
    have hc2θ : (Real.cos (thetaA a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcθp.ne'
    have h11iff : Eq11 a φ₀ φ ↔
        expI φ * (Real.sin (2 * thetaA a) : ℂ) * (Real.sin (angleL a) : ℂ) =
          D * (Real.cos (angleL a) : ℂ) := by
      rw [Eq11, ← sub_eq_zero, ← sub_eq_zero (a := expI φ * _ * _)]
      constructor
      · intro h
        rw [h, zero_mul] at hkey
        exact (mul_eq_zero.1 hkey.symm).resolve_left hE1
      · intro h
        rw [h, mul_zero] at hkey
        exact (mul_eq_zero.1 hkey).resolve_right (mul_ne_zero two_ne_zero hc2θ)
    rw [h11iff, Eq12, rhs12, Real.cot_eq_cos_div_sin, Complex.ofReal_div, ← hDdef]
    have hs2 : (Real.sin (2 * thetaA a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [Real.pi_pos])).ne'
    have he : expI φ ≠ 0 := Complex.exp_ne_zero _
    rcases eq_or_ne D 0 with hD | hD
    · rw [hD, _root_.inv_zero, mul_zero, zero_mul, div_eq_zero_iff]
      constructor
      · intro h
        exact absurd h (mul_ne_zero (mul_ne_zero he hs2) hS)
      · rintro (h | h)
        · exact absurd h hC
        · exact absurd h hS
    · have hr : expI φ * (Real.sin (2 * thetaA a) : ℂ) * D⁻¹ =
          expI φ * (Real.sin (2 * thetaA a) : ℂ) * (Real.sin (angleL a) : ℂ) / D /
            (Real.sin (angleL a) : ℂ) := by
        field_simp
      rw [hr, div_left_inj' hS, eq_div_iff hD]
      constructor
      · intro h
        linear_combination -h
      · intro h
        linear_combination -h

/-! ## `Eq11Certain` -/

/-- **`Eq11Certain`**. -/
theorem eq11Certain_proof : Eq11Certain := by
  intro n U χ a hU hA h0 h1 φ₀ φ h11
  have hψ := norm_act_ket_zero hU
  have hsucc : ROT2.succProb (goodSub χ) (act U (ket 0)) = a :=
    (goodProb_eq_succProb _ _).symm.trans hA
  have h8 := ROT2.eq8_proof ℂ (State n) (goodSub χ) (act U (ket 0)) hψ (by rw [hsucc]; exact h0)
    (by rw [hsucc]; exact h1) (thetaA a) (by rw [hsucc]; exact sin_sq_thetaA h0.le h1.le)
    (thetaA_pos h0).le thetaA_le (mFloor a)
  have l5 := lemma5Qubits_proof n U χ hU (by rw [hsucc]; exact h0) (by rw [hsucc]; exact h1) φ₀ φ
  rw [hsucc] at h8 l5
  set g := ROT2.good (goodSub χ) (act U (ket 0)) with hg
  set b := ROT2.bad (goodSub χ) (act U (ket 0)) with hb
  set s : ℂ := ((Real.sin (angleL a) / Real.sqrt a : ℝ) : ℂ) with hs
  set c : ℂ := ((Real.cos (angleL a) / Real.sqrt (1 - a) : ℝ) : ℂ) with hc
  have hstate : (aaProgram n (mFloor a)).run (boxes U χ) (ket 0) = s • g + c • b := by
    rw [run_aaProgram hU, h8]
    rfl
  have hreal : Real.sin (angleL a) / Real.sqrt a * a = Real.sqrt a * Real.sin (angleL a) := by
    rw [div_mul_eq_mul_div, div_eq_iff (Real.sqrt_pos.2 h0).ne', mul_comm (Real.sqrt a),
      mul_assoc, Real.mul_self_sqrt h0.le]
  have hs' : s * (expI φ * (1 - expI φ₀) * (a : ℂ)) =
      expI φ * (1 - expI φ₀) * (Real.sqrt a : ℂ) * (Real.sin (angleL a) : ℂ) := by
    calc s * (expI φ * (1 - expI φ₀) * (a : ℂ)) =
        expI φ * (1 - expI φ₀) * ((Real.sin (angleL a) / Real.sqrt a * a : ℝ) : ℂ) := by
          rw [hs, Complex.ofReal_mul]
          ring
      _ = _ := by
          rw [hreal, Complex.ofReal_mul]
          ring
  have hc' : c * ((1 - expI φ₀) * (a : ℂ) + expI φ₀) =
      ((1 - expI φ₀) * (a : ℂ) + expI φ₀) * ((1 / Real.sqrt (1 - a) : ℝ) : ℂ) *
        (Real.cos (angleL a) : ℂ) := by
    rw [hc, div_eq_mul_one_div (Real.cos (angleL a)), Complex.ofReal_mul]
    ring
  have hb0 : s * (expI φ * (1 - expI φ₀) * (a : ℂ)) -
      c * ((1 - expI φ₀) * (a : ℂ) + expI φ₀) = 0 := by
    rw [hs', hc', sub_eq_zero]
    exact h11
  set γ : ℂ := s * (expI φ * ((1 - expI φ₀) * (a : ℂ) - 1)) +
    c * ((1 - expI φ₀) * (1 - (a : ℂ))) with hγ
  have hfin : act (genQ U χ φ₀ φ) ((aaProgram n (mFloor a)).run (boxes U χ) (ket 0)) = γ • g := by
    rw [hstate, map_add, map_smul, map_smul, l5.1, l5.2]
    calc _ = γ • g + (s * (expI φ * (1 - expI φ₀) * (a : ℂ)) -
          c * ((1 - expI φ₀) * (a : ℂ) + expI φ₀)) • b := by
            rw [hγ]
            module
      _ = γ • g := by rw [hb0, zero_smul, add_zero]
  have hmem : γ • g ∈ goodSub χ := Submodule.smul_mem _ _ (ROT2.good_mem _ _)
  have hnorm : ‖act (genQ U χ φ₀ φ) ((aaProgram n (mFloor a)).run (boxes U χ) (ket 0))‖ = 1 := by
    rw [norm_act_unitary (genQ_mem hU χ φ₀ φ), Program.run_eq, eval_aaProgram, act_mul_apply,
      norm_act_unitary (pow_mem (AAUNK.iterProg_mem_unitaryGroup hU χ) _), hψ]
  refine ⟨?_, ?_⟩
  · rw [hfin, inner_smul_right,
      Submodule.inner_left_of_mem_orthogonal (ROT2.good_mem _ _) (ROT2.bad_mem _ _), mul_zero]
  · rw [goodProb_eq_succProb]
    show ‖(goodSub χ).starProjection _‖ ^ 2 = 1
    rw [hfin, Submodule.starProjection_eq_self_iff.mpr hmem, ← hfin, hnorm, one_pow]

/-! ## `Method2` -/

/-- **`Method2`**. -/
theorem method2_proof : Method2 := by
  intro n a h0 h1 hk
  refine ⟨mFloor_add_one h0 hk, ?_⟩
  obtain ⟨hpos, hbound⟩ := eq12Lhs_proof a h0 h1 hk
  have hz : ((Real.cot (angleL a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  obtain ⟨φ₀, φ, hφ0, hφ1, hφ2, hφ3, hrhs⟩ :=
    eq12Range_proof (thetaA a) (thetaA_pos h0) (thetaA_lt h0.le h1) _ hz (by
      rcases hbound with h | h
      · exact Or.inl h
      · right
        rwa [Complex.norm_real, Real.norm_of_nonneg hpos.le])
  have h12 : Eq12 a φ₀ φ := hrhs.symm
  have h11 : Eq11 a φ₀ φ := ((eq11Iff12_proof a h0 h1 hk).2 φ₀ φ hφ0 hφ1).2 h12
  exact ⟨φ₀, φ, hφ0, hφ1, hφ2, hφ3, h11, h12,
    fun U χ hU hA => (eq11Certain_proof n U χ a hU hA h0 h1 φ₀ φ h11).2⟩

end

end QCertBench.AAEXACT
