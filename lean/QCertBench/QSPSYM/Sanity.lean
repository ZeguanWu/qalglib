import QCertBench.QSPSYM.Statement

/-!
# QSPSYM: sanity checks for the statement

Everything here is proved; nothing here is part of the statement, and the proof does not use it.

1. **Definitions.** `W_z(x) = diag(x + i√(1−x²), x − i√(1−x²))` (`Wz_eq`), `W_z^*` is its
   conjugate `e^{−i arccos(x) Z}` (`WzConj_eq`), `e^{iφX} = cos φ I + i sin φ X` (`xRot_eq`),
   `H² = I` (`hadamard_mul_self`); the symmetric predicate on three phases (`isSymmetric_three`).
2. **`d = 0`, `F` constant** (`thm15_const`): for `F = c ≠ 0` with `|c| ≤ 1`, the hypotheses of
   Theorem 15 and Theorem 16 hold (`hyps_const`), and `φ₀ = arccos c`, `G = √(1 − c²)`, `Q = 0`
   satisfy (B2).
3. **`d = 2`, `F = 2x² − 1`** (`thm15_T2`): the hypotheses hold (`hyps_T2`), and the symmetric
   phases `(0, 0, 0)` with `G = 0`, `Q = 2x` satisfy (B2).
4. **All hypotheses for every degree** (`hyps_pow`): `F = x^d` satisfies those of Theorem 15, and
   of Theorem 16 for even `d`.
5. **(B7) fails at `d = 0`** (`b7_fails_d0`): with `φ₀ = 0` the left side of (B4) is `I`, while the
   right side of (B7) with the shift `π/4` is `e^{−iπ/4 X} ≠ I`. This is why `EqB7` and `EqB9` are
   stated for `d ≥ 2` (reading R8).
-/

namespace QCertBench.QSPSYM.Sanity

open Polynomial Complex Set QCertBench.QSPCHAR QCertBench.QSPSYM

noncomputable section

/-! ## 1. Definitions -/

theorem exp_arccos {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    exp ((Real.arccos x : ℂ) * I) = (x : ℂ) + I * (√(1 - x ^ 2) : ℝ) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arccos hx.1 hx.2,
    Real.sin_arccos]
  ring

theorem exp_neg_arccos {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    exp (-((Real.arccos x : ℂ) * I)) = (x : ℂ) - I * (√(1 - x ^ 2) : ℝ) := by
  rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_arccos hx.1 hx.2, Real.sin_arccos]
  push_cast
  ring

theorem Wz_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Wz x = !![(x : ℂ) + I * (√(1 - x ^ 2) : ℝ), 0; 0, (x : ℂ) - I * (√(1 - x ^ 2) : ℝ)] := by
  rw [Wz, exp_arccos hx, exp_neg_arccos hx]

theorem WzConj_eq (x : ℝ) :
    WzConj x = !![exp (-((Real.arccos x : ℂ) * I)), 0; 0, exp ((Real.arccos x : ℂ) * I)] := by
  have h1 : (starRingEnd ℂ) (exp ((Real.arccos x : ℂ) * I)) = exp (-((Real.arccos x : ℂ) * I)) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  have h2 : (starRingEnd ℂ) (exp (-((Real.arccos x : ℂ) * I))) = exp ((Real.arccos x : ℂ) * I) := by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [WzConj, Wz, h1, h2]

/-- `σ_x`. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem xRot_eq (φ : ℝ) : xRot φ = (Real.cos φ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (I * (Real.sin φ : ℂ)) • σx := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xRot, σx]

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  have h : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    linear_combination 2 * h

theorem isSymmetric_three (a b : ℝ) : IsSymmetric (![a, b, a] : Fin 3 → ℝ) := by
  intro j
  fin_cases j <;> rfl

/-! ## 2. `d = 0`: `F` constant -/

theorem hyps_const {c : ℝ} (hc : c ≠ 0) (hc1 : |c| ≤ 1) :
    (C c).degree = (0 : ℕ) ∧ HasParity (C c) ((0 : ℕ) : ℤ) ∧ IsEvenPoly (C c) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(C c).eval x| ≤ 1 := by
  have hev : IsEvenPoly (C c) := by
    intro n hn
    rw [coeff_C]
    rcases hn with ⟨k, rfl⟩
    simp
  refine ⟨by simp [degree_C hc], Or.inl ⟨by simp, hev⟩, hev, fun x _ => by simpa using hc1⟩

theorem thm15_const {c : ℝ} (hc1 : |c| ≤ 1) :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      qspProd (fun _ : Fin 1 => Real.arccos c) x = symMat (C c) (C (√(1 - c ^ 2))) 0 x := by
  intro x _
  have hc : c ∈ Icc (-1 : ℝ) 1 := abs_le.1 hc1
  have h1 := exp_arccos hc
  have h2 := exp_neg_arccos hc
  simp only [qspProd, List.ofFn_zero, List.prod_nil, mul_one, phase]
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMat]

/-! ## 3. `d = 2`: `F = 2x² − 1` -/

theorem hyps_T2 :
    (2 * X ^ 2 - 1 : ℝ[X]).degree = (2 : ℕ) ∧ HasParity (2 * X ^ 2 - 1 : ℝ[X]) ((2 : ℕ) : ℤ) ∧
      IsEvenPoly (2 * X ^ 2 - 1 : ℝ[X]) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(2 * X ^ 2 - 1 : ℝ[X]).eval x| ≤ 1 := by
  have hev : IsEvenPoly (2 * X ^ 2 - 1 : ℝ[X]) := by
    intro n hn
    have h0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
    have h2 : n ≠ 2 := by rintro rfl; exact absurd hn (by decide)
    simp [coeff_X, coeff_one, h0, h2, coeff_C_mul, coeff_X_pow]
  have hdeg : (2 * X ^ 2 - 1 : ℝ[X]).degree = (2 : ℕ) := by
    compute_degree!
  refine ⟨hdeg, Or.inl ⟨by decide, hev⟩, hev, fun x hx => ?_⟩
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  rw [abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

theorem thm15_T2 :
    ∀ x ∈ Icc (-1 : ℝ) 1,
      qspProd (![0, 0, 0] : Fin 3 → ℝ) x = symMat (2 * X ^ 2 - 1) 0 (2 * X) x := by
  intro x hx
  have hs : ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    push_cast
    ring
  simp only [qspProd, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, W, symMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination (((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq - hs

/-! ## 4. All hypotheses for every degree -/

theorem hyps_pow (d : ℕ) :
    (X ^ d : ℝ[X]).degree = d ∧ HasParity (X ^ d : ℝ[X]) d ∧
      (Even d → IsEvenPoly (X ^ d : ℝ[X])) ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, |(X ^ d : ℝ[X]).eval x| ≤ 1 := by
  have hcoef : ∀ n, (X ^ d : ℝ[X]).coeff n ≠ 0 → n = d := by
    intro n hn; rw [coeff_X_pow] at hn; by_contra h; simp [h] at hn
  refine ⟨degree_X_pow d, ?_, ?_, fun x hx => ?_⟩
  · rcases Nat.even_or_odd d with hd | hd
    · refine Or.inl ⟨by exact_mod_cast hd, fun n hn => ?_⟩
      by_contra h
      have := hcoef n h
      subst this
      exact (Nat.not_even_iff_odd.mpr hn) hd
    · refine Or.inr ⟨by exact_mod_cast hd, fun n hn => ?_⟩
      by_contra h
      have := hcoef n h
      subst this
      exact (Nat.not_odd_iff_even.mpr hn) hd
  · intro hd n hn
    by_contra h
    have := hcoef n h
    subst this
    exact (Nat.not_even_iff_odd.mpr hn) hd
  · simp only [eval_pow, eval_X, abs_pow]
    exact pow_le_one₀ (abs_nonneg x) (abs_le.2 hx)

/-! ## 5. (B7) fails at `d = 0` -/

theorem phase_mul (a b : ℝ) : phase a * phase b = phase (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase, Matrix.mul_apply, Fin.sum_univ_two] <;>
    rw [← Complex.exp_add] <;> congr 1 <;> push_cast <;> ring

theorem had_phase_had (a : ℝ) : hadamard * phase a * hadamard = xRot a := by
  have hs : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have he1 : exp ((a : ℂ) * I) = Complex.cos (a : ℂ) + Complex.sin (a : ℂ) * I :=
    Complex.exp_mul_I _
  have he2 : exp (-((a : ℂ) * I)) = Complex.cos (a : ℂ) - Complex.sin (a : ℂ) * I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, phase, xRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, he1, he2] <;>
    first
    | linear_combination (2 * Complex.cos (a : ℂ)) * hs
    | linear_combination (2 * Complex.sin (a : ℂ) * I) * hs
    | linear_combination (2 * I * Complex.sin (a : ℂ)) * hs

theorem b7_fails_d0 :
    uzProd (fun _ : Fin 1 => (0 : ℝ)) 0 ≠
      hadamard * phase (-(Real.pi / 4)) *
        qspProd (fun j : Fin 1 => (0 : ℝ) - shiftAmt 0 j) 0 * phase (Real.pi / 4) * hadamard := by
  have hl : uzProd (fun _ : Fin 1 => (0 : ℝ)) 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uzProd, xRot]
  have hr : hadamard * phase (-(Real.pi / 4)) *
      qspProd (fun j : Fin 1 => (0 : ℝ) - shiftAmt 0 j) 0 * phase (Real.pi / 4) * hadamard =
      xRot (-(Real.pi / 4)) := by
    have hq : qspProd (fun j : Fin 1 => (0 : ℝ) - shiftAmt 0 j) 0 = phase (-(Real.pi / 4)) := by
      simp [qspProd, shiftAmt]
    rw [hq]
    calc hadamard * phase (-(Real.pi / 4)) * phase (-(Real.pi / 4)) * phase (Real.pi / 4) * hadamard
        = hadamard * (phase (-(Real.pi / 4)) * phase (-(Real.pi / 4)) * phase (Real.pi / 4)) *
            hadamard := by simp only [mul_assoc]
      _ = hadamard * phase (-(Real.pi / 4)) * hadamard := by
          rw [phase_mul, phase_mul, show -(Real.pi / 4) + -(Real.pi / 4) + Real.pi / 4 =
            -(Real.pi / 4) by ring]
      _ = xRot (-(Real.pi / 4)) := had_phase_had _
  rw [hl, hr]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have hsin : Real.sin (Real.pi / 4) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  simp [xRot, Real.sin_neg, hsin] at h01
