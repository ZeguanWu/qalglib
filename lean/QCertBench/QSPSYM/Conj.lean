import QCertBench.QSPSYM.Statement
import QCertBench.QSPCHAR.Thm3

/-!
# QSPSYM: the conjugations and the shift of DLT22's proof of Theorem 16 ((B5)–(B9))

* (B5) `e^{iφX} = He^{iφZ}H` (`eqB5`); (B6) `HW_zH = W`, `HW_z^*H = −e^{−iπ/2 Z}We^{−iπ/2 Z}`
  (`eqB6`).
* (B7) (`eqB7`): conjugating each factor of (B4) by `H` turns `W_z^*` into
  `−e^{−iπ/2 Z}We^{−iπ/2 Z}` and `W_z` into `W` (`midZ_eq`). Collecting the `e^{−iπ/2 Z}` into the
  neighbouring phases, by induction on the number of factors (`zz_eq`), each of the `d/2` factors
  `W_z^*` gives a sign `−1` and shifts both neighbouring phases by `−π/2`; for even `d ≥ 2` this is
  (B7) with the shifts `π/4` at the ends and `π/2` inside.
* (B8)–(B9) (`eqB9`): `He^{−iπ/4 Z}[[F + iG, iQ√], [iQ√, F − iG]]e^{iπ/4 Z}H` is the matrix of (B4)
  (`had_conj_symMat`), and `((−1)^{d/2})² = 1`.
-/

namespace QCertBench.QSPSYM

open Polynomial Complex Set QCertBench.QSPCHAR

noncomputable section

/-! ## Basic facts -/

theorem hadamard_sq_inv : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
    linear_combination 2 * hadamard_sq_inv

theorem had_had_mul (A : Matrix (Fin 2) (Fin 2) ℂ) : hadamard * (hadamard * A) = A := by
  rw [← mul_assoc, hadamard_mul_self, one_mul]

theorem phase_mul (a b : ℝ) : phase a * phase b = phase (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase, Matrix.mul_apply, Fin.sum_univ_two] <;>
    rw [← Complex.exp_add] <;> congr 1 <;> push_cast <;> ring

theorem phase_zero : phase 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phase]

/-- **(B5)**. -/
theorem eqB5 : EqB5 := by
  intro a
  have he1 : exp ((a : ℂ) * I) = Complex.cos (a : ℂ) + Complex.sin (a : ℂ) * I :=
    Complex.exp_mul_I _
  have he2 : exp (-((a : ℂ) * I)) = Complex.cos (a : ℂ) - Complex.sin (a : ℂ) * I := by
    rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard, phase, xRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, he1, he2] <;>
    first
    | linear_combination (-2 * Complex.cos (a : ℂ)) * hadamard_sq_inv
    | linear_combination (-2 * Complex.sin (a : ℂ) * I) * hadamard_sq_inv
    | linear_combination (-2 * I * Complex.sin (a : ℂ)) * hadamard_sq_inv

theorem xRot_eq_had (a : ℝ) : xRot a = hadamard * phase a * hadamard := eqB5 a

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

theorem phase_neg_pi_div_two : phase (-(Real.pi / 2)) = !![-I, 0; 0, I] := by
  have h1 : exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h2 : exp (-(((-(Real.pi / 2) : ℝ) : ℂ) * I)) = I := by
    rw [← neg_mul, ← Complex.ofReal_neg, neg_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [phase, h1, h2]

/-- **(B6)**. -/
theorem eqB6 : EqB6 := by
  intro x hx
  have hs : ((√(1 - x ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (x : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]
    push_cast
    ring
  have hWz : Wz x = !![(x : ℂ) + I * (√(1 - x ^ 2) : ℝ), 0; 0, (x : ℂ) - I * (√(1 - x ^ 2) : ℝ)] := by
    rw [Wz, exp_arccos hx, exp_neg_arccos hx]
  have hWc : WzConj x =
      !![(x : ℂ) - I * (√(1 - x ^ 2) : ℝ), 0; 0, (x : ℂ) + I * (√(1 - x ^ 2) : ℝ)] := by
    rw [WzConj, hWz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal] <;> ring
  constructor
  · rw [hWz]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard, W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      first
      | linear_combination (2 * (x : ℂ)) * hadamard_sq_inv
      | linear_combination (2 * I * ((√(1 - x ^ 2) : ℝ) : ℂ)) * hadamard_sq_inv
      | linear_combination (-2 * (x : ℂ)) * hadamard_sq_inv
      | linear_combination (-2 * I * ((√(1 - x ^ 2) : ℝ) : ℂ)) * hadamard_sq_inv
  · rw [hWc, phase_neg_pi_div_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard, W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply] <;>
      first
      | linear_combination (2 * (x : ℂ)) * hadamard_sq_inv + (x : ℂ) * Complex.I_sq
      | linear_combination (-2 * I * ((√(1 - x ^ 2) : ℝ) : ℂ)) * hadamard_sq_inv -
          (I * ((√(1 - x ^ 2) : ℝ) : ℂ)) * Complex.I_sq
      | linear_combination (-2 * (x : ℂ)) * hadamard_sq_inv - (x : ℂ) * Complex.I_sq
      | linear_combination (2 * I * ((√(1 - x ^ 2) : ℝ) : ℂ)) * hadamard_sq_inv +
          (I * ((√(1 - x ^ 2) : ℝ) : ℂ)) * Complex.I_sq

/-! ## (B7) -/

/-- The `j`-th factor after conjugation by `H`: `W` for even `j`, `−e^{−iπ/2 Z}We^{−iπ/2 Z}` for odd `j`. -/
def vFactor (j : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if Odd j then -(phase (-(Real.pi / 2)) * W x * phase (-(Real.pi / 2))) else W x

theorem had_uzFactor (j : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    hadamard * uzFactor j x * hadamard = vFactor j x := by
  unfold uzFactor vFactor
  split_ifs
  · exact (eqB6 x hx).2
  · exact (eqB6 x hx).1

/-- The signal part of (B4) with `ℕ`-indexed phases. -/
def midZ (f : ℕ → ℝ) (d : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun j : Fin d => uzFactor (j.val + 1) x * xRot (f (j.val + 1))).prod

/-- The same after conjugation by `H`. -/
def midV (f : ℕ → ℝ) (d : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun j : Fin d => vFactor (j.val + 1) x * phase (f (j.val + 1))).prod

/-- The signal part of (B2) with `ℕ`-indexed phases. -/
def midQ (f : ℕ → ℝ) (d : ℕ) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun j : Fin d => W x * phase (f (j.val + 1))).prod

theorem midZ_succ (f : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    midZ f (d + 1) x = midZ f d x * (uzFactor (d + 1) x * xRot (f (d + 1))) := by
  simp only [midZ, List.ofFn_succ', List.prod_concat, Fin.coe_castSucc, Fin.val_last]

theorem midV_succ (f : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    midV f (d + 1) x = midV f d x * (vFactor (d + 1) x * phase (f (d + 1))) := by
  simp only [midV, List.ofFn_succ', List.prod_concat, Fin.coe_castSucc, Fin.val_last]

theorem midQ_succ (f : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    midQ f (d + 1) x = midQ f d x * (W x * phase (f (d + 1))) := by
  simp only [midQ, List.ofFn_succ', List.prod_concat, Fin.coe_castSucc, Fin.val_last]

theorem midQ_congr {f g : ℕ → ℝ} {k : ℕ} (h : ∀ j, 1 ≤ j → j ≤ k → f j = g j) (x : ℝ) :
    midQ f k x = midQ g k x := by
  unfold midQ
  congr 2
  funext j
  rw [h (j.val + 1) (by omega) (by omega)]

theorem midZ_eq (f : ℕ → ℝ) (d : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    midZ f d x = hadamard * midV f d x * hadamard := by
  induction d with
  | zero => simp [midZ, midV, hadamard_mul_self]
  | succ d ih =>
    rw [midZ_succ, midV_succ, ih, ← had_uzFactor _ hx, xRot_eq_had]
    simp only [mul_assoc, had_had_mul]


/-- The `ℕ`-indexed phases of a tuple. -/
def extPh {d : ℕ} (Φ : Fin (d + 1) → ℝ) (n : ℕ) : ℝ :=
  if h : n < d + 1 then Φ ⟨n, h⟩ else 0

theorem extPh_succ {d : ℕ} (Φ : Fin (d + 1) → ℝ) (j : Fin d) :
    extPh Φ (j.val + 1) = Φ j.succ := by
  rw [extPh, dif_pos (by omega)]
  rfl

theorem extPh_zero {d : ℕ} (Φ : Fin (d + 1) → ℝ) : extPh Φ 0 = Φ 0 := by
  rw [extPh, dif_pos (by omega)]
  rfl

theorem uzProd_eq {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    uzProd Φ x = xRot (Φ 0) * midZ (extPh Φ) d x := by
  unfold uzProd midZ
  congr 3
  funext j
  rw [extPh_succ]

theorem qspProd_eq {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ) :
    qspProd Φ x = phase (Φ 0) * midQ (extPh Φ) d x := by
  unfold qspProd midQ
  congr 3
  funext j
  rw [extPh_succ]

/-- Collecting the phases: `e^{iφ₀Z}∏(V_j e^{iφⱼZ}) = (−1)^{⌈d/2⌉} e^{i(φ₀−π/2)Z}∏(W e^{i(φⱼ−π/2)Z}) c_d`
with `c_d = 1` for odd `d` and `e^{iπ/2 Z}` for even `d`. -/
theorem zz_eq (f : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    phase (f 0) * midV f d x = (-1 : ℂ) ^ ((d + 1) / 2) •
      (phase (f 0 - Real.pi / 2) * midQ (fun n => f n - Real.pi / 2) d x *
        (if Odd d then 1 else phase (Real.pi / 2))) := by
  induction d with
  | zero =>
    simp only [midV, midQ, List.ofFn_zero, List.prod_nil, mul_one, zero_add,
      show ¬ Odd 0 by decide, ↓reduceIte, phase_mul]
    rw [show (1 : ℕ) / 2 = 0 by norm_num, pow_zero, one_smul]
    congr 1
    ring
  | succ d ih =>
    rw [midV_succ, midQ_succ, ← mul_assoc, ih]
    rcases Nat.even_or_odd d with hd | hd
    · -- `d` even: the new factor is `−e^{−iπ/2 Z}We^{−iπ/2 Z}`
      have h1 : Odd (d + 1) := hd.add_one
      have hs : (d + 1 + 1) / 2 = (d + 1) / 2 + 1 := by
        obtain ⟨r, hr⟩ := hd; omega
      simp only [show ¬ Odd d from Nat.not_odd_iff_even.mpr hd, h1, ↓reduceIte, vFactor, hs,
        pow_succ, mul_one]
      rw [smul_mul_assoc,
        show ((-1 : ℂ) ^ ((d + 1) / 2) * -1) = -((-1 : ℂ) ^ ((d + 1) / 2)) by ring,
        neg_smul, ← smul_neg]
      congr 1
      rw [neg_mul, mul_neg]
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc (phase (Real.pi / 2)), phase_mul,
        show Real.pi / 2 + -(Real.pi / 2) = 0 by ring, phase_zero, one_mul, phase_mul,
        show -(Real.pi / 2) + f (d + 1) = f (d + 1) - Real.pi / 2 by ring]
    · -- `d` odd: the new factor is `W`
      have h1 : ¬ Odd (d + 1) := Nat.not_odd_iff_even.mpr hd.add_one
      have hs : (d + 1 + 1) / 2 = (d + 1) / 2 := by
        obtain ⟨r, hr⟩ := hd; omega
      simp only [hd, h1, ↓reduceIte, vFactor, hs, mul_one]
      rw [smul_mul_assoc]
      congr 1
      simp only [mul_assoc]
      rw [phase_mul, show f (d + 1) - Real.pi / 2 + Real.pi / 2 = f (d + 1) by ring]

/-- (B7) for even `d = k + 1`. -/
theorem b7_core (k : ℕ) (Φ : Fin (k + 1 + 1) → ℝ) (hev : Even (k + 1)) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    uzProd Φ x = (-1 : ℂ) ^ ((k + 1 + 1) / 2) •
      (hadamard * phase (-(Real.pi / 4)) * qspProd (fun j => Φ j - shiftAmt (k + 1) j) x *
        phase (Real.pi / 4) * hadamard) := by
  have hodd : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev
  have h1 : uzProd Φ x = hadamard * (phase (Φ 0) * midV (extPh Φ) (k + 1) x) * hadamard := by
    rw [uzProd_eq, midZ_eq _ _ hx, xRot_eq_had]
    simp only [mul_assoc, had_had_mul]
  have h2 := zz_eq (extPh Φ) (k + 1) x
  rw [extPh_zero] at h2
  simp only [hodd, ↓reduceIte] at h2
  have hext0 : extPh (fun j => Φ j - shiftAmt (k + 1) j) 0 = Φ 0 - Real.pi / 4 := by
    rw [extPh_zero]
    simp [shiftAmt]
  have hmid : ∀ j, 1 ≤ j → j ≤ k →
      (fun n => extPh Φ n - Real.pi / 2) j = extPh (fun j => Φ j - shiftAmt (k + 1) j) j := by
    intro j hj1 hj2
    simp only [extPh, dif_pos (show j < k + 1 + 1 by omega)]
    simp only [shiftAmt, show ¬ (j = 0 ∨ j = k + 1) by omega, ↓reduceIte]
  have hlast : extPh (fun j => Φ j - shiftAmt (k + 1) j) (k + 1) =
      extPh Φ (k + 1) - Real.pi / 4 := by
    simp only [extPh, dif_pos (show k + 1 < k + 1 + 1 by omega)]
    simp [shiftAmt]
  have hX : phase (Φ 0 - Real.pi / 2) * midQ (fun n => extPh Φ n - Real.pi / 2) (k + 1) x *
      phase (Real.pi / 2) =
      phase (-(Real.pi / 4)) * qspProd (fun j => Φ j - shiftAmt (k + 1) j) x *
        phase (Real.pi / 4) := by
    rw [qspProd_eq, show shiftAmt (k + 1) 0 = Real.pi / 4 by simp [shiftAmt], midQ_succ, midQ_succ,
      midQ_congr hmid x, hlast]
    simp only [mul_assoc, phase_mul]
    rw [← mul_assoc (phase (-(Real.pi / 4))), phase_mul,
      show -(Real.pi / 4) + (Φ 0 - Real.pi / 4) = Φ 0 - Real.pi / 2 by ring,
      show extPh Φ (k + 1) - Real.pi / 4 + Real.pi / 4 =
        extPh Φ (k + 1) - Real.pi / 2 + Real.pi / 2 by ring]
  rw [h1, h2, hX, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc]

/-- **(B7)**. -/
theorem eqB7 : EqB7 := by
  intro m Φ x hx
  have h := b7_core (2 * m + 1) Φ ⟨m + 1, by ring⟩ hx
  rw [show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega] at h
  exact h

/-! ## (B8)–(B9) -/

theorem quarter_facts :
    exp (((Real.pi / 4 : ℝ) : ℂ) * I) * exp (-(((Real.pi / 4 : ℝ) : ℂ) * I)) = 1 ∧
    exp (((Real.pi / 4 : ℝ) : ℂ) * I) * exp (((Real.pi / 4 : ℝ) : ℂ) * I) = I ∧
    exp (-(((Real.pi / 4 : ℝ) : ℂ) * I)) * exp (-(((Real.pi / 4 : ℝ) : ℂ) * I)) = -I := by
  refine ⟨exp_mul_exp_neg _, ?_, ?_⟩
  · rw [← Complex.exp_add, show ((Real.pi / 4 : ℝ) : ℂ) * I + ((Real.pi / 4 : ℝ) : ℂ) * I =
      ((Real.pi / 2 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  · rw [← Complex.exp_add, show -(((Real.pi / 4 : ℝ) : ℂ) * I) + -(((Real.pi / 4 : ℝ) : ℂ) * I) =
      ((-(Real.pi / 2) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp

theorem phase_quarter_conj (M : Matrix (Fin 2) (Fin 2) ℂ) :
    phase (-(Real.pi / 4)) * M * phase (Real.pi / 4) =
      !![M 0 0, -I * M 0 1; I * M 1 0, M 1 1] := by
  obtain ⟨huv, huu, hvv⟩ := quarter_facts
  have hp1 : phase (-(Real.pi / 4)) =
      !![exp (-(((Real.pi / 4 : ℝ) : ℂ) * I)), 0; 0, exp (((Real.pi / 4 : ℝ) : ℂ) * I)] := by
    rw [phase]
    congr 2 <;> push_cast <;> ring_nf
  have hp2 : phase (Real.pi / 4) =
      !![exp (((Real.pi / 4 : ℝ) : ℂ) * I), 0; 0, exp (-(((Real.pi / 4 : ℝ) : ℂ) * I))] := rfl
  rw [hp1, hp2]
  generalize exp (((Real.pi / 4 : ℝ) : ℂ) * I) = u at huv huu hvv ⊢
  generalize exp (-(((Real.pi / 4 : ℝ) : ℂ) * I)) = v at huv huu hvv ⊢
  rw [Matrix.eta_fin_two M, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | linear_combination (M 0 0) * huv
    | linear_combination (M 1 1) * huv
    | linear_combination (M 0 1) * hvv
    | linear_combination (M 1 0) * huu

theorem had_conj (N : Matrix (Fin 2) (Fin 2) ℂ) :
    hadamard * N * hadamard = (1 / 2 : ℂ) • !![N 0 0 + N 0 1 + N 1 0 + N 1 1,
      N 0 0 - N 0 1 + N 1 0 - N 1 1; N 0 0 + N 0 1 - N 1 0 - N 1 1,
      N 0 0 - N 0 1 - N 1 0 + N 1 1] := by
  have hr := hadamard_sq_inv
  unfold hadamard
  generalize ((Real.sqrt 2 : ℂ))⁻¹ = r at hr ⊢
  rw [Matrix.eta_fin_two N]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | linear_combination (N 0 0 + N 0 1 + N 1 0 + N 1 1) * hr
    | linear_combination (N 0 0 - N 0 1 + N 1 0 - N 1 1) * hr
    | linear_combination (N 0 0 + N 0 1 - N 1 0 - N 1 1) * hr
    | linear_combination (N 0 0 - N 0 1 - N 1 0 + N 1 1) * hr

/-- `He^{−iπ/4 Z}[[F + iG, iQ√], [iQ√, F − iG]]e^{iπ/4 Z}H` is the matrix of (B4). -/
theorem had_conj_symMat (F G Q : ℝ[X]) (x : ℝ) :
    hadamard * phase (-(Real.pi / 4)) * symMat F G Q x * phase (Real.pi / 4) * hadamard =
      zMat F G Q x := by
  rw [show hadamard * phase (-(Real.pi / 4)) * symMat F G Q x * phase (Real.pi / 4) * hadamard =
      hadamard * (phase (-(Real.pi / 4)) * symMat F G Q x * phase (Real.pi / 4)) * hadamard by
      simp only [mul_assoc], phase_quarter_conj, had_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMat, zMat, Matrix.smul_apply] <;>
    first
    | ring1
    | linear_combination (((Q.eval x : ℝ) : ℂ) * ((√(1 - x ^ 2) : ℝ) : ℂ)) * Complex.I_sq
    | linear_combination (-(((Q.eval x : ℝ) : ℂ) * ((√(1 - x ^ 2) : ℝ) : ℂ))) * Complex.I_sq

/-- **(B8)–(B9)**. -/
theorem eqB9 : EqB9 := by
  intro m ϕ F G Q _ hϕ x hx
  have h := eqB7 m (fun j => ϕ j + shiftAmt (2 * m + 2) j) x hx
  simp only [add_sub_cancel_right] at h
  rw [h, hϕ x hx]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [← mul_pow, show ((-1 : ℂ) * -1) = 1 by ring, one_pow, one_smul, had_conj_symMat]

end

end QCertBench.QSPSYM
