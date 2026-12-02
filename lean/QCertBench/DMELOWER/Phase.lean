import QCertBench.DMELOWER.Sanity
import QCertBench.HELSTROM.Discrimination

/-!
# DMELOWER: (29)–(30)

KLLR17 (arXiv:1608.00281v1), proof of Theorem 5 (p. 7): for `t_ε = (π/2)(1/ε)`,
`U(ρ(½), t_ε) ∝ 𝟙` and `U(ρ(½ + ε), t_ε) ∝ Z`, so `U(ρ, t_ε)|+⟩` is `|+⟩` or `|−⟩` up to a phase and the
`X`-basis measurement tells them apart with certainty.

`e^{isρ(x)} = diag(e^{isx}, e^{is(1−x)})` (`expI_rhoX`); at `x = ½` both entries are `e^{is/2}`; at
`x = ½ + ε` and `s = ∓t_ε` they are `e^{∓it_ε/2}e^{∓iπ/2}` and `e^{∓it_ε/2}e^{±iπ/2}`.
-/

namespace QCertBench.DMELOWER

open Matrix Complex QCertBench.QDRIFT QCertBench.HELSTROM QCertBench.DENSITY
open scoped ComplexOrder

noncomputable section

/-- `e^{isρ(x)} = diag(e^{isx}, e^{is(1−x)})`. -/
theorem expI_rhoX (x s : ℝ) :
    expI (rhoX x) s = diagonal ![cexp (I * s * x), cexp (I * s * (1 - x))] := by
  have h : (I * (s : ℂ)) • rhoX x =
      diagonal fun i => I * (s : ℂ) * ![(x : ℂ), ((1 - x : ℝ) : ℂ)] i := by
    rw [rhoX, ← diagonal_smul]
    rfl
  rw [expI, h, exp_diagonal, Pi.exp_def]
  congr 1
  funext i
  fin_cases i
  · show NormedSpace.exp (I * (s : ℂ) * ![(x : ℂ), ((1 - x : ℝ) : ℂ)] 0) = _
    rw [← Complex.exp_eq_exp_ℂ]
    simp
  · show NormedSpace.exp (I * (s : ℂ) * ![(x : ℂ), ((1 - x : ℝ) : ℂ)] 1) = _
    rw [← Complex.exp_eq_exp_ℂ]
    simp

/-- `e^{isρ(½)} = e^{is/2}𝟙`. -/
theorem expI_rhoX_half (s : ℝ) :
    expI (rhoX (1 / 2)) s = cexp (I * s / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [expI_rhoX]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal_apply] <;> ring_nf

lemma cexp_pi_half : cexp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

lemma tEps_mul {ε : ℝ} (h : ε ≠ 0) : ((tEps ε : ℝ) : ℂ) * ε = ((Real.pi / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, tEps]
  congr 1
  field_simp

/-- `e^{isρ(½ + ε)}` at `s = σt_ε` (`σ = ±1`): `(σi)e^{iσt_ε/2}`… written for both signs at once:
`e^{isρ(½+ε)} = e^{is/2}·diag(e^{isε}, e^{−isε})`. -/
theorem expI_rhoX_eps (ε s : ℝ) :
    expI (rhoX (1 / 2 + ε)) s =
      cexp (I * s / 2) • diagonal ![cexp (I * s * ε), cexp (-(I * s * ε))] := by
  rw [expI_rhoX, ← diagonal_smul]
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **(30), `U(ρ₂, t_ε) ∝ Z`**: `e^{−iρ(½+ε)t_ε} = (−ie^{−it_ε/2})Z`. -/
theorem expI_rhoX_eps_neg {ε : ℝ} (h : ε ≠ 0) :
    expI (rhoX (1 / 2 + ε)) (-tEps ε) = (-I * cexp (I * ((-tEps ε : ℝ) : ℂ) / 2)) • pauliZ := by
  rw [expI_rhoX_eps, pauliZ, ← diagonal_smul, ← diagonal_smul]
  have ht := tEps_mul h
  have e1 : I * ((-tEps ε : ℝ) : ℂ) * ε = -(((Real.pi / 2 : ℝ) : ℂ) * I) := by
    push_cast at ht ⊢
    linear_combination (-I) * ht
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, e1,
      Complex.exp_neg, cexp_pi_half, inv_I]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, e1, neg_neg, cexp_pi_half]
    ring

/-- `e^{iρ(½+ε)t_ε} = (ie^{it_ε/2})Z`. -/
theorem expI_rhoX_eps_pos {ε : ℝ} (h : ε ≠ 0) :
    expI (rhoX (1 / 2 + ε)) (tEps ε) = (I * cexp (I * (tEps ε : ℂ) / 2)) • pauliZ := by
  rw [expI_rhoX_eps, pauliZ, ← diagonal_smul, ← diagonal_smul]
  have ht := tEps_mul h
  have e1 : I * ((tEps ε : ℝ) : ℂ) * ε = ((Real.pi / 2 : ℝ) : ℂ) * I := by
    linear_combination I * ht
  congr 1
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, e1,
      cexp_pi_half]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, e1, Complex.exp_neg, cexp_pi_half, inv_I]
    ring

lemma norm_cexp_I_mul (r : ℝ) : ‖cexp (I * (r : ℂ) / 2)‖ = 1 := by
  rw [show I * (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma cexp_mul_cexp_neg (r : ℝ) : cexp (I * ((-r : ℝ) : ℂ) / 2) * cexp (I * (r : ℂ) / 2) = 1 := by
  rw [← Complex.exp_add]
  push_cast
  ring_nf
  exact Complex.exp_zero

/-- `U(ρ(½), t)|+⟩⟨+|U(ρ(½), t)* = |+⟩⟨+|`. -/
theorem conj_plus_half (t : ℝ) :
    expI (rhoX (1 / 2)) (-t) * plus * expI (rhoX (1 / 2)) t = plus := by
  rw [expI_rhoX_half, expI_rhoX_half, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.one_mul, Matrix.mul_one, cexp_mul_cexp_neg, one_smul]

/-- `ZpZ = |−⟩⟨−|` for `p = |+⟩⟨+|`. -/
theorem pauliZ_plus_pauliZ : pauliZ * plus * pauliZ = minus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, plus, minus, mul_apply, Fin.sum_univ_two, diagonal_apply] <;> norm_num

/-- `U(ρ(½ + ε), t_ε)|+⟩⟨+|U(ρ(½ + ε), t_ε)* = |−⟩⟨−|`. -/
theorem conj_plus_eps {ε : ℝ} (h : ε ≠ 0) :
    expI (rhoX (1 / 2 + ε)) (-tEps ε) * plus * expI (rhoX (1 / 2 + ε)) (tEps ε) = minus := by
  rw [expI_rhoX_eps_neg h, expI_rhoX_eps_pos h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, pauliZ_plus_pauliZ]
  have e := cexp_mul_cexp_neg (tEps ε)
  rw [show -I * cexp (I * ((-tEps ε : ℝ) : ℂ) / 2) * (I * cexp (I * (tEps ε : ℂ) / 2)) =
      (-I * I) * (cexp (I * ((-tEps ε : ℝ) : ℂ) / 2) * cexp (I * (tEps ε : ℂ) / 2)) by ring, e]
  simp

lemma pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, conjTranspose_apply, diagonal_apply]

/-- `|−⟩⟨−|` is a state. -/
theorem isDensity_minus : IsDensity minus := by
  refine ⟨?_, by simp [minus, trace]⟩
  have h := isDensity_plus.1.mul_mul_conjTranspose_same pauliZ
  rwa [pauliZ_conjTranspose, pauliZ_plus_pauliZ] at h

theorem plus_add_minus : plus + minus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plus, minus, one_apply] <;> norm_num

theorem plus_mul_self : plus * plus = plus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plus, mul_apply, Fin.sum_univ_two] <;> norm_num

theorem minus_mul_self : minus * minus = minus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minus, mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **The `X`-basis measurement is projective.** -/
theorem isProjective_xMeasurement : IsProjective xMeasurement := by
  refine ⟨⟨fun a => ?_, ?_⟩, fun a => ?_⟩
  · fin_cases a
    · exact isDensity_plus.1
    · exact isDensity_minus.1
  · rw [Fin.sum_univ_two]
    exact plus_add_minus
  · fin_cases a
    · exact plus_mul_self
    · exact minus_mul_self

theorem outcomeProb_plus : outcomeProb xMeasurement plus 0 = 1 := by
  simp only [outcomeProb, hsInner, xMeasurement, Matrix.cons_val_zero]
  rw [isDensity_plus.1.isHermitian.eq, plus_mul_self, isDensity_plus.2, Complex.one_re]

theorem outcomeProb_minus : outcomeProb xMeasurement minus 1 = 1 := by
  simp only [outcomeProb, hsInner, xMeasurement, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [isDensity_minus.1.isHermitian.eq, minus_mul_self, isDensity_minus.2, Complex.one_re]

/-- **With certainty**: the `X`-basis measurement identifies `|+⟩⟨+|` or `|−⟩⟨−|`. -/
theorem successProb_xMeasurement : successProb (1 / 2) xMeasurement plus minus = 1 := by
  rw [successProb, outcomeProb_plus, outcomeProb_minus]
  norm_num

/-- **The claim `Eq30`** ((29)–(30)). -/
theorem eq30 : Eq30 := by
  intro ε hε _
  have hne : ε ≠ 0 := hε.ne'
  refine ⟨⟨cexp (I * ((-tEps ε : ℝ) : ℂ) / 2), norm_cexp_I_mul _, expI_rhoX_half _⟩,
    ⟨-I * cexp (I * ((-tEps ε : ℝ) : ℂ) / 2), ?_, expI_rhoX_eps_neg hne⟩,
    isProjective_xMeasurement, ?_⟩
  · rw [norm_mul, norm_neg, Complex.norm_I, norm_cexp_I_mul, one_mul]
  · rw [conj_plus_half, conj_plus_eps hne]
    exact successProb_xMeasurement

end

end QCertBench.DMELOWER
