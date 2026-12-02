import QCertBench.QSPSYM.Thm15
import QCertBench.QSPSYM.Conj

/-!
# QSPSYM: DLT22 Theorem 16

* `d = 0`: `F = c` with `0 < |c| ≤ 1`; `φ₀ = arccos c`, `G = √(1 − c²)`, `Q = 0`, since
  `e^{iφ₀X} = [[cos φ₀, i sin φ₀], [i sin φ₀, cos φ₀]]` (the shift of (B9) does not apply here,
  issue QSPSYM-1).
* `d = 2m + 2`: Theorem 15 for `(−1)^{m+1}F` gives symmetric `ϕ` with the braced product of (B7)
  equal to `(−1)^{m+1}` times the matrix of (B2) for `(F, (−1)^{m+1}G', (−1)^{m+1}Q')` ((B8)); then
  (B9) (`eqB9`) with `φ_j = ϕ_j + shiftAmt_j`, which is symmetric.
-/

namespace QCertBench.QSPSYM

open Polynomial Complex Set QCertBench.QSPCHAR

noncomputable section

theorem shiftAmt_rev (d : ℕ) (j : Fin (d + 1)) : shiftAmt d (Fin.rev j) = shiftAmt d j := by
  have hv := Fin.val_rev j
  have hj := j.isLt
  unfold shiftAmt
  split_ifs <;> first | rfl | (exfalso; omega)

theorem isSymmetric_shift {d : ℕ} {ϕ : Fin (d + 1) → ℝ} (h : IsSymmetric ϕ) :
    IsSymmetric (fun j => ϕ j + shiftAmt d j) := by
  intro j
  simp only [h j, shiftAmt_rev]

/-- **DLT22 Theorem 16.** -/
theorem theorem16 : Theorem16 := by
  intro d F hdeg hev hF
  have hF0 : F ≠ 0 := by
    intro h
    rw [h, degree_zero] at hdeg
    exact WithBot.bot_ne_coe hdeg
  have hnd : F.natDegree = d := natDegree_eq_of_degree_eq_some hdeg
  have hcoef : F.coeff d ≠ 0 := by
    rw [← hnd]
    exact leadingCoeff_ne_zero.mpr hF0
  have hdev : Even d := by
    by_contra h
    exact hcoef (hev d (Nat.not_even_iff_odd.mp h))
  rcases d with _ | d'
  · -- `d = 0`
    have hFC : F = C (F.coeff 0) := eq_C_of_natDegree_le_zero hnd.le
    have hc1 : |F.coeff 0| ≤ 1 := by
      have := hF 0 (by norm_num)
      rwa [hFC, eval_C] at this
    have hc : F.coeff 0 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hc1
    refine ⟨C (√(1 - F.coeff 0 ^ 2)), 0, fun _ => Real.arccos (F.coeff 0),
      isSymmetric_one _, fun x _ => ?_⟩
    have hu : uzProd (fun _ : Fin 1 => Real.arccos (F.coeff 0)) x =
        xRot (Real.arccos (F.coeff 0)) := by
      simp [uzProd]
    rw [hu, hFC]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [xRot, zMat, Real.cos_arccos hc.1 hc.2, Real.sin_arccos]
  · -- `d = 2m + 2`
    obtain ⟨m, rfl⟩ : ∃ m, d' = 2 * m + 1 := by
      obtain ⟨r, hr⟩ := hdev
      exact ⟨r - 1, by omega⟩
    set σ : ℝ := (-1) ^ (m + 1) with hσ
    have hσ0 : σ ≠ 0 := by rw [hσ]; exact pow_ne_zero _ (by norm_num)
    have hσ2 : σ * σ = 1 := by rw [hσ, ← mul_pow]; norm_num
    have hσabs : |σ| = 1 := by rw [hσ, abs_pow, abs_neg, abs_one, one_pow]
    have hdeg' : (C σ * F).degree = ((2 * m + 1 + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_C_mul hσ0, hdeg]
    have hev' : IsEvenPoly (C σ * F) := by
      intro n hn
      rw [coeff_C_mul, hev n hn, mul_zero]
    have hpar' : HasParity (C σ * F) ((2 * m + 1 + 1 : ℕ) : ℤ) :=
      Or.inl ⟨⟨m + 1, by push_cast; ring⟩, hev'⟩
    have hF' : ∀ x ∈ Icc (-1 : ℝ) 1, |(C σ * F).eval x| ≤ 1 := by
      intro x hx
      rw [eval_mul, eval_C, abs_mul, hσabs, one_mul]
      exact hF x hx
    obtain ⟨G', Q', ϕ, hϕs, hϕ⟩ := theorem15 (2 * m + 1 + 1) (C σ * F) hdeg' hpar' hF'
    refine ⟨C σ * G', C σ * Q', fun j => ϕ j + shiftAmt (2 * m + 2) j,
      isSymmetric_shift hϕs, fun x hx => ?_⟩
    refine eqB9 m ϕ F (C σ * G') (C σ * Q') hϕs (fun y hy => ?_) x hx
    rw [hϕ y hy]
    have hpow : ((-1 : ℂ)) ^ (m + 1) = (σ : ℂ) := by rw [hσ]; push_cast; ring
    have hσ2c : (σ : ℂ) * (σ : ℂ) = 1 := by exact_mod_cast hσ2
    rw [hpow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [symMat, Matrix.smul_apply] <;>
      first
      | linear_combination (-(I * ((G'.eval y : ℝ) : ℂ))) * hσ2c
      | linear_combination (I * ((G'.eval y : ℝ) : ℂ)) * hσ2c
      | linear_combination (-(I * ((Q'.eval y : ℝ) : ℂ) * ((√(1 - y ^ 2) : ℝ) : ℂ))) * hσ2c
      | linear_combination (I * ((Q'.eval y : ℝ) : ℂ) * ((√(1 - y ^ 2) : ℝ) : ℂ)) * hσ2c

end

end QCertBench.QSPSYM
