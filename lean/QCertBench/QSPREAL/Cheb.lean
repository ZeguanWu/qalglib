import QCertBench.QSPREAL.Convert

/-!
# QSPREAL: GSLW Lemma 9, Chebyshev polynomials from fixed phases

GSLW (arXiv:1806.01838v1) p. 13: "One can prove this, e.g., by induction using the substitution
`x := cos(θ)`." With `φ = π/2`, each factor `e^{iφσ_z}R(cos θ)` is `i` times the rotation by `θ`
(`phase_mul_R`), so its powers are `i^m` times the rotation by `mθ` (`pow_step`). The first factor
then gives `cos((m + 1)θ) = T_{m+1}(cos θ)`, by Mathlib's `Polynomial.Chebyshev.T_real_cos`.
-/

namespace QCertBench.QSPREAL

open Polynomial Complex Set
open QCertBench.QSPCHAR

/-- The rotation `[[cos t, sin t], [−sin t, cos t]]`. -/
noncomputable def rotM (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos t : ℂ), (Real.sin t : ℂ); -(Real.sin t : ℂ), (Real.cos t : ℂ)]

theorem rotM_add (a b : ℝ) : rotM a * rotM b = rotM (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotM, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem rotM_zero : rotM 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotM]

theorem exp_neg_half_pi : exp (-(((Real.pi / 2 : ℝ) : ℂ) * I)) = -I := by
  rw [Complex.exp_neg, exp_half_pi, Complex.inv_I]

/-- `e^{iπ/2 σ_z}R(x) = i · (rotation by arccos x)` on `[−1, 1]`. -/
theorem phase_mul_R {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    phase (Real.pi / 2) * R x = I • rotM (Real.arccos x) := by
  have hc : ((Real.cos (Real.arccos x) : ℝ) : ℂ) = x := by rw [Real.cos_arccos hx.1 hx.2]
  have hs : ((Real.sin (Real.arccos x) : ℝ) : ℂ) = ((√(1 - x ^ 2) : ℝ) : ℂ) := by
    rw [Real.sin_arccos]
  have e : exp (-((Real.pi : ℂ) / 2 * I)) = -I := by
    have := exp_neg_half_pi
    push_cast at this
    exact this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, R, rotM, Matrix.mul_apply, Fin.sum_univ_two, hc, hs, e]

theorem pow_step {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (m : ℕ) :
    (phase (Real.pi / 2) * R x) ^ m = (I ^ m) • rotM ((m : ℝ) * Real.arccos x) := by
  induction m with
  | zero => simp [rotM_zero]
  | succ m ih =>
    rw [pow_succ, ih, phase_mul_R hx, Matrix.smul_mul, Matrix.mul_smul, smul_smul, rotM_add,
      pow_succ]
    congr 2
    push_cast
    ring

theorem lemma9 : Lemma9 := by
  intro d hd x hx
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  set θ := Real.arccos x with hθ
  have hc : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hs : Real.sin θ = √(1 - x ^ 2) := Real.sin_arccos x
  have hL : (List.ofFn fun j : Fin (m + 1) => phase (chebPhases (m + 1) j) * R x) =
      (phase (-((m : ℝ) * (Real.pi / 2))) * R x) ::
        List.replicate m (phase (Real.pi / 2) * R x) := by
    rw [List.ofFn_succ]
    congr 1
    · congr 2
      simp only [chebPhases, Fin.val_zero, ↓reduceIte]
      push_cast
      ring
    · have : (fun j : Fin m => phase (chebPhases (m + 1) j.succ) * R x) =
          fun _ => phase (Real.pi / 2) * R x := by
        funext j
        simp [chebPhases]
      rw [this, List.ofFn_const]
  rw [reflProd, hL, List.prod_cons, List.prod_replicate, pow_step hx, Matrix.mul_assoc,
    phase_mul_apply]
  have hT : (Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)).eval x =
      Real.cos (((m : ℝ) + 1) * θ) := by
    have := Polynomial.Chebyshev.T_real_cos θ ((m + 1 : ℕ) : ℤ)
    rw [hc] at this
    rw [this]
    push_cast
    rfl
  have hcos : Real.cos (((m : ℝ) + 1) * θ) =
      x * Real.cos ((m : ℝ) * θ) - √(1 - x ^ 2) * Real.sin ((m : ℝ) * θ) := by
    rw [show ((m : ℝ) + 1) * θ = θ + (m : ℝ) * θ by ring, Real.cos_add, hc, hs]
  have hexp : exp (((-((m : ℝ) * (Real.pi / 2)) : ℝ) : ℂ) * I) * I ^ m = 1 := by
    rw [← exp_mul_I_pow, ← Complex.exp_add]
    simp
  rw [hT, hcos]
  push_cast at hexp
  simp only [R, rotM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  push_cast
  linear_combination ((x : ℂ) * (Complex.cos ((m : ℂ) * (θ : ℂ))) -
    ((√(1 - x ^ 2) : ℝ) : ℂ) * Complex.sin ((m : ℂ) * (θ : ℂ))) * hexp

end QCertBench.QSPREAL
