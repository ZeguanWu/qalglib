import QCertBench.LOCC.Forward

/-!
# LOCC: NC Theorem 12.15, "if" (invertible `ρ_ψ`), and Proposition 12.14 (invertible `ρ_ψ`)

NC's construction (p. 577): from `λ_ψ ≺ λ_φ`, Theorem 12.13 gives `ρ_ψ = Σ_j p_j U_j ρ_φ U_j†`. With `ρ_ψ` invertible,
`M_j = √(p_j ρ_φ) U_j† ρ_ψ^{-1/2}` (12.164) satisfy the completeness relation (12.165), and the outcome `j` leaves Alice
with `M_j ρ_ψ M_j† = p_j ρ_φ` (12.166). By Exercise 2.81 (`exists_unitary_of_mul_conjTranspose_eq`) Bob then turns the
state into `√p_j |φ⟩` with a unitary. Proposition 12.14 for invertible `ρ_ψ` is "only if" followed by "if".
-/

namespace QCertBench.LOCC

open Matrix QCertBench.FIDELITY
open scoped Kronecker ComplexOrder

universe u v

noncomputable section

section

variable {ιA : Type u} {ιB : Type v} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]

lemma transpose_mem {W : Matrix ιB ιB ℂ} (hW : W ∈ unitaryGroup ιB ℂ) : Wᵀ ∈ unitaryGroup ιB ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have h := congrArg transpose (conjTranspose_mul_self_of_mem hW)
  rw [transpose_mul, transpose_one] at h
  have e : (Wᴴ)ᵀ = (Wᵀ)ᴴ := by
    ext i j
    simp
  rwa [e] at h

lemma oneWay_valid {k : ℕ} {M : Fin k → Matrix ιA ιA ℂ} {U : Fin k → Matrix ιB ιB ℂ} (hM : IsMeasurement M)
    (hU : ∀ j, U j ∈ unitaryGroup ιB ℂ) : (oneWay M U).Valid :=
  ⟨hM, fun j => ⟨by
    show ∑ _ : Fin 1, (U j)ᴴ * U j = 1
    rw [Fin.sum_univ_one]
    exact conjTranspose_mul_self_of_mem (hU j), fun _ => trivial⟩⟩

/-- **NC's construction (12.164)–(12.166)**: for invertible `ρ_ψ` and `λ_ψ ≺ λ_φ`, a protocol of Proposition 12.14's
form transforms `|ψ⟩` into `|φ⟩`. -/
theorem oneWay_of_majorized {ψ φ : ιA × ιB → ℂ} (hmaj : HMajorized (reducedA ψ) (reducedA φ))
    (hinv : IsUnit (reducedA ψ)) :
    ∃ (k : ℕ) (M : Fin k → Matrix ιA ιA ℂ) (U : Fin k → Matrix ιB ιB ℂ),
      IsMeasurement M ∧ (∀ j, U j ∈ unitaryGroup ιB ℂ) ∧ (oneWay M U).Ends ψ φ := by
  obtain ⟨hHψ, hHφ, h⟩ := hmaj
  obtain ⟨k, p, U, hp0, _, hU, hmix⟩ := unitary_mix_of_hmajorized hHψ hHφ h
  have hPψ := reducedA_posSemidef ψ
  have hPφ := reducedA_posSemidef φ
  set ρψ := reducedA ψ with hρψ
  set ρφ := reducedA φ with hρφ
  set R := cfc Real.sqrt ρψ with hRdef
  set Sφ := cfc Real.sqrt ρφ with hSdef
  have hR : Rᴴ = R := sqrt_conjTranspose hPψ
  have hRR : R * R = ρψ := sqrt_mul_sqrt hPψ
  have hS : Sφᴴ = Sφ := sqrt_conjTranspose hPφ
  have hSS : Sφ * Sφ = ρφ := sqrt_mul_sqrt hPφ
  have hdet : IsUnit R.det := by
    have h1 : IsUnit ρψ.det := (Matrix.isUnit_iff_isUnit_det _).1 hinv
    rw [← hRR, Matrix.det_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  set Ri := R⁻¹ with hRidef
  have hRiR : ∀ X : Matrix ιA ιA ℂ, Ri * (R * X) = X := fun X => by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdet, Matrix.one_mul]
  have hRRi : ∀ X : Matrix ιA ιA ℂ, R * (Ri * X) = X := fun X => by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hdet, Matrix.one_mul]
  have hRi : Riᴴ = Ri := by rw [hRidef, Matrix.conjTranspose_nonsing_inv, hR]
  have hUU : ∀ j (X : Matrix ιA ιA ℂ), (U j)ᴴ * (U j * X) = X := fun j X => by
    rw [← Matrix.mul_assoc, conjTranspose_mul_self_of_mem (hU j), Matrix.one_mul]
  -- (12.164): `M_j = √(p_j ρ_φ) U_j† ρ_ψ^{-1/2}`
  set M : Fin k → Matrix ιA ιA ℂ := fun j => ((Real.sqrt (p j) : ℝ) : ℂ) • (Sφ * (U j)ᴴ * Ri) with hMdef
  have hsq : ∀ j, ((Real.sqrt (p j) : ℝ) : ℂ) * star ((Real.sqrt (p j) : ℝ) : ℂ) = (p j : ℂ) := fun j => by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hp0 j)]
  have hsq' : ∀ j, star ((Real.sqrt (p j) : ℝ) : ℂ) * ((Real.sqrt (p j) : ℝ) : ℂ) = (p j : ℂ) := fun j => by
    rw [mul_comm, hsq]
  -- (12.165): the completeness relation
  have hterm : ∀ j, (M j)ᴴ * M j = Ri * ((p j : ℂ) • (U j * ρφ * (U j)ᴴ)) * Ri := fun j => by
    rw [← hSS]
    simp only [hMdef, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hRi, hS,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, Matrix.mul_assoc]
  have hRRi1 : R * Ri = 1 := Matrix.mul_nonsing_inv R hdet
  have hM : IsMeasurement M := by
    show ∑ j, (M j)ᴴ * M j = 1
    rw [Finset.sum_congr rfl fun j _ => hterm j, ← Finset.sum_mul, ← Finset.mul_sum, ← hmix, ← hRR]
    simp only [hRiR, hRRi1]
  -- (12.166): `M_j ρ_ψ M_j† = p_j ρ_φ`
  have hMρ : ∀ j, M j * ρψ * (M j)ᴴ = (p j : ℂ) • ρφ := fun j => by
    rw [← hRR, ← hSS]
    simp only [hMdef, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, hRi, hS,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq', Matrix.mul_assoc, hRiR, hRRi, hUU]
  -- Exercise 2.81: Bob's unitary
  have hW : ∀ j, ∃ W ∈ unitaryGroup ιB ℂ,
      coeff (((Real.sqrt (p j) : ℝ) : ℂ) • φ) = coeff (onA (M j) ψ) * W := fun j => by
    apply exists_unitary_of_mul_conjTranspose_eq
    rw [← reducedA_eq, ← reducedA_eq, reducedA_smul, reducedA_onA, hMρ j, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp0 j)]
  choose W hWU hWeq using hW
  refine ⟨k, M, fun j => (W j)ᵀ, hM, fun j => transpose_mem (hWU j), fun j _ =>
    ⟨((Real.sqrt (p j) : ℝ) : ℂ), ?_⟩⟩
  apply coeff_injective
  rw [coeff_onB, transpose_transpose, ← hWeq j]

end

/-- **NC Theorem 12.15, "if"**, for invertible `ρ_ψ`: an LOCC transformation, indeed one of Proposition 12.14's
form. -/
theorem theorem15Converse : Theorem15Converse.{u, v} := by
  intro ιA ιB _ _ _ _ ψ φ _ _ hmaj hinv
  obtain ⟨k, M, U, hM, hU, hends⟩ := oneWay_of_majorized hmaj hinv
  exact ⟨⟨oneWay M U, oneWay_valid hM hU, hends⟩, k, M, U, hM, hU, hends⟩

/-- **NC Proposition 12.14** for invertible `ρ_ψ`: "only if" followed by "if". -/
theorem proposition14 : Proposition14.{u, v} := by
  intro ιA ιB _ _ _ _ ψ φ hψ hφ hinv h
  exact (theorem15Converse ιA ιB ψ φ hψ hφ (theorem15 ιA ιB ψ φ hψ hφ h) hinv).2

end

end QCertBench.LOCC
