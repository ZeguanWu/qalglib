import QCertBench.QETU.Circuit

/-!
# QETU: functions of a Hermitian `H`

With the spectral theorem `H = W Λ W*` (Mathlib's `eigenvectorUnitary` `W`), `specOp hH g` is
`W g(Λ) W*`. Then:
* `act_specOp`: if `Hv = μv` then `g(H)v = g(μ)v`, for every eigenvector `v` (not only the basis);
* `e^{−iH}`, `e^{iH}`, `F(cos(H/2))`, `F(cos H)` are `specOp` of `e^{−it}`, `e^{it}`,
  `F(cos(t/2))`, `F(cos t)` (Mathlib's `Matrix.exp_conj`, `exp_diagonal`, `cfc_eq`);
* `specOp g` is unitary when `|g| = 1` on the eigenvalues.
-/

namespace QCertBench.QETU

open Matrix Complex QCertBench.CIRCUIT Polynomial

noncomputable section

lemma mulVec_of_act {n : ℕ} {M : Op n} {v : State n} {c : ℂ} (h : act M v = c • v) :
    M *ᵥ WithLp.ofLp v = c • WithLp.ofLp v := by
  have h' := congrArg WithLp.ofLp h
  rwa [act_eq, WithLp.ofLp_smul] at h'

lemma act_of_mulVec {n : ℕ} {M : Op n} {v : State n} {c : ℂ}
    (h : M *ᵥ WithLp.ofLp v = c • WithLp.ofLp v) : act M v = c • v := by
  rw [act_eq, h, WithLp.toLp_smul, WithLp.toLp_ofLp]

lemma exp_mul_star (c : ℝ) : star (Complex.exp (c * I)) * Complex.exp (c * I) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  simp

variable {n : ℕ} {H : Op n} (hH : H.IsHermitian)
include hH

/-- The unitary `W` of eigenvectors (Mathlib's `eigenvectorUnitary`), as a matrix. -/
def eU : Op n :=
  (hH.eigenvectorUnitary : Op n)

/-- `W*`. -/
def eUs : Op n :=
  ((star hH.eigenvectorUnitary : Matrix.unitaryGroup (Qubits n) ℂ) : Op n)

/-- `W g(Λ) W*`. -/
def specOp (g : ℝ → ℂ) : Op n :=
  eU hH * diagonal (g ∘ hH.eigenvalues) * eUs hH

lemma eUs_mul_eU : eUs hH * eU hH = 1 :=
  Unitary.coe_star_mul_self _

lemma eU_mul_eUs : eU hH * eUs hH = 1 :=
  Unitary.coe_mul_star_self _

lemma eq_specOp : H = specOp hH RCLike.ofReal := by
  conv_lhs => rw [hH.spectral_theorem]
  rfl

/-! ## Eigenvectors -/

/-- **`g(H)v = g(μ)v` for every eigenvector `v`.** -/
theorem act_specOp (g : ℝ → ℂ) {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (specOp hH g) v = g μ • v := by
  apply act_of_mulVec
  have hv' := mulVec_of_act hv
  set w := eUs hH *ᵥ WithLp.ofLp v with hw
  have hDw : diagonal (RCLike.ofReal ∘ hH.eigenvalues) *ᵥ w = (μ : ℂ) • w := by
    have h2 : specOp hH RCLike.ofReal *ᵥ WithLp.ofLp v = (μ : ℂ) • WithLp.ofLp v := by
      rw [← eq_specOp hH]
      exact hv'
    have h1 : eUs hH *ᵥ (specOp hH RCLike.ofReal *ᵥ WithLp.ofLp v) = (μ : ℂ) • w := by
      rw [h2, mulVec_smul]
    rw [specOp, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (eUs hH) (eU hH),
      eUs_mul_eU, one_mulVec] at h1
    exact h1
  have hgw : diagonal (g ∘ hH.eigenvalues) *ᵥ w = g μ • w := by
    funext j
    have hj := congrFun hDw j
    simp only [mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at hj ⊢
    by_cases hw0 : w j = 0
    · rw [hw0, mul_zero, mul_zero]
    · have hc : (RCLike.ofReal (hH.eigenvalues j) : ℂ) = (μ : ℂ) := mul_right_cancel₀ hw0 hj
      have hr : hH.eigenvalues j = μ := by
        have := congrArg Complex.re hc
        simpa using this
      rw [hr]
  rw [specOp, ← mulVec_mulVec, ← mulVec_mulVec, ← hw, hgw, mulVec_smul, hw, mulVec_mulVec,
    eU_mul_eUs, one_mulVec]

/-! ## Products, adjoints, unitarity -/

lemma specOp_mul (g h : ℝ → ℂ) : specOp hH g * specOp hH h = specOp hH (fun t => g t * h t) := by
  rw [specOp, specOp, specOp]
  calc eU hH * diagonal (g ∘ hH.eigenvalues) * eUs hH * (eU hH * diagonal (h ∘ hH.eigenvalues) * eUs hH)
      = eU hH * diagonal (g ∘ hH.eigenvalues) * (eUs hH * eU hH) * diagonal (h ∘ hH.eigenvalues) *
          eUs hH := by simp only [mul_assoc]
    _ = _ := by
        rw [eUs_mul_eU, mul_one, mul_assoc (eU hH), diagonal_mul_diagonal]
        rfl

lemma eU_conjTranspose : (eU hH)ᴴ = eUs hH := by
  rw [eU, eUs, ← star_eq_conjTranspose, Unitary.coe_star]

lemma eUs_conjTranspose : (eUs hH)ᴴ = eU hH := by
  rw [← eU_conjTranspose, conjTranspose_conjTranspose]

lemma specOp_conjTranspose (g : ℝ → ℂ) : (specOp hH g)ᴴ = specOp hH (fun t => star (g t)) := by
  rw [specOp, specOp, conjTranspose_mul, conjTranspose_mul, eU_conjTranspose, eUs_conjTranspose,
    diagonal_conjTranspose, mul_assoc]
  rfl

lemma specOp_one : specOp hH (fun _ => 1) = 1 := by
  rw [specOp, show ((fun _ : ℝ => (1 : ℂ)) ∘ hH.eigenvalues) = fun _ => 1 from rfl, diagonal_one,
    mul_one, eU_mul_eUs]

lemma specOp_mem_unitaryGroup (g : ℝ → ℂ) (hg : ∀ t, star (g t) * g t = 1) :
    specOp hH g ∈ unitaryGroup (Qubits n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, specOp_conjTranspose, specOp_mul]
  simp only [hg]
  exact specOp_one hH

/-! ## `e^{∓iH}` and the functional calculus -/

lemma eU_isUnit : IsUnit (eU hH) :=
  ⟨⟨eU hH, eUs hH, eU_mul_eUs hH, eUs_mul_eU hH⟩, rfl⟩

lemma eU_inv : (eU hH)⁻¹ = eUs hH :=
  Matrix.inv_eq_right_inv (eU_mul_eUs hH)

lemma exp_smul_eq (c : ℂ) :
    NormedSpace.exp (c • H) = specOp hH (fun t => Complex.exp (c * (t : ℂ))) := by
  conv_lhs => rw [eq_specOp hH, specOp]
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul, ← eU_inv, Matrix.exp_conj _ _ (eU_isUnit hH),
    Matrix.exp_diagonal, Pi.exp_def, eU_inv, specOp]
  congr 2
  funext j
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
  rfl

lemma evolution_eq : evolution H = specOp hH (fun t => Complex.exp (-I * (t : ℂ))) := by
  rw [evolution, ← neg_smul, exp_smul_eq]

lemma expI_eq : NormedSpace.exp (I • H) = specOp hH (fun t => Complex.exp (I * (t : ℂ))) :=
  exp_smul_eq hH I

lemma evolution_mem_unitaryGroup : evolution H ∈ unitaryGroup (Qubits n) ℂ := by
  rw [evolution_eq hH]
  refine specOp_mem_unitaryGroup hH _ fun t => ?_
  have := exp_mul_star (-t)
  rwa [show (-I * (t : ℂ)) = ((-t : ℝ) : ℂ) * I by push_cast; ring]

lemma expI_mem_unitaryGroup : NormedSpace.exp (I • H) ∈ unitaryGroup (Qubits n) ℂ := by
  rw [expI_eq hH]
  refine specOp_mem_unitaryGroup hH _ fun t => ?_
  have := exp_mul_star t
  rwa [show (I * (t : ℂ)) = (t : ℂ) * I by ring]

lemma act_evolution {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (evolution H) v = Complex.exp (-(μ * I)) • v := by
  rw [evolution_eq hH, act_specOp hH _ hv]
  congr 2
  ring

lemma act_evolution_conjTranspose {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (evolution H)ᴴ v = Complex.exp (μ * I) • v := by
  rw [evolution_eq hH, specOp_conjTranspose, act_specOp hH _ hv, Complex.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I]
  congr 2
  ring

lemma act_expI {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (NormedSpace.exp (I • H)) v = Complex.exp (μ * I) • v := by
  rw [expI_eq hH, act_specOp hH _ hv]
  congr 2
  ring

lemma act_expI_conjTranspose {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (NormedSpace.exp (I • H))ᴴ v = Complex.exp (-(μ * I)) • v := by
  rw [expI_eq hH, specOp_conjTranspose, act_specOp hH _ hv, Complex.star_def,
    ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  ring

lemma cfc_eq_specOp (f : ℝ → ℝ) : cfc f H = specOp hH (RCLike.ofReal ∘ f) := by
  rw [hH.cfc_eq]
  rfl

lemma act_cfc (f : ℝ → ℝ) {μ : ℝ} {v : State n} (hv : act H v = (μ : ℂ) • v) :
    act (cfc f H) v = ((f μ : ℝ) : ℂ) • v := by
  rw [cfc_eq_specOp hH, act_specOp hH _ hv]
  rfl

end

end QCertBench.QETU
