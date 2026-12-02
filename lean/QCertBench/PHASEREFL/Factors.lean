import QCertBench.PHASEREFL.Basic

/-!
# PHASEREFL: the phase operators at `π` and the factorization of `Q`

`generalizes_proof : Generalizes E`: at `ϕ = φ = π` the phase operators are item `AA`'s `S_χ`, `S₀`
and one round of `Q`, and item `ROT2`'s reflections and iterate; YLC's `G(±π, ±π)` is `−R_s R_t`.
`factors_proof : Factors E`: on qubits, `S_χ(φ) = I + (e^{iφ} − 1)P_K` and, for a unitary `𝒜`,
`𝒜 S₀(ϕ) 𝒜† = I + (e^{iϕ} − 1)|ψ⟩⟨ψ|` with `ψ = 𝒜|0⟩` (the conjugation step of block `refl`).
-/

namespace QCertBench.PHASEREFL

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

lemma act_add (U V : Op n) : act (U + V) = act U + act V :=
  map_add (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits n)) U V

/-! ## The qubit operators as formulas -/

/-- `S_χ(φ) = I + (e^{iφ} − 1)·diag(χ)`. -/
lemma phaseChi_eq (χ : Qubits n → Fin 2) (φ : ℝ) :
    phaseChi χ φ = 1 + (expI φ - 1) • AA.goodMat χ := by
  ext x y
  by_cases h : x = y
  · subst h
    by_cases hx : χ x = 1 <;> simp [phaseChi, AA.goodMat, hx]
  · simp [phaseChi, AA.goodMat, h]

/-- `S₀(ϕ) = I + (e^{iϕ} − 1)|0⟩⟨0|`. -/
lemma phaseZero_eq (n : ℕ) (φ₀ : ℝ) : phaseZero n φ₀ = 1 + (expI φ₀ - 1) • proj 0 := by
  ext x y
  by_cases h : x = y
  · subst h
    by_cases hx : x = 0
    · subst hx
      simp [phaseZero, proj]
    · simp [phaseZero, proj, hx, Matrix.single_apply]
      intro h0
      exact absurd h0.symm hx
  · simp [phaseZero, proj, h, Matrix.single_apply]
    intros
    simp_all

/-- `S_χ(φ)` is `I + (e^{iφ} − 1)P_K` for the good subspace `K`. -/
theorem act_phaseChi (χ : Qubits n → Fin 2) (φ : ℝ) :
    act (phaseChi χ φ) = phaseSub (AA.goodSub χ) φ := by
  rw [phaseChi_eq, act_add, act_one, act_smul, phaseSub, AA.starProjection_goodSub]

/-- For a unitary `𝒜`, `𝒜 S₀(ϕ) 𝒜† = I + (e^{iϕ} − 1)|ψ⟩⟨ψ|` with `ψ = 𝒜|0⟩`. -/
theorem act_conj_phaseZero {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (φ₀ : ℝ) :
    act (U * phaseZero n φ₀ * Uᴴ) = phaseState (act U (ket 0)) φ₀ := by
  have hUU : U * Uᴴ = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.1 hU
  have h : U * phaseZero n φ₀ * Uᴴ = 1 + (expI φ₀ - 1) • (U * proj 0 * Uᴴ) := by
    rw [phaseZero_eq, mul_add, add_mul, mul_one, hUU, mul_smul_comm, smul_mul_assoc]
  refine ContinuousLinearMap.ext fun φ => ?_
  rw [phaseState_apply, h, act_add, act_one, act_smul, _root_.add_apply, one_apply_eq_self,
    _root_.smul_apply, act_mul, act_mul]
  change φ + (expI φ₀ - 1) • act U (act (proj 0) (act Uᴴ φ)) = _
  rw [AA.act_proj, map_smul, ← AA.inner_ket_left, ← star_act, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- For a unitary `𝒜`, `Q(𝒜, χ, ϕ, φ)` acts as `phaseIter K ψ ϕ φ`. -/
theorem act_genQ {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (φ₀ φ : ℝ) :
    act (genQ U χ φ₀ φ) = phaseIter (AA.goodSub χ) (act U (ket 0)) φ₀ φ := by
  rw [genQ, AA.act_neg, act_mul, act_conj_phaseZero hU, act_phaseChi, phaseIter]

/-! ## At `π` -/

lemma phaseChi_pi (χ : Qubits n → Fin 2) : phaseChi χ Real.pi = phaseOracle χ := by
  unfold phaseChi phaseOracle
  congr 1
  funext x
  rw [expI_pi]
  rcases Fin.exists_fin_two.mp ⟨χ x, rfl⟩ with h | h <;> simp [h]

lemma phaseZero_pi (n : ℕ) : phaseZero n Real.pi = AA.refl0 n := by
  rw [phaseZero_eq, expI_pi, AA.refl0]
  module

lemma genQ_pi (U : Op n) (χ : Qubits n → Fin 2) :
    genQ U χ Real.pi Real.pi = (AA.iterProg n).eval (AA.boxes U χ) := by
  rw [AA.eval_iterProg, genQ, phaseZero_pi, phaseChi_pi]

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma phaseSub_pi (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    phaseSub K Real.pi = ROT2.reflSub K := by
  rw [phaseSub, ROT2.reflSub, expI_pi]
  module

lemma phaseState_pi (ψ : E) : phaseState ψ Real.pi = ROT2.reflState ψ := by
  rw [phaseState, ROT2.reflState, expI_pi]
  module

lemma phaseIter_pi (K : Submodule ℂ E) [K.HasOrthogonalProjection] (ψ : E) :
    phaseIter K ψ Real.pi Real.pi = ROT2.iter K ψ := by
  rw [phaseIter, ROT2.iter, phaseSub_pi, phaseState_pi]

lemma ylcG_pi (s t : E) {α β : ℝ} (hα : α = Real.pi ∨ α = -Real.pi)
    (hβ : β = Real.pi ∨ β = -Real.pi) :
    ylcG s t α β = -(ROT2.reflState s * ROT2.reflState t) := by
  have hα' : -α = Real.pi ∨ -α = -Real.pi := by
    rcases hα with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg _)
  have h1 : ylcSs s α = ROT2.reflState s := by
    rw [ylcSs, ROT2.reflState, expI_pi_or hα']
    module
  have h2 : ylcSt t β = ROT2.reflState t := by
    rw [ylcSt, ROT2.reflState, expI_pi_or hβ]
    module
  rw [ylcG, h1, h2]

end Abstract

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **`Generalizes`**. -/
theorem generalizes_proof : Generalizes E :=
  ⟨fun n U χ => ⟨phaseChi_pi χ, phaseZero_pi n, genQ_pi U χ⟩,
    fun K _ ψ => ⟨phaseSub_pi K, phaseState_pi ψ, phaseIter_pi K ψ⟩,
    fun s t _ _ hα hβ => ylcG_pi s t hα hβ⟩

/-- **`Factors`**. -/
theorem factors_proof : Factors E :=
  ⟨fun _ χ φ => act_phaseChi χ φ,
    fun _ _ χ φ₀ φ hU => ⟨act_conj_phaseZero hU φ₀, act_genQ hU χ φ₀ φ⟩,
    fun s t α β => ⟨ylcSs_eq s α, ylcSt_eq t β⟩⟩

end

end QCertBench.PHASEREFL
