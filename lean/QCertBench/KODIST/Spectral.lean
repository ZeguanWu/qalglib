import QCertBench.KODIST.Eigen

/-!
# KODIST: orthogonal eigendecompositions of a unitary

KO §3.4 decomposes `|1⟩` along the eigenvectors of the unitary `𝒰` (the spectral theorem for
normal operators). Mathlib has the joint eigenspaces of two commuting symmetric operators
(`LinearMap.IsSymmetric.directSum_isInternal_of_commute`); for a unitary `U` we take
`A = (U + U†)/2` and `B = (U − U†)/(2i)`, so that `U = A + iB`, and a joint eigenvector with
eigenvalues `(β, α)` of `(A, B)` is an eigenvector of `U` with eigenvalue `β + iα`, of modulus `1`.

`exists_eigenDecomp`: every vector is a finite sum of mutually orthogonal eigenvectors of `U`,
`U u_i = e^{iθ_i} u_i` with `−π < θ_i ≤ π` (KO Notation 3.4).
-/

namespace QCertBench.KODIST

open QCertBench.CIRCUIT Matrix Module.End
open scoped InnerProductSpace ComplexConjugate

noncomputable section

/-- **An orthogonal eigendecomposition for a unitary.** -/
theorem exists_eigenDecomp {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ)
    (v : State n) :
    ∃ (s : Finset (ℂ × ℂ)) (u : ℂ × ℂ → State n) (θ : ℂ × ℂ → ℝ),
      (∀ i ∈ s, act U (u i) = Complex.exp ((θ i : ℂ) * Complex.I) • u i) ∧
      (∀ i ∈ s, -Real.pi < θ i ∧ θ i ≤ Real.pi) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪u i, u j⟫_ℂ = 0) ∧
      ∑ i ∈ s, u i = v := by
  have hUU : U * Uᴴ = 1 := (mem_unitaryGroup_iff).1 hU
  have hUdU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff').1 hU
  have h1 : ∀ x, act U (act Uᴴ x) = x := fun x => by
    rw [← act_mul_apply, hUU, act_one_apply]
  have h2 : ∀ x, act Uᴴ (act U x) = x := fun x => by
    rw [← act_mul_apply, hUdU, act_one_apply]
  have hadj : ∀ x y, ⟪act Uᴴ x, y⟫_ℂ = ⟪x, act U y⟫_ℂ := by
    intro x y
    rw [← star_act, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hadj' : ∀ x y, ⟪act U x, y⟫_ℂ = ⟪x, act Uᴴ y⟫_ℂ := by
    intro x y
    rw [← inner_conj_symm, ← hadj, inner_conj_symm]
  let T : State n →ₗ[ℂ] State n := (act U).toLinearMap
  let Td : State n →ₗ[ℂ] State n := (act Uᴴ).toLinearMap
  let A : State n →ₗ[ℂ] State n := (1 / 2 : ℂ) • (T + Td)
  let B : State n →ₗ[ℂ] State n := (-Complex.I / 2) • (T - Td)
  have hA_apply : ∀ x, A x = (1 / 2 : ℂ) • (act U x + act Uᴴ x) := fun x => rfl
  have hB_apply : ∀ x, B x = (-Complex.I / 2) • (act U x - act Uᴴ x) := fun x => rfl
  have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ 2
  have hA : A.IsSymmetric := by
    intro x y
    rw [hA_apply, hA_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hadj, hadj']
    have hc : conj (1 / 2 : ℂ) = 1 / 2 := by simp [h2c]
    rw [hc]
    ring
  have hB : B.IsSymmetric := by
    intro x y
    rw [hB_apply, hB_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      hadj, hadj']
    have hc : conj (-Complex.I / 2 : ℂ) = Complex.I / 2 := by simp [map_div₀, h2c]
    rw [hc]
    ring
  have hAB : Commute A B := by
    refine LinearMap.ext fun x => ?_
    show A (B x) = B (A x)
    simp only [hA_apply, hB_apply, map_smul, map_add, map_sub, h1, h2]
    module
  have hTAB : ∀ x, act U x = A x + Complex.I • B x := by
    intro x
    rw [hA_apply, hB_apply, smul_smul]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      have := Complex.I_mul_I
      linear_combination (-1 / 2 : ℂ) * this
    rw [hI]
    module
  have hint := LinearMap.IsSymmetric.directSum_isInternal_of_commute hA hB hAB
  have hv : v ∈ ⨆ i : ℂ × ℂ, eigenspace A i.2 ⊓ eigenspace B i.1 := by
    rw [hint.submodule_iSup_eq_top]
    exact Submodule.mem_top
  obtain ⟨f, hf, hfv⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).1 hv
  have hOF := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA hB
  refine ⟨f.support, fun i => f i, fun i => Complex.arg (i.2 + Complex.I * i.1), ?_, ?_, ?_, hfv⟩
  · intro i hi
    have hfi := hf i
    rw [Submodule.mem_inf, mem_eigenspace_iff, mem_eigenspace_iff] at hfi
    have hTi : act U (f i) = (i.2 + Complex.I * i.1) • f i := by
      rw [hTAB, hfi.1, hfi.2, smul_smul, add_smul]
    have hne : f i ≠ 0 := Finsupp.mem_support_iff.1 hi
    have hnorm : ‖i.2 + Complex.I * i.1‖ = 1 := by
      have h := AA.norm_act_unitary hU (f i)
      rw [hTi, norm_smul] at h
      have hpos : ‖f i‖ ≠ 0 := norm_ne_zero_iff.2 hne
      exact mul_right_cancel₀ hpos (h.trans (one_mul _).symm)
    have he := Complex.norm_mul_exp_arg_mul_I (i.2 + Complex.I * i.1)
    rw [hnorm, Complex.ofReal_one, one_mul] at he
    show act U (f i) = Complex.exp ((Complex.arg (i.2 + Complex.I * i.1) : ℂ) * Complex.I) • f i
    rw [hTi, he]
  · intro i _
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  · intro i _ j _ hij
    exact hOF hij ⟨f i, hf i⟩ ⟨f j, hf j⟩

end

end QCertBench.KODIST
