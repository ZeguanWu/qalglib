import QCertBench.AA.Reflect0

/-!
# AA: the iterate (BHMT Eq. (1)) and the program `Q^m 𝒜`

`iterate_proof : Iterate`: one round of the program has the operator `−𝒜 S₀ 𝒜⁻¹ S_χ`, and for a
unitary `𝒜` it is item `ROT2`'s `−R_ψ R_K`. `run_aaProgram`: the program `aaProgram n m` takes
`|0⟩` to `(−R_ψ R_K)^m ψ` with `ψ = 𝒜|0⟩`.
-/

namespace QCertBench.AA

open QCertBench.CIRCUIT QCertBench.Query Matrix
open scoped InnerProductSpace

noncomputable section

variable {n : ℕ}

/-! ## The calls -/

lemma eval_callA (U : Op n) (χ : Qubits n → Fin 2) : (callA n).eval (interp (boxes U χ)) = U :=
  embed_refl U

lemma eval_callAinv (U : Op n) (χ : Qubits n → Fin 2) :
    (callAinv n).eval (interp (boxes U χ)) = Uᴴ :=
  embed_refl Uᴴ

lemma eval_callChi (U : Op n) (χ : Qubits n → Fin 2) :
    (callChi n).eval (interp (boxes U χ)) = phaseOracle χ :=
  embed_refl (phaseOracle χ)

/-! ## One round and `m` rounds -/

/-- **BHMT Eq. (1)**: one round is `−𝒜 S₀ 𝒜⁻¹ S_χ`, for any matrix `U`. -/
theorem eval_iterProg (U : Op n) (χ : Qubits n → Fin 2) :
    (iterProg n).eval (boxes U χ) = -(U * refl0 n * Uᴴ * phaseOracle χ) := by
  rw [iterProg, Program.eval_append, Program.eval_append, Program.eval_ofCircuit, eval_zeroRefl]
  rw [Program.eval_cons, Program.eval_nil, one_mul, Program.eval_cons, Program.eval_cons,
    Program.eval_nil, one_mul, eval_callA, eval_callAinv, eval_callChi, refl0]
  noncomm_ring

theorem eval_aaProgram (U : Op n) (χ : Qubits n → Fin 2) (m : ℕ) :
    (aaProgram n m).eval (boxes U χ) = (iterProg n).eval (boxes U χ) ^ m * U := by
  rw [aaProgram, Program.eval_cons, Program.eval_flatten_replicate, eval_callA]

/-- For a unitary `U`, one round acts as item `ROT2`'s `iter`, `−R_ψ R_K`. -/
theorem act_iterProg {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2) :
    act ((iterProg n).eval (boxes U χ)) = ROT2.iter (goodSub χ) (act U (ket 0)) := by
  rw [eval_iterProg, act_neg, act_mul, act_conj_refl0 hU, act_phaseOracle, ROT2.iter]

/-- **`Iterate`**: BHMT Eq. (1) and the two reflections. -/
theorem iterate_proof : Iterate := fun _ U χ =>
  ⟨eval_iterProg U χ, act_phaseOracle χ, fun hU => ⟨act_conj_refl0 hU, act_iterProg hU χ⟩⟩

/-- The program `Q^m 𝒜` on `|0⟩`. -/
theorem run_aaProgram {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (χ : Qubits n → Fin 2)
    (m : ℕ) :
    (aaProgram n m).run (boxes U χ) (ket 0) =
      (ROT2.iter (goodSub χ) (act U (ket 0)) ^ m) (act U (ket 0)) := by
  rw [Program.run_eq, eval_aaProgram, act_mul_apply, act_pow, act_iterProg hU]

/-! ## Unitaries keep norms -/

lemma inner_act_unitary {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (φ ψ : State n) :
    ⟪act U φ, act U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, star_act,
    ← act_mul_apply, hUU, act_one, one_apply_eq_self]

lemma norm_act_unitary {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (φ : State n) :
    ‖act U φ‖ = ‖φ‖ := by
  have h := inner_act_unitary hU φ φ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h)

lemma norm_act_ket_zero {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) :
    ‖act U (ket 0)‖ = 1 := by
  rw [norm_act_unitary hU, norm_ket]

end

end QCertBench.AA
