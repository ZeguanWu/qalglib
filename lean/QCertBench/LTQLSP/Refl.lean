import QCertBench.LTQLSP.Spectral
import QCertBench.AE.Program
import QCertBench.BEPROD.Main
import QCertBench.QUBSIM.Program

/-!
# LTQLSP: block-encoding tools (Appendix A)

Operator-level facts behind `QbEnc` and `H1Enc`:
* `block_kron`: the block of `M ⊗ W` over one ancilla is `M₀₀ W`;
* `reflOp V = H₀ (I ⊗ V) Z₀ C(2|0⟩⟨0| − I) (I ⊗ V†) H₀` has block `I − |β⟩⟨β|` with `β = V|0⟩` (`block_reflOp`):
  LT20's Figure A1 with `|q⟩ = |+⟩` for `Q_β = (S_β + I)/2`, `S_β = V S₀ V†`, with item `AE`'s controlled
  `2|0⟩⟨0| − I` (that is `−S₀`) and a `Z` on the ancilla for the sign;
* `H1_eq_D`: `H₁ = D(σ_x ⊗ A)D` with `D = I − |1⟩|b⟩⟨1|⟨b|`, Appendix A's factorization of `H₁`.
-/

namespace QCertBench.LTQLSP

open Matrix Set QCertBench.CIRCUIT QCertBench.BLOCKENC QCertBench.StatePrep
open QCertBench.DENSITY (kron ketbra kron_apply kron_mul_kron kron_conjTranspose kron_one_one)
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

variable {n : ℕ}

/-! ### Blocks of Kronecker products -/

theorem block_kron {s : ℕ} (M : Op 1) (W : Op s) : block (kron M W) = M 0 0 • W := by
  ext y y'
  rw [block_apply, kron_apply, Matrix.smul_apply, smul_eq_mul]

theorem block_add {a s : ℕ} (U V : Op (a + s)) : block (U + V) = block U + block V := by
  rw [block, block, block, Matrix.mul_add, Matrix.add_mul]

theorem op1_zero_zero (M : Matrix (Fin 2) (Fin 2) ℂ) : op1 M 0 0 = M 0 0 := by
  rw [EIGFILTER.zero_qubits_one, op1_apply]

theorem proj0_eq : proj (![0] : Qubits 1) = op1 !![1, 0; 0, 0] := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y]
  generalize x 0 = a
  generalize y 0 = c
  rw [op1_apply, proj]
  fin_cases a <;> fin_cases c <;> simp

theorem proj1_eq : proj (![1] : Qubits 1) = op1 !![0, 0; 0, 1] := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y]
  generalize x 0 = a
  generalize y 0 = c
  rw [op1_apply, proj]
  fin_cases a <;> fin_cases c <;> simp

theorem controlled_eq_kron {k : ℕ} (U : Op k) :
    controlled U = kron (proj ![0]) 1 + kron (proj ![1]) U := by
  ext x y
  simp [controlled_eq, kron]

theorem hadamard_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `(HZ|0⟩⟨0|H)₀₀ = 1/2`. -/
theorem entry0 : (op1 hadamardMat * op1 (phaseMat Real.pi) * proj ![0] * op1 hadamardMat) 0 0 = 1 / 2 := by
  rw [proj0_eq, ← op1_mul, ← op1_mul, ← op1_mul, op1_zero_zero]
  simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat, phaseMat, hadamard_sq]

/-- `(HZ|1⟩⟨1|H)₀₀ = −1/2`. -/
theorem entry1 : (op1 hadamardMat * op1 (phaseMat Real.pi) * proj ![1] * op1 hadamardMat) 0 0 = -(1 / 2) := by
  rw [proj1_eq, ← op1_mul, ← op1_mul, ← op1_mul, op1_zero_zero]
  simp [Matrix.mul_apply, Fin.sum_univ_two, hadamardMat, phaseMat, Complex.exp_pi_mul_I, hadamard_sq]

/-! ### The reflection encoding -/

/-- `H₀ (I ⊗ V) Z₀ C(2|0⟩⟨0| − I) (I ⊗ V†) H₀` on `1 + N` qubits. -/
def reflOp {N : ℕ} (V : Op N) : Op (1 + N) :=
  kron (op1 hadamardMat) 1 * kron 1 V * kron (op1 (phaseMat Real.pi)) 1 *
    controlled ((2 : ℂ) • proj 0 - 1) * kron 1 Vᴴ * kron (op1 hadamardMat) 1

theorem mul_proj0_mul {N : ℕ} (V : Op N) : V * proj 0 * Vᴴ = ketbra (act V (ket 0)) := by
  ext x y
  rw [Matrix.mul_apply]
  simp [Matrix.mul_apply, proj, Matrix.single_apply, DENSITY.ketbra_apply, act_ket, ite_and,
    Finset.sum_ite_eq]

/-- **The block of the reflection encoding**: `I − |β⟩⟨β|`, `β = V|0⟩`, for unitary `V`. -/
theorem block_reflOp {N : ℕ} {V : Op N} (hV : V * Vᴴ = 1) :
    block (reflOp V) = 1 - ketbra (act V (ket 0)) := by
  have hR : V * ((2 : ℂ) • proj 0 - 1) * Vᴴ = (2 : ℂ) • ketbra (act V (ket 0)) - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV, Matrix.mul_smul, Matrix.smul_mul,
      mul_proj0_mul]
  rw [reflOp, controlled_eq_kron]
  simp only [Matrix.mul_add, Matrix.add_mul, kron_mul_kron, Matrix.mul_one, Matrix.one_mul]
  rw [block_add, block_kron, block_kron, entry0, entry1, hV, hR]
  module

theorem reflOp_mem {N : ℕ} {V : Op N} (hV : V ∈ unitaryGroup (Qubits N) ℂ) :
    reflOp V ∈ unitaryGroup (Qubits (1 + N)) ℂ := by
  have hk : ∀ (A : Op 1), A ∈ unitaryGroup (Qubits 1) ℂ → kron A (1 : Op N) ∈ unitaryGroup (Qubits (1 + N)) ℂ :=
    fun A hA => by
      rw [← DENSITY.embed_castAddEmb_eq_kron]
      exact embed_mem_unitaryGroup _ hA
  have hk' : ∀ (B : Op N), B ∈ unitaryGroup (Qubits N) ℂ → kron (1 : Op 1) B ∈ unitaryGroup (Qubits (1 + N)) ℂ :=
    fun B hB => by
      rw [← DENSITY.embed_natAddEmb_eq_kron]
      exact embed_mem_unitaryGroup _ hB
  have hH := (gate_mat_mem_unitaryGroup_and_adjoint Gate.H).1
  have hZ := (gate_mat_mem_unitaryGroup_and_adjoint (Gate.phase Real.pi)).1
  have hC : controlled ((2 : ℂ) • proj (0 : Qubits N) - 1) ∈ unitaryGroup (Qubits (1 + N)) ℂ := by
    rw [← AE.eval_ctrlZeroRefl]
    exact Circuit.eval_mem_unitaryGroup _ (fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1) _
  have hVs : Vᴴ ∈ unitaryGroup (Qubits N) ℂ := by
    rw [← star_eq_conjTranspose]
    exact Unitary.star_mem hV
  unfold reflOp
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hk _ hH) (hk' _ hV)) (hk _ hZ)) hC) (hk' _ hVs)) (hk _ hH)

/-! ### `H₁ = D(σ_x ⊗ A)D` -/

theorem act_kron_parts (M : Op n) (u v : State n) :
    act (kron (op1 pauliXMat) M) (tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v) =
      tensor (ket 0) (act M v) + tensor (ket 1) (act M u) := by
  rw [map_add, act_kron, act_kron, pauliX_eq, act_add, _root_.add_apply, _root_.add_apply,
    act_sigmaPlus_ket0, act_sigmaMinus_ket0, act_sigmaPlus_ket1, act_sigmaMinus_ket1, zero_add, add_zero]
  exact add_comm _ _

/-- `D = I − |1⟩|b⟩⟨1|⟨b|`. -/
def Dop (b : State n) : Op (1 + n) :=
  1 - ketbra (tensor (ket (1 : Qubits 1)) b)

theorem act_Dop (b u v : State n) :
    act (Dop b) (tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v) =
      tensor (ket 0) u + tensor (ket 1) (act (Qb b) v) := by
  have e : act (Dop b) (tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v) =
      (tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v) -
        ⟪tensor (ket (1 : Qubits 1)) b, tensor (ket (0 : Qubits 1)) u + tensor (ket 1) v⟫_ℂ •
          tensor (ket 1) b := by
    show Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Qubits (1 + n)) (1 - ketbra _) _ = _
    rw [map_sub, map_one]
    show _ - act (ketbra _) _ = _
    rw [act_ketbra]
    rfl
  rw [e, inner_add_right, QLSP.inner_tensor, QLSP.inner_tensor, inner_self_one (norm_ket _), one_mul,
    inner_eq_zero_symm.1 inner_ket0_ket1, zero_mul, zero_add, act_Qb, tensor_sub_right', tensor_smul_right]
  abel
where
  tensor_sub_right' (u : State 1) (x y : State n) : tensor u (x - y) = tensor u x - tensor u y := by
    ext z
    simp [tensor_apply, mul_sub]

theorem H1_eq_D (A : Op n) (b : State n) : H1 A b = Dop b * kron (op1 pauliXMat) A * Dop b := by
  apply Matrix.toEuclideanCLM.injective
  apply ContinuousLinearMap.ext
  intro ψ
  change act (H1 A b) ψ = act (Dop b * kron (op1 pauliXMat) A * Dop b) ψ
  rw [act_mul, act_mul, H1_eq, decomp ψ, act_Hgen]
  change _ = act (Dop b) (act (kron (op1 pauliXMat) A) (act (Dop b) _))
  rw [act_Dop, act_kron_parts, act_Dop, act_mul, act_mul]
  rfl

end

end QCertBench.LTQLSP
