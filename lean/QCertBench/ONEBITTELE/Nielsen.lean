import QCertBench.ONEBITTELE.Basic

/-!
# ONEBITTELE: Nielsen's one-bit teleportation (Nie06 §3.2, Eqs. (11)–(12))

Proves `CZAction` and `ZRotation` (the gates of Nie06 Eqs. (5), (8)) and `Nielsen11`, `Nielsen12`,
by Nielsen's own route (p. 7):

* Eq. (11): with `|ψ⟩ = α|0⟩ + β|1⟩`, the controlled-phase gate gives `α|0⟩|+⟩ + β|1⟩|−⟩` and `H` on
  qubit 1 gives `α|++⟩ + β|−−⟩` (`nielsen11_state`), which is `(|0⟩ ⊗ H|ψ⟩ + |1⟩ ⊗ XH|ψ⟩)/√2`
  (`nielsen11_state'`); measuring qubit 1 then gives each `m` with probability `1/2` and leaves
  `|m⟩ ⊗ X^m H|ψ⟩` (CIRCUIT's Born rule; `nielsen11_meas`).
* Eq. (12): `Z_θ` on qubit 1 commutes with the controlled-phase gate (`zrot_cz_comm`), so the
  circuit gives what Eq. (11)'s gives on `Z_θ|ψ⟩` (`nielsen12Op_eq`), a unit vector.
-/

namespace QCertBench.ONEBITTELE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-! ## The gates (Nie06 Eqs. (5), (8)) -/

theorem cz_action : CZAction := by
  refine ⟨fun x y => ?_, ?_⟩
  · rw [vec2_eq_append, ← tensor_ket]
    have h := act_controlled_tensor Z.mat x (ket ![y])
    rw [show act CZ.mat (tensor (ket ![x]) (ket ![y])) = _ from h, zpow_ket, tensor_smul_right,
      Nat.mul_comm]
  · apply op_ext
    intro a b
    rw [act_CZ10, act_CZ01, zpow_ket, zpow_ket, tensor_smul_left, tensor_smul_right, Nat.mul_comm]

theorem z_rotation : ZRotation := by
  refine ⟨?_, fun θ => ⟨?_, zRotMat_eq_smul_phaseMat θ⟩⟩
  · show op1 (phaseMat Real.pi) = op1 pauliZMat
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseMat, pauliZMat]
  · rw [zRotMat_eq_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-! ## Eq. (11) -/

lemma eval_nielsen11 :
    Circuit.eval gm nielsen11 = embed wire0 Gate.H.mat * embed wires01 CZ.mat := by
  show 1 * embed wire0 Gate.H.mat * embed wires01 CZ.mat = _
  rw [one_mul]

/-- Nie06 p. 7: "the state after the controlled-phase and Hadamard gates is `α|++⟩ + β|−−⟩`". -/
lemma nielsen11_state (ψ : State 1) :
    act (Circuit.eval gm nielsen11) (tensor ψ plus) =
      ψ ![0] • tensor plus plus + ψ ![1] • tensor minus minus := by
  rw [eval_nielsen11, act_mul_apply']
  conv_lhs => rw [qubit_decomp ψ]
  simp only [tensor_add_left, tensor_smul_left, map_add, map_smul, act_CZ01, act_wire0]
  simp [act_one_apply, pauliZ_plus, hadamard_ket0, hadamard_ket1]

lemma act_hadamard (ψ : State 1) : act Gate.H.mat ψ = ψ ![0] • plus + ψ ![1] • minus := by
  conv_lhs => rw [qubit_decomp ψ]
  rw [map_add, map_smul, map_smul, hadamard_ket0, hadamard_ket1]

/-- Nie06 p. 7: "This state may be re-expressed as `(|0⟩ ⊗ H|ψ⟩ + |1⟩ ⊗ XH|ψ⟩)/√2`". -/
lemma nielsen11_state' (ψ : State 1) :
    ψ ![0] • tensor plus plus + ψ ![1] • tensor minus minus =
      isq • (tensor (ket ![0]) (act Gate.H.mat ψ) +
        tensor (ket ![1]) (act (Gate.X.mat * Gate.H.mat) ψ)) := by
  rw [act_mul_apply', act_hadamard, map_add, map_smul, map_smul, pauliX_plus, pauliX_minus]
  simp only [plus, minus, tensor_add_left, tensor_add_right, tensor_sub_left, tensor_sub_right,
    tensor_smul_left, tensor_smul_right, tensor_neg_right, smul_add, smul_sub, smul_neg]
  module

lemma xh_unitary (m : Fin 2) :
    Gate.X.mat ^ (m : ℕ) * Gate.H.mat ∈ unitaryGroup (Qubits 1) ℂ :=
  Submonoid.mul_mem _ (Submonoid.pow_mem _ xm_unitary _) hm_unitary

/-- Nie06 Eq. (11): measuring qubit 1 gives each outcome with probability `1/2` and leaves
`|m⟩ ⊗ X^m H|ψ⟩`. -/
lemma nielsen11_meas (ψ : State 1) (hψ : ‖ψ‖ = 1) (m : Fin 2) :
    prob (measProj wire0) (act (Circuit.eval gm nielsen11) (tensor ψ plus)) ![m] = 1 / 2 ∧
      post (measProj wire0) (act (Circuit.eval gm nielsen11) (tensor ψ plus)) ![m] =
        tensor (ket ![m]) (act (Gate.X.mat ^ (m : ℕ) * Gate.H.mat) ψ) := by
  rw [nielsen11_state, nielsen11_state']
  apply prob_post_isq
  · rw [norm_tensor, norm_ket, one_mul, norm_act_of_mem (xh_unitary m), hψ]
  · rw [map_smul, map_add, measProj_wire0, measProj_wire0]
    fin_cases m <;> simp

theorem nielsen11_claim : Nielsen11 :=
  fun ψ => ⟨nielsen11_state ψ, (nielsen11_state ψ).trans (nielsen11_state' ψ),
    fun hψ m => nielsen11_meas ψ hψ m⟩

/-! ## Eq. (12) -/

/-- Nie06 p. 7: "`Z_θ` commutes with the controlled-phase gate". -/
lemma zrot_cz_comm (θ : ℝ) :
    embed wire0 (op1 (zRotMat θ)) * embed wires01 CZ.mat =
      embed wires01 CZ.mat * embed wire0 (op1 (zRotMat θ)) := by
  apply op_ext
  intro a b
  simp only [act_mul_apply', act_CZ01, act_wire0, zrot_ket, tensor_smul_left, map_smul]

/-- Nie06 p. 7: the output of Eq. (12)'s circuit "is the same as would have been output from the
circuit in Equation (11) had `Z_θ|ψ⟩` been input". -/
lemma nielsen12Op_eq (θ : ℝ) :
    nielsen12Op θ = Circuit.eval gm nielsen11 * embed wire0 (op1 (zRotMat θ)) := by
  rw [nielsen12Op, eval_nielsen11, op1_mul, embed_mul, mul_assoc, zrot_cz_comm, ← mul_assoc]
  rfl

lemma nielsen12_state (θ : ℝ) (ψ : State 1) :
    act (nielsen12Op θ) (tensor ψ plus) =
      act (Circuit.eval gm nielsen11) (tensor (act (op1 (zRotMat θ)) ψ) plus) := by
  rw [nielsen12Op_eq, act_mul_apply', act_wire0]

theorem nielsen12_claim : Nielsen12 := by
  intro θ
  refine ⟨zrot_cz_comm θ, fun ψ => ⟨nielsen12_state θ ψ, fun hψ m => ?_⟩⟩
  have hu : ‖act (op1 (zRotMat θ)) ψ‖ = 1 := by rw [norm_act_of_mem (zrot_unitary θ), hψ]
  obtain ⟨hp, hq⟩ := nielsen11_meas _ hu m
  rw [nielsen12_state]
  refine ⟨hp, ?_⟩
  rw [hq, act_mul_apply' (Gate.X.mat ^ (m : ℕ) * Gate.H.mat) (op1 (zRotMat θ))]

end

end QCertBench.ONEBITTELE
