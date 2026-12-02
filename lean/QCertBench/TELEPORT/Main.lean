import QCertBench.TELEPORT.Basic

/-!
# TELEPORT: main theorem

`statement` is the theorem of item `TELEPORT`: the claims of `QCertBench.TELEPORT.Statement`,
by NC's route (§1.3.7, with §2.4.3 for the probabilities).

* `locality`, `aliceOp`, `bobOp`: the protocol, from its definitions; Bob's `R_π` is `Z`
  (`phaseMat_pi`).
* `eq129`–`eq132`, `blockForm`: each side written in the basis of the three qubits
  (`psi0_eq`, `psi1_eq`, `psi2_eq`), for all `α`, `β`.
* `outcomes`, `bobState`: Alice's measurement keeps one term of `blockForm`
  (`meas_psi2`, by `measProj_tensor_ket`); that term has norm `1/2` because `X^{m₂}Z^{m₁}` is
  unitary, so each outcome has probability `1/4` and leaves `|m₁m₂⟩ ⊗ X^{m₂}Z^{m₁}|ψ⟩`.
* `recovery`: Bob's `Z^{m₁}X^{m₂}` undoes `X^{m₂}Z^{m₁}` (`zx_mul_xz`).
-/

namespace QCertBench.TELEPORT

open QCertBench.CIRCUIT QCertBench.PAULI Matrix

noncomputable section

/-! ## The protocol -/

theorem locality : Locality := by
  refine ⟨?_, aliceWires_ne_two, ?_⟩
  · intro i hi j
    simp only [aliceCircuit, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact aliceWires_ne_two j
    · show (0 : Fin 3) ≠ 2
      decide
  · intro m₁ m₂ i hi j
    unfold bobCircuit at hi
    split_ifs at hi <;> simp at hi <;> rcases hi with rfl | rfl <;> rfl

theorem aliceOp : AliceOp :=
  aliceCircuit_eval

theorem bobOp : BobOp := by
  intro m₁ m₂
  fin_cases m₁ <;> fin_cases m₂ <;>
    simp [bobCircuit, zGate, Instr.eval, Gate.mat, phaseMat_pi, op1_mul, embed_mul, op1_one,
      embed_one]

/-! ## The displays (1.29)–(1.32) and the block's form -/

theorem eq129 (α β : ℂ) : Eq129 α β := by
  unfold Eq129
  rw [psi0_eq]
  simp only [tensor_add_r, t12]
  module

theorem eq130 (α β : ℂ) : Eq130 α β := by
  unfold Eq130
  rw [psi1_eq]
  simp only [tensor_add_r, t12]
  module

theorem eq131 (α β : ℂ) : Eq131 α β := by
  refine ⟨psi2_eq_act α β, ?_⟩
  rw [psi2_eq]
  simp only [tensor_add_left, tensor_sub_l, tensor_add_r, t12]
  module

theorem eq132 (α β : ℂ) : Eq132 α β := by
  unfold Eq132
  rw [psi2_eq]
  simp only [tensor_add_r, tensor_sub_r, tensor_smul_right, t21]
  module

theorem blockForm (α β : ℂ) : BlockForm α β := by
  unfold BlockForm
  rw [psi2_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, bob00, bob01, bob10, bob11]
  simp only [tensor_add_r, tensor_sub_r, tensor_smul_right, t21]
  module

/-! ## Alice's measurement -/

lemma psi2_sum (α β : ℂ) :
    psi2 α β = ∑ b : Qubits 2, (1 / 2 : ℂ) •
      tensor (ket b) (act (op1 (pauliXMat ^ (b 1 : ℕ) * pauliZMat ^ (b 0 : ℕ))) (qubit α β)) := by
  rw [Sanity.sum_qubits2]
  exact blockForm α β

/-- Measuring Alice's wires with outcome `m` keeps the term `m` of the block's form. -/
lemma meas_psi2 (α β : ℂ) (m : Qubits 2) :
    measProj aliceWires m (psi2 α β) = (1 / 2 : ℂ) •
      tensor (ket m) (act (op1 (pauliXMat ^ (m 1 : ℕ) * pauliZMat ^ (m 0 : ℕ))) (qubit α β)) := by
  rw [psi2_sum, map_sum]
  simp only [map_smul, meas_alice, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

lemma norm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_of_nonneg (by norm_num)]

lemma norm_meas_psi2 {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (m : Qubits 2) :
    ‖measProj aliceWires m (psi2 α β)‖ = 1 / 2 := by
  rw [meas_psi2, norm_smul, norm_tensor, norm_ket, norm_bobVec h, norm_half]
  ring

lemma prob_eq {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (m : Qubits 2) :
    prob (measProj aliceWires) (psi2 α β) m = 1 / 4 := by
  rw [prob, norm_meas_psi2 h]
  norm_num

lemma post_eq {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (m : Qubits 2) :
    post (measProj aliceWires) (psi2 α β) m =
      tensor (ket m) (act (op1 (pauliXMat ^ (m 1 : ℕ) * pauliZMat ^ (m 0 : ℕ))) (qubit α β)) := by
  rw [post, norm_meas_psi2 h, meas_psi2, smul_smul]
  have h2 : (((1 / 2 : ℝ) : ℂ))⁻¹ * (1 / 2 : ℂ) = 1 := by
    push_cast
    norm_num
  rw [h2, one_smul]

theorem bobState {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : BobState α β :=
  fun m₁ m₂ => post_eq h ![m₁, m₂]

theorem outcomes {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : Outcomes α β :=
  ⟨fun _ _ => prob_eq h _,
    by rw [bobState h 0 0, bob00], by rw [bobState h 0 1, bob01],
    by rw [bobState h 1 0, bob10], by rw [bobState h 1 1, bob11]⟩

/-! ## Bob's correction -/

lemma act_act {n : ℕ} (A B : Op n) (φ : State n) : act A (act B φ) = act (A * B) φ := by
  rw [act_mul, mul_apply_eq_comp]

theorem recovery {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : Recovery α β := by
  intro m₁ m₂
  rw [psi4, bobOp m₁ m₂, bobState h m₁ m₂, act_bob, act_act, ← op1_mul, zx_mul_xz, op1_one,
    act_one, one_apply_eq_self]

/-! ## The theorem -/

theorem statement : Statement :=
  ⟨locality, aliceOp, bobOp, fun _ _ h =>
    ⟨eq129 _ _, eq130 _ _, eq131 _ _, eq132 _ _, blockForm _ _, outcomes h, bobState h,
      recovery h⟩⟩

end

end QCertBench.TELEPORT
