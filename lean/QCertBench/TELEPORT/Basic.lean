import QCertBench.TELEPORT.Sanity

/-!
# TELEPORT: the calculation

NC's route (§1.3.7): every state of the three qubits is written in the basis
`|abd⟩ = ket ![a, b, d]`, and each gate is applied to the basis states.

* **Wires.** Alice's wires are the first register of `2 + 1` qubits and Bob's the second
  (`aliceWires_eq`, `bobWire_eq`); wire 0 is the first register of `1 + 2` qubits (`wire0_eq`). So
  Alice's gates and measurement act on `|u⟩ ⊗ |v⟩` through `u` and Bob's through `v`
  (`act_alice`, `act_wire0`, `act_bob`, `meas_alice`), by CIRCUIT's `Tensor`.
* **Gates on basis states** (`cnot_ket`, `h_ket0`, `h_ket1`), from CIRCUIT's `GateActions`.
* **The states.** `psi0_eq`, `psi1_eq`, `psi2_eq` give `|ψ₀⟩`, `|ψ₁⟩`, `|ψ₂⟩` in the basis
  (NC (1.29)–(1.32)), for all `α`, `β`.
* **Bob's states.** `bob00`–`bob11` compute `X^{m₂}Z^{m₁}|ψ⟩`; `xz_unitary` and `norm_bobVec`
  give its norm.
-/

namespace QCertBench.TELEPORT

open QCertBench.CIRCUIT QCertBench.PAULI Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Wires -/

lemma aliceWires_eq : aliceWires = (Fin.castAddEmb 1 : Fin 2 ↪ Fin (2 + 1)) := by
  ext i
  fin_cases i <;> rfl

lemma bobWire_eq : bobWire = (Fin.natAddEmb 2 : Fin 1 ↪ Fin (2 + 1)) := by
  ext i
  fin_cases i
  rfl

lemma wire0_eq : (wire 0 : Fin 1 ↪ Fin 3) = (Fin.castAddEmb 2 : Fin 1 ↪ Fin (1 + 2)) := by
  ext i
  fin_cases i
  rfl

lemma aliceWires_ne_two : ∀ j, aliceWires j ≠ 2 := by
  decide

/-! ## Operators on two registers -/

lemma act_castAdd {m k : ℕ} (A : Op m) (u : State m) (v : State k) :
    act (embed (Fin.castAddEmb k) A) (tensor u v) = tensor (act A u) v := by
  rw [embed_castAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

lemma act_natAdd {m k : ℕ} (A : Op k) (u : State m) (v : State k) :
    act (embed (Fin.natAddEmb m) A) (tensor u v) = tensor u (act A v) := by
  rw [embed_natAddEmb, act_reindex_kronecker, act_one, one_apply_eq_self]

/-- A gate on Alice's wires acts on the first factor of `|u⟩|v⟩`, `u` on wires 0, 1. -/
lemma act_alice (A : Op 2) (u : State 2) (v : State 1) :
    act (embed aliceWires A) (tensor u v : State 3) = (tensor (act A u) v : State 3) := by
  rw [aliceWires_eq]
  exact act_castAdd A u v

/-- A gate on wire 0 acts on the first factor of `|u⟩|v⟩`, `u` on wire 0. -/
lemma act_wire0 (A : Op 1) (u : State 1) (v : State 2) :
    act (embed (wire 0) A) (tensor u v : State 3) = (tensor (act A u) v : State 3) := by
  rw [wire0_eq]
  exact act_castAdd A u v

/-- A gate on Bob's wire acts on the second factor of `|u⟩|v⟩`, `v` on wire 2. -/
lemma act_bob (B : Op 1) (u : State 2) (v : State 1) :
    act (embed bobWire B) (tensor u v : State 3) = (tensor u (act B v) : State 3) := by
  rw [bobWire_eq]
  exact act_natAdd B u v

/-- Alice's measurement on `|b⟩|φ⟩`, `b` on her wires. -/
lemma meas_alice (a b : Qubits 2) (φ : State 1) :
    measProj aliceWires a (tensor (ket b) φ : State 3) =
      if b = a then (tensor (ket b) φ : State 3) else 0 := by
  rw [aliceWires_eq]
  exact measProj_tensor_ket a b φ

/-! ## Products of states -/

lemma tensor_add_r {m n : ℕ} (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma tensor_sub_l {m n : ℕ} (u u' : State m) (v : State n) :
    tensor (u - u') v = tensor u v - tensor u' v := by
  ext z
  simp only [tensor_apply, PiLp.sub_apply]
  ring

lemma tensor_sub_r {m n : ℕ} (u : State m) (v v' : State n) :
    tensor u (v - v') = tensor u v - tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.sub_apply]
  ring

/-- `|a⟩|bd⟩ = |abd⟩`. -/
lemma t12 (a b d : Fin 2) : (tensor (ket ![a]) (ket ![b, d]) : State 3) = ket ![a, b, d] := by
  rw [tensor_ket]
  have h : (Fin.append ![a] ![b, d] : Qubits 3) = ![a, b, d] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

/-- `|ab⟩|d⟩ = |abd⟩`. -/
lemma t21 (a b d : Fin 2) : (tensor (ket ![a, b]) (ket ![d]) : State 3) = ket ![a, b, d] := by
  rw [tensor_ket]
  have h : (Fin.append ![a, b] ![d] : Qubits 3) = ![a, b, d] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

/-! ## Gates on basis states -/

/-- `CNOT` with control wire 0 and target wire 1: `|abd⟩ ↦ |a, a ⊕ b, d⟩`. -/
lemma cnot_ket (a b d : Fin 2) :
    act (embed aliceWires Gate.CNOT.mat) (ket ![a, b, d]) = ket ![a, a + b, d] := by
  rw [← t21 a b d, act_alice, gate_actions.2.2.2.2.1 a b, t21]

lemma h_ket (a b d : Fin 2) :
    act (embed (wire 0) Gate.H.mat) (ket ![a, b, d]) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0, b, d] + ((-1 : ℂ) ^ (a : ℕ)) • ket ![1, b, d]) := by
  rw [← t12 a b d, act_wire0, gate_actions.1 a, tensor_smul_left, tensor_add_left,
    tensor_smul_left, t12, t12]

lemma h_ket0 (b d : Fin 2) :
    act (embed (wire 0) Gate.H.mat) (ket ![0, b, d]) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0, b, d] + ket ![1, b, d]) := by
  rw [h_ket]
  simp

lemma h_ket1 (b d : Fin 2) :
    act (embed (wire 0) Gate.H.mat) (ket ![1, b, d]) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (ket ![0, b, d] - ket ![1, b, d]) := by
  rw [h_ket]
  simp [sub_eq_add_neg]

/-! ## The states of Fig. 1.13 in the basis -/

/-- Alice's circuit is `H` on wire 0 after `CNOT` on wires 0, 1. -/
lemma aliceCircuit_eval :
    Circuit.eval (fun _ g => g.mat) aliceCircuit =
      embed (wire 0) Gate.H.mat * embed aliceWires Gate.CNOT.mat := by
  show (1 * embed (wire 0) Gate.H.mat) * embed aliceWires Gate.CNOT.mat = _
  rw [one_mul]

lemma psi2_eq_act (α β : ℂ) : psi2 α β = act (embed (wire 0) Gate.H.mat) (psi1 α β) := by
  rw [psi2, aliceCircuit_eval, act_mul, mul_apply_eq_comp]
  rfl

lemma psi0_eq (α β : ℂ) :
    psi0 α β = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (α • ket ![0, 0, 0] + α • ket ![0, 1, 1] + β • ket ![1, 0, 0] + β • ket ![1, 1, 1]) := by
  simp only [psi0, qubit, bell00, tensor_add_left, tensor_add_r, tensor_smul_left,
    tensor_smul_right, t12]
  module

lemma psi1_eq (α β : ℂ) :
    psi1 α β = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (α • ket ![0, 0, 0] + α • ket ![0, 1, 1] + β • ket ![1, 1, 0] + β • ket ![1, 0, 1]) := by
  have h11 : (1 : Fin 2) + 1 = 0 := rfl
  rw [psi1, psi0_eq]
  simp only [map_add, map_smul, cnot_ket, zero_add, add_zero, h11]

/-- `|ψ₂⟩` in the basis: `½(α|000⟩ + β|001⟩ + β|010⟩ + α|011⟩ + α|100⟩ − β|101⟩ − β|110⟩ + α|111⟩)`. -/
lemma psi2_eq (α β : ℂ) :
    psi2 α β = (1 / 2 : ℂ) •
      (α • ket ![0, 0, 0] + β • ket ![0, 0, 1] + β • ket ![0, 1, 0] + α • ket ![0, 1, 1] +
        α • ket ![1, 0, 0] - β • ket ![1, 0, 1] - β • ket ![1, 1, 0] + α • ket ![1, 1, 1]) := by
  rw [psi2_eq_act, psi1_eq]
  simp only [map_add, map_smul, h_ket0, h_ket1]
  rw [show (1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ from
    inv_sqrt_two_mul_self.symm]
  module

/-! ## Bob's states -/

lemma pauliZMat_conjTranspose : pauliZMatᴴ = pauliZMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat, conjTranspose_apply]

lemma pauliZMat_mul_self : pauliZMat * pauliZMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

lemma actX0 : act (op1 pauliXMat) (ket ![0]) = ket ![1] := by
  rw [act_op1_ket]
  simp [pauliXMat]

lemma actX1 : act (op1 pauliXMat) (ket ![1]) = ket ![0] := by
  rw [act_op1_ket]
  simp [pauliXMat]

lemma actZ0 : act (op1 pauliZMat) (ket ![0]) = ket ![0] := by
  rw [act_op1_ket]
  simp [pauliZMat]

lemma actZ1 : act (op1 pauliZMat) (ket ![1]) = -ket ![1] := by
  rw [act_op1_ket]
  simp [pauliZMat]

lemma bob00 (α β : ℂ) :
    act (op1 (pauliXMat ^ ((0 : Fin 2) : ℕ) * pauliZMat ^ ((0 : Fin 2) : ℕ))) (qubit α β) =
      α • ket ![0] + β • ket ![1] := by
  rw [show pauliXMat ^ ((0 : Fin 2) : ℕ) * pauliZMat ^ ((0 : Fin 2) : ℕ) = 1 by simp, op1_one,
    act_one, one_apply_eq_self, qubit]

lemma bob01 (α β : ℂ) :
    act (op1 (pauliXMat ^ ((1 : Fin 2) : ℕ) * pauliZMat ^ ((0 : Fin 2) : ℕ))) (qubit α β) =
      α • ket ![1] + β • ket ![0] := by
  rw [show pauliXMat ^ ((1 : Fin 2) : ℕ) * pauliZMat ^ ((0 : Fin 2) : ℕ) = pauliXMat by simp,
    qubit, map_add, map_smul, map_smul, actX0, actX1]

lemma bob10 (α β : ℂ) :
    act (op1 (pauliXMat ^ ((0 : Fin 2) : ℕ) * pauliZMat ^ ((1 : Fin 2) : ℕ))) (qubit α β) =
      α • ket ![0] - β • ket ![1] := by
  rw [show pauliXMat ^ ((0 : Fin 2) : ℕ) * pauliZMat ^ ((1 : Fin 2) : ℕ) = pauliZMat by simp,
    qubit, map_add, map_smul, map_smul, actZ0, actZ1]
  module

lemma bob11 (α β : ℂ) :
    act (op1 (pauliXMat ^ ((1 : Fin 2) : ℕ) * pauliZMat ^ ((1 : Fin 2) : ℕ))) (qubit α β) =
      α • ket ![1] - β • ket ![0] := by
  rw [show pauliXMat ^ ((1 : Fin 2) : ℕ) * pauliZMat ^ ((1 : Fin 2) : ℕ) =
      pauliXMat * pauliZMat by simp, op1_mul, act_mul, mul_apply_eq_comp, qubit, map_add,
    map_smul, map_smul, actZ0, actZ1, map_add, map_smul, map_smul, map_neg, actX0, actX1]
  module

lemma xz_unitary (a b : ℕ) :
    op1 (pauliXMat ^ a * pauliZMat ^ b) ∈ unitaryGroup (Qubits 1) ℂ := by
  have hX : pauliXMat ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliXMat_conjTranspose, pauliXMat_mul_self]
  have hZ : pauliZMat ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, pauliZMat_conjTranspose, pauliZMat_mul_self]
  have hA : pauliXMat ^ a * pauliZMat ^ b ∈ unitaryGroup (Fin 2) ℂ :=
    mul_mem (pow_mem hX a) (pow_mem hZ b)
  exact op1_mem_unitaryGroup (by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 hA)

lemma norm_bobVec {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (a b : ℕ) :
    ‖act (op1 (pauliXMat ^ a * pauliZMat ^ b)) (qubit α β)‖ = 1 := by
  rw [Sanity.norm_act_unitary (xz_unitary a b)]
  have h2 : ‖qubit α β‖ ^ 2 = 1 ^ 2 := by rw [Sanity.norm_qubit_sq, h, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2

/-- `Z^{m₁}X^{m₂}X^{m₂}Z^{m₁} = I`. -/
lemma zx_mul_xz (m₁ m₂ : Fin 2) :
    pauliZMat ^ (m₁ : ℕ) * pauliXMat ^ (m₂ : ℕ) * (pauliXMat ^ (m₂ : ℕ) * pauliZMat ^ (m₁ : ℕ)) =
      1 := by
  have hX : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, pauliXMat * (pauliXMat * A) = A := fun A => by
    rw [← mul_assoc, pauliXMat_mul_self, one_mul]
  fin_cases m₁ <;> fin_cases m₂ <;> simp [mul_assoc, hX, pauliXMat_mul_self, pauliZMat_mul_self]

/-- Bob's circuit for `Z = R_π`: `R_π = diag(1, e^{iπ}) = diag(1, -1)`. -/
lemma phaseMat_pi : phaseMat Real.pi = pauliZMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phaseMat, pauliZMat, Complex.exp_pi_mul_I]

end

end QCertBench.TELEPORT
