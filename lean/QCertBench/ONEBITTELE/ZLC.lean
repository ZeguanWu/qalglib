import QCertBench.ONEBITTELE.Nielsen

/-!
# ONEBITTELE: Zhou–Leung–Chuang's one-bit teleportation (ZLC00 §II)

Proves `Fact1`, `Fact2`, `Fact3`, `Disentangled`, `ZTeleport` and `XTeleport` by ZLC's own route
(pp. 2–3), with every fact they state without proof derived here (issue TELE-1; AGENTS.md rule 4):

* **Fact 1** (`fact1`): the two `CNOT`s of Eq. (1) take `|0⟩ ⊗ |ψ⟩` to `|ψ⟩ ⊗ |0⟩`.
* **Fact 2** (`fact2`): `X = HZH` (`hzh`), so `H₁ CZ H₁ = CNOT₀₁` (`h1_cz_h1`) and Eq. (3) has the
  operator of Eq. (1).
* **Disentangled** (`disentangled`): the state of Eq. (3) before its last `H` is `H₁` applied to
  the output `|ψ⟩ ⊗ |0⟩` of Eq. (1), that is `|ψ⟩ ⊗ |+⟩`; measuring wire `1` there leaves
  `|ψ⟩ ⊗ |m⟩`.
* **Fact 3** (`fact3`): measuring the control after a controlled `U` equals measuring first and
  applying `U^m` (`meas_ctrl10`, an operator identity checked on basis states).
* **Eq. (5)** (`z_teleport`): Eq. (3) before its last `H` is `CZ₁₀` after Eq. (5)'s circuit
  (`zlcEq3Pre_eq`); by Fact 3, `Z^m` after Eq. (5)'s measurement gives what measuring Eq. (3)
  there gives, `|ψ⟩ ⊗ |m⟩`.
* **Eq. (6)** (`eq6`): Eq. (5) on `H|ψ⟩`, then `H` on the ancilla, leaves `|ψ⟩ ⊗ |m⟩`.
* **Eq. (6) simplified to Eq. (7)** (`x_teleport`): `HZ^m = X^mH` (`hzpow`), `H₀` commutes with
  measuring wire `1` (`post_wire1_act_h0`), and `H₀ H₁ CNOT₁₀ H₁ = CNOT₀₁ H₀`
  (`hh_cnot_swap`, from `H₀ CZ H₀ = CNOT₁₀` and Fact 2), so Eq. (6)'s state is `H₀` applied to
  Eq. (7)'s.
-/

namespace QCertBench.ONEBITTELE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-! ## The operators of ZLC's circuits -/

lemma eval_zlcEq1 :
    Circuit.eval gm zlcEq1 = embed wires01 Gate.CNOT.mat * embed wires10 Gate.CNOT.mat := by
  show 1 * embed wires01 Gate.CNOT.mat * embed wires10 Gate.CNOT.mat = _
  rw [one_mul]

lemma eval_zlcEq3 :
    Circuit.eval gm zlcEq3 = embed wire1 Gate.H.mat * embed wires10 CZ.mat *
      embed wire1 Gate.H.mat * embed wires10 Gate.CNOT.mat := by
  show 1 * embed wire1 Gate.H.mat * embed wires10 CZ.mat * embed wire1 Gate.H.mat *
    embed wires10 Gate.CNOT.mat = _
  rw [one_mul]

lemma eval_zlcEq3Pre :
    Circuit.eval gm zlcEq3Pre =
      embed wires10 CZ.mat * embed wire1 Gate.H.mat * embed wires10 Gate.CNOT.mat := by
  show 1 * embed wires10 CZ.mat * embed wire1 Gate.H.mat * embed wires10 Gate.CNOT.mat = _
  rw [one_mul]

lemma eval_zTele : Circuit.eval gm zTele = embed wire1 Gate.H.mat * embed wires10 Gate.CNOT.mat := by
  show 1 * embed wire1 Gate.H.mat * embed wires10 Gate.CNOT.mat = _
  rw [one_mul]

lemma eval_xTele : Circuit.eval gm xTele = embed wires01 Gate.CNOT.mat * embed wire0 Gate.H.mat := by
  show 1 * embed wires01 Gate.CNOT.mat * embed wire0 Gate.H.mat = _
  rw [one_mul]

/-- Eq. (3) is `H` on the data qubit after Eq. (3) without its last gate. -/
lemma eval_zlcEq3_eq :
    Circuit.eval gm zlcEq3 = embed wire1 Gate.H.mat * Circuit.eval gm zlcEq3Pre := by
  rw [eval_zlcEq3, eval_zlcEq3Pre]
  simp only [mul_assoc]

/-- Eq. (3) before its last `H` is the controlled-`Z` after Eq. (5)'s circuit. -/
lemma zlcEq3Pre_eq :
    Circuit.eval gm zlcEq3Pre = embed wires10 CZ.mat * Circuit.eval gm zTele := by
  rw [eval_zlcEq3Pre, eval_zTele, mul_assoc]

/-! ## Fact 1 -/

theorem fact1 : Fact1 := by
  intro ψ
  rw [eval_zlcEq1, act_mul_apply']
  conv_lhs => rw [qubit_decomp ψ]
  conv_rhs => rw [qubit_decomp ψ]
  simp only [tensor_add_right, tensor_add_left, tensor_smul_right, tensor_smul_left, map_add,
    map_smul, act_CNOT10, xpow_ket0, act_CNOT01, xpow_ket_self]

/-! ## Fact 2 -/

/-- `X = HZH` on the target turns `CNOT₀₁` into `H₁ CZ H₁` (the control of `CZ` may be either
qubit, `CZAction`). -/
lemma h1_cz_h1 :
    embed wire1 Gate.H.mat * embed wires10 CZ.mat * embed wire1 Gate.H.mat =
      embed wires01 Gate.CNOT.mat := by
  rw [cz_action.2]
  apply op_ext
  intro a b
  rw [act_mul_apply', act_mul_apply', act_wire1, act_CZ01, act_wire1, act_hzpowh, act_CNOT01]

theorem fact2 : Fact2 :=
  ⟨hzh.symm, by rw [eval_zlcEq3, eval_zlcEq1, h1_cz_h1]⟩

/-! ## Fact 3 -/

/-- Measuring wire `1` after the controlled `U` is measuring it first and then applying `U^m`. -/
lemma meas_ctrl10 (U : Op 1) (m : Fin 2) :
    embed wire1 (proj ![m]) * embed wires10 (controlled U) =
      embed wire0 (U ^ (m : ℕ)) * embed wire1 (proj ![m]) := by
  apply op_ext
  intro a b
  rw [act_mul_apply', act_mul_apply', act_ctrl10, ← measProj_eq, measProj_wire1, measProj_wire1]
  split_ifs with h
  · subst h
    rw [act_wire0]
  · rw [map_zero]

theorem fact3 : Fact3 := by
  intro U hU φ m
  have hA : ∀ v, ‖act (embed wire0 (U ^ (m : ℕ))) v‖ = ‖v‖ :=
    norm_act_of_mem (embed_mem_unitaryGroup wire0 (pow_mem hU _))
  refine prob_post_of_map (measProj wire1) (act (embed wire0 (U ^ (m : ℕ)))) hA φ _ ![m] ?_
  rw [measProj_eq, ← act_mul_apply', ← act_mul_apply', meas_ctrl10]

/-! ## The disentangled state of Eq. (3) -/

/-- ZLC p. 2: before its last `H`, Eq. (3) has made `|ψ⟩ ⊗ |+⟩`. Eq. (3) is Eq. (1) (Fact 2),
which swaps (Fact 1), and `H` on the data qubit undoes Eq. (3)'s last gate. -/
lemma zlcEq3Pre_state (ψ : State 1) :
    act (Circuit.eval gm zlcEq3Pre) (tensor (ket ![0]) ψ) = tensor ψ plus := by
  have h : Circuit.eval gm zlcEq3Pre = embed wire1 Gate.H.mat * Circuit.eval gm zlcEq3 := by
    rw [eval_zlcEq3_eq, ← mul_assoc, hadamard1_sq, one_mul]
  rw [h, act_mul_apply', fact2.2, fact1 ψ, act_wire1, hadamard_ket0]

/-- Measuring wire `1` of `|ψ⟩ ⊗ |+⟩` leaves `|ψ⟩ ⊗ |m⟩`. -/
lemma post_tensor_plus (ψ : State 1) (hψ : ‖ψ‖ = 1) (m : Fin 2) :
    post (measProj wire1) (tensor ψ plus) ![m] = tensor ψ (ket ![m]) := by
  refine (prob_post_isq _ _ _ _ ?_ ?_).2
  · rw [norm_tensor, hψ, norm_ket, one_mul]
  · rw [plus, tensor_smul_right, tensor_add_right, map_smul, map_add, measProj_wire1,
      measProj_wire1]
    fin_cases m <;> simp

theorem disentangled : Disentangled := fun ψ =>
  ⟨zlcEq3Pre_state ψ, fun hψ m => by rw [zlcEq3Pre_state]; exact post_tensor_plus ψ hψ m⟩

/-! ## Z-teleportation, Eq. (5) -/

theorem z_teleport : ZTeleport := by
  refine ⟨rfl, fun ψ hψ m => ?_⟩
  have h3 : post (measProj wire1) (act (embed wires10 CZ.mat)
        (act (Circuit.eval gm zTele) (tensor (ket ![0]) ψ))) ![m] =
      act (embed wire0 (Z.mat ^ (m : ℕ)))
        (post (measProj wire1) (act (Circuit.eval gm zTele) (tensor (ket ![0]) ψ)) ![m]) :=
    (fact3 Z.mat zm_unitary _ m).2
  rw [← h3, ← act_mul_apply', ← zlcEq3Pre_eq]
  exact (disentangled ψ).2 hψ m

/-! ## X-teleportation, Eqs. (6)–(7) -/

/-- ZLC Eq. (6): Z-teleportation of `H|ψ⟩`, then `H` on the ancilla, leaves `|ψ⟩ ⊗ |m⟩`. -/
lemma eq6 (ψ : State 1) (hψ : ‖ψ‖ = 1) (m : Fin 2) :
    act (embed wire0 Gate.H.mat) (act (embed wire0 (Z.mat ^ (m : ℕ)))
      (post (measProj wire1)
        (act (Circuit.eval gm zTele) (tensor (ket ![0]) (act Gate.H.mat ψ))) ![m])) =
      tensor ψ (ket ![m]) := by
  have hHψ : ‖act Gate.H.mat ψ‖ = 1 := by rw [norm_act_of_mem hm_unitary, hψ]
  rw [z_teleport.2 _ hHψ m, act_wire0, ← act_mul_apply', hadamard_hadamard, act_one_apply]

lemma h0_cz_h0 :
    embed wire0 Gate.H.mat * embed wires10 CZ.mat * embed wire0 Gate.H.mat =
      embed wires10 Gate.CNOT.mat := by
  apply op_ext
  intro a b
  rw [act_mul_apply', act_mul_apply', act_wire0, act_CZ10, act_wire0, act_hzpowh, act_CNOT10]

/-- `(H ⊗ H) CNOT₁₀ (H ⊗ H) = CNOT₀₁`, in the form `H₀ H₁ CNOT₁₀ H₁ = CNOT₀₁ H₀`. -/
lemma hh_cnot_swap :
    embed wire0 Gate.H.mat * embed wire1 Gate.H.mat * embed wires10 Gate.CNOT.mat *
        embed wire1 Gate.H.mat =
      embed wires01 Gate.CNOT.mat * embed wire0 Gate.H.mat := by
  rw [← h0_cz_h0, ← h1_cz_h1]
  set A := embed wire0 Gate.H.mat
  set B := embed wire1 Gate.H.mat
  set C := embed wires10 CZ.mat
  have hc : A * B = B * A := wire0_wire1_comm Gate.H.mat Gate.H.mat
  have hA : A * A = 1 := hadamard0_sq
  calc A * B * (A * C * A) * B = A * (B * A) * (C * (A * B)) := by simp only [mul_assoc]
    _ = A * A * B * (C * (B * A)) := by rw [← hc, ← mul_assoc A A B, hc]
    _ = B * C * B * A := by rw [hA, one_mul]; simp only [mul_assoc]

/-- `H` on the ancilla takes Eq. (6)'s state before the measurement to Eq. (7)'s. -/
lemma eq6_state (ψ : State 1) :
    act (embed wire0 Gate.H.mat)
        (act (Circuit.eval gm zTele) (tensor (ket ![0]) (act Gate.H.mat ψ))) =
      act (Circuit.eval gm xTele) (tensor (ket ![0]) ψ) := by
  rw [← act_wire1, eval_zTele, eval_xTele, ← hh_cnot_swap, ← act_mul_apply', ← act_mul_apply']
  simp only [mul_assoc]

/-- `H` on the ancilla commutes with measuring the data qubit. -/
lemma post_wire1_act_h0 (φ : State 2) (m : Fin 2) :
    post (measProj wire1) (act (embed wire0 Gate.H.mat) φ) ![m] =
      act (embed wire0 Gate.H.mat) (post (measProj wire1) φ ![m]) :=
  (prob_post_of_map _ _ (norm_act_of_mem (embed_mem_unitaryGroup wire0 hm_unitary)) φ _ ![m]
    (measProj_wire1_act_wire0 _ _ _)).2

/-- ZLC: Eq. (6) "can be simplified to" Eq. (7). -/
theorem x_teleport : XTeleport := by
  intro ψ hψ m
  rw [← eq6_state, post_wire1_act_h0, ← act_mul_apply', ← embed_mul, ← hzpow, embed_mul,
    act_mul_apply']
  exact eq6 ψ hψ m

end

end QCertBench.ONEBITTELE
