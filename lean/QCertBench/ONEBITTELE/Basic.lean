import QCertBench.ONEBITTELE.Statement
import QCertBench.CIRCUIT.Main

/-!
# ONEBITTELE: lemmas on two qubits

Helper lemmas for the proofs in `QCertBench.ONEBITTELE.Nielsen` and `QCertBench.ONEBITTELE.ZLC`,
built on CIRCUIT's accepted lemmas:

* one-qubit facts: `H|0⟩ = |+⟩`, `H|1⟩ = |−⟩`, `X|±⟩`, `Z|±⟩`, `HZH = X`, `HH = I`, and `Z_θ`
  (Nielsen's Eq. (5)) as a diagonal matrix;
* gates placed on wires of two qubits, acting on product states (`act_wire0`, `act_wire1`, the
  controlled gates `act_ctrl01`, `act_ctrl10`), and `op_ext`: two operators on two qubits are equal
  when they agree on the four basis states;
* measuring one wire of a product state, and two facts about CIRCUIT's `prob` and `post`
  (`prob_post_isq`, `prob_post_of_map`).
-/

namespace QCertBench.ONEBITTELE

open Matrix QCertBench.CIRCUIT QCertBench.PAULI

noncomputable section

/-- `1/√2`. -/
abbrev isq : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

lemma isq_mul_isq : isq * isq = 1 / 2 := inv_sqrt_two_mul_self

lemma act_mul_apply' {n : ℕ} (A B : Op n) (v : State n) : act (A * B) v = act A (act B v) := by
  rw [act_mul]
  rfl

lemma act_one_apply {n : ℕ} (v : State n) : act (1 : Op n) v = v := by
  rw [act_one]
  rfl

/-- A unitary operator preserves the norm. -/
lemma norm_act_of_mem {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (v : State n) :
    ‖act U v‖ = ‖v‖ := by
  have h := mem_unitaryGroup_iff'.1 hU
  have hi : inner ℂ (act U v) (act U v) = inner ℂ v v := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_act, ← act_mul_apply', ← star_eq_conjTranspose, h, act_one_apply]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast hi)

/-! ## One qubit -/

lemma hm_unitary : Gate.H.mat ∈ unitaryGroup (Qubits 1) ℂ := (gates_unitary 1 Gate.H).1

lemma xm_unitary : Gate.X.mat ∈ unitaryGroup (Qubits 1) ℂ := (gates_unitary 1 Gate.X).1

lemma zm_unitary : Z.mat ∈ unitaryGroup (Qubits 1) ℂ := (gates_unitary 1 Z).1

lemma qubit_decomp (ψ : State 1) : ψ = ψ ![0] • ket ![0] + ψ ![1] • ket ![1] := by
  ext x
  rw [qubits1_eq x]
  generalize x 0 = a
  fin_cases a <;> simp [ket_apply]

lemma hadamard_ket0 : act Gate.H.mat (ket ![0]) = plus := by
  rw [gate_actions.1 0]
  simp [plus]

lemma hadamard_ket1 : act Gate.H.mat (ket ![1]) = minus := by
  rw [gate_actions.1 1]
  simp [minus, sub_eq_add_neg]

lemma pauliX_ket0 : act Gate.X.mat (ket ![0]) = ket ![1] := by
  rw [gate_actions.2.1 0]
  simp

lemma pauliX_ket1 : act Gate.X.mat (ket ![1]) = ket ![0] := by
  rw [gate_actions.2.1 1]
  simp

lemma pauliZ_ket0 : act Z.mat (ket ![0]) = ket ![0] :=
  (gate_actions.2.2.1 Real.pi).1

lemma pauliZ_ket1 : act Z.mat (ket ![1]) = -ket ![1] := by
  rw [(gate_actions.2.2.1 Real.pi).2, Complex.exp_pi_mul_I, neg_one_smul]

lemma pauliX_plus : act Gate.X.mat plus = plus := by
  rw [plus, map_smul, map_add, pauliX_ket0, pauliX_ket1, add_comm]

lemma pauliX_minus : act Gate.X.mat minus = -minus := by
  rw [minus, map_smul, map_sub, pauliX_ket0, pauliX_ket1, ← smul_neg, neg_sub]

lemma pauliZ_plus : act Z.mat plus = minus := by
  rw [plus, map_smul, map_add, pauliZ_ket0, pauliZ_ket1, ← sub_eq_add_neg, minus]

lemma hadamard_hadamard : Gate.H.mat * Gate.H.mat = 1 := by
  show op1 hadamardMat * op1 hadamardMat = 1
  rw [← op1_mul, hadamardMat_mul_self, op1_one]

/-- ZLC00 Fact 2: `X = HZH`. -/
lemma hzh : Gate.H.mat * Z.mat * Gate.H.mat = Gate.X.mat := by
  show op1 hadamardMat * op1 (phaseMat Real.pi) * op1 hadamardMat = op1 pauliXMat
  rw [← op1_mul, ← op1_mul]
  congr 1
  have h := inv_sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardMat, phaseMat, pauliXMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination 2 * h

/-- `H Z^a H = X^a` (`a = 0`: `HH = I`; `a = 1`: Fact 2). -/
lemma hzpowh (a : Fin 2) :
    Gate.H.mat * Z.mat ^ (a : ℕ) * Gate.H.mat = Gate.X.mat ^ (a : ℕ) := by
  fin_cases a
  · simp [hadamard_hadamard]
  · simpa using hzh

/-- `H Z^a = X^a H`. -/
lemma hzpow (a : Fin 2) : Gate.H.mat * Z.mat ^ (a : ℕ) = Gate.X.mat ^ (a : ℕ) * Gate.H.mat := by
  rw [← hzpowh, mul_assoc, hadamard_hadamard, mul_one]

lemma act_hzpowh (a : Fin 2) (v : State 1) :
    act Gate.H.mat (act (Z.mat ^ (a : ℕ)) (act Gate.H.mat v)) = act (Gate.X.mat ^ (a : ℕ)) v := by
  rw [← act_mul_apply', ← act_mul_apply', hzpowh]

lemma zpow_ket (a b : Fin 2) :
    act (Z.mat ^ (b : ℕ)) (ket ![a]) = ((-1 : ℂ) ^ ((a : ℕ) * (b : ℕ))) • ket ![a] := by
  fin_cases a <;> fin_cases b <;> simp [act_one_apply, pauliZ_ket0, pauliZ_ket1]

lemma xpow_ket0 (b : Fin 2) : act (Gate.X.mat ^ (b : ℕ)) (ket ![0]) = ket ![b] := by
  fin_cases b <;> simp [act_one_apply, pauliX_ket0]

lemma xpow_ket_self (b : Fin 2) : act (Gate.X.mat ^ (b : ℕ)) (ket ![b]) = ket ![0] := by
  fin_cases b <;> simp [act_one_apply, pauliX_ket1]

/-! ## `Z_θ` (Nielsen Eq. (5)) -/

lemma pauliZMat_eq_diagonal : pauliZMat = diagonal ![1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZMat]

lemma zRotMat_eq_diagonal (θ : ℝ) :
    zRotMat θ = diagonal ![Complex.exp (-(θ : ℂ) * Complex.I / 2),
      Complex.exp ((θ : ℂ) * Complex.I / 2)] := by
  rw [zRotMat, pauliZMat_eq_diagonal, ← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  fin_cases i
  · simp
  · simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    simp
    ring

lemma zRotMat_eq_smul_phaseMat (θ : ℝ) :
    zRotMat θ = Complex.exp (-(θ : ℂ) * Complex.I / 2) • phaseMat θ := by
  rw [zRotMat_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [phaseMat]
  · simp [phaseMat]
  · simp [phaseMat]
  · have h : Complex.exp ((θ : ℂ) * Complex.I / 2) =
        Complex.exp (-(θ : ℂ) * Complex.I / 2) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    simpa [phaseMat] using h

/-- `Z_θ` is unitary: it is a phase times CIRCUIT's unitary `R_θ`. -/
lemma zrot_unitary (θ : ℝ) : op1 (zRotMat θ) ∈ unitaryGroup (Qubits 1) ℂ := by
  have hR := mem_unitaryGroup_iff.1 (gates_unitary 1 (Gate.phase θ)).1
  have hc : Complex.exp (-(θ : ℂ) * Complex.I / 2) * star (Complex.exp (-(θ : ℂ) * Complex.I / 2))
      = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    rw [← Complex.exp_zero]
    congr 1
    ring
  rw [mem_unitaryGroup_iff, zRotMat_eq_smul_phaseMat, star_eq_conjTranspose]
  have hop : op1 (Complex.exp (-(θ : ℂ) * Complex.I / 2) • phaseMat θ) =
      Complex.exp (-(θ : ℂ) * Complex.I / 2) • (Gate.phase θ).mat := by
    show _ = _ • op1 (phaseMat θ)
    ext x y
    rfl
  rw [hop, conjTranspose_smul, smul_mul_smul_comm, hc, one_smul, ← star_eq_conjTranspose, hR]

lemma zrot_ket (θ : ℝ) (a : Fin 2) :
    act (op1 (zRotMat θ)) (ket ![a]) = zRotMat θ a a • ket ![a] := by
  rw [act_op1_ket]
  fin_cases a <;> simp [zRotMat_eq_diagonal]

/-! ## Tensor products -/

section Tensor

variable {m n : ℕ}

lemma tensor_add_right (u : State m) (v v' : State n) :
    tensor u (v + v') = tensor u v + tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.add_apply]
  ring

lemma tensor_sub_left (u u' : State m) (v : State n) :
    tensor (u - u') v = tensor u v - tensor u' v := by
  ext z
  simp only [tensor_apply, PiLp.sub_apply]
  ring

lemma tensor_sub_right (u : State m) (v v' : State n) :
    tensor u (v - v') = tensor u v - tensor u v' := by
  ext z
  simp only [tensor_apply, PiLp.sub_apply]
  ring

lemma tensor_neg_right (u : State m) (v : State n) : tensor u (-v) = -tensor u v := by
  ext z
  simp only [tensor_apply, PiLp.neg_apply]
  ring

lemma tensor_zero_right (u : State m) : tensor u (0 : State n) = 0 := by
  ext z
  simp [tensor_apply]

end Tensor

/-! ## Gates on wires of two qubits -/

lemma qubits2_eq (y : Qubits 2) : y = ![y 0, y 1] := by
  funext i
  fin_cases i <;> rfl

/-- Two operators on two qubits are equal when they agree on `|a⟩ ⊗ |b⟩` for all bits `a`, `b`. -/
lemma op_ext {A B : Op 2}
    (h : ∀ a b : Fin 2, act A (tensor (ket ![a]) (ket ![b])) = act B (tensor (ket ![a]) (ket ![b]))) :
    A = B := by
  ext x y
  have hy := h (y 0) (y 1)
  rw [tensor_ket, ← vec2_eq_append, ← qubits2_eq, act_ket, act_ket] at hy
  have := congrArg (fun φ : State 2 => φ x) hy
  simpa using this

lemma act_wire0 (U : Op 1) (u v : State 1) :
    act (embed wire0 U) (tensor u v) = tensor (act U u) v := by
  have h := act_reindex_kronecker U (1 : Op 1) u v
  rw [act_one_apply, ← embed_castAddEmb] at h
  exact h

lemma act_wire1 (U : Op 1) (u v : State 1) :
    act (embed wire1 U) (tensor u v) = tensor u (act U v) := by
  have h := act_reindex_kronecker (1 : Op 1) U u v
  rw [act_one_apply, ← embed_natAddEmb] at h
  exact h

lemma act_ctrl01 (U : Op 1) (a : Fin 2) (v : State 1) :
    act (embed wires01 (controlled U)) (tensor (ket ![a]) v) =
      tensor (ket ![a]) (act (U ^ (a : ℕ)) v) := by
  have h := act_controlled_tensor U a v
  rw [← embed_refl (controlled U)] at h
  exact h

/-- Exchange the two qubits of a two-qubit vector. -/
def flip (φ : State 2) : State 2 :=
  WithLp.toLp 2 fun x => φ (x ∘ wires10)

lemma comp_wires10_comp (x : Qubits 2) : (x ∘ wires10) ∘ wires10 = x := by
  funext i
  simp [wires10]

lemma flip_tensor (u v : State 1) : flip (tensor u v) = tensor v u := by
  ext z
  simp only [flip, PiLp.toLp_apply, tensor_apply]
  have h1 : (fun i : Fin 1 => (z ∘ wires10) (Fin.castAdd 1 i)) = fun j => z (Fin.natAdd 1 j) := by
    funext i
    fin_cases i
    rfl
  have h2 : (fun j : Fin 1 => (z ∘ wires10) (Fin.natAdd 1 j)) = fun i => z (Fin.castAdd 1 i) := by
    funext i
    fin_cases i
    rfl
  rw [h1, h2, mul_comm]

lemma agree_wires10 (x y : Qubits 2) : Agree wires10 x y := by
  intro j hj
  exact absurd (by simp [wires10]) (hj (Equiv.swap 0 1 j))

/-- Relabelling by exchanging the two bits. -/
def swapEquiv : Qubits 2 ≃ Qubits 2 where
  toFun x := x ∘ wires10
  invFun x := x ∘ wires10
  left_inv x := comp_wires10_comp x
  right_inv x := comp_wires10_comp x

/-- A two-qubit gate placed with its first wire on wire `1`: exchange the qubits, apply it,
exchange them back. -/
lemma act_embed_wires10 (V : Op 2) (φ : State 2) :
    act (embed wires10 V) φ = flip (act V (flip φ)) := by
  ext x
  simp only [flip, PiLp.toLp_apply]
  rw [act_apply, act_apply]
  refine Fintype.sum_equiv swapEquiv _ _ fun y => ?_
  simp only [swapEquiv, Equiv.coe_fn_mk, embed_apply,
    ite_eq_left (agree_wires10 x y), comp_wires10_comp]

lemma act_ctrl10 (U : Op 1) (u : State 1) (a : Fin 2) :
    act (embed wires10 (controlled U)) (tensor u (ket ![a])) =
      tensor (act (U ^ (a : ℕ)) u) (ket ![a]) := by
  rw [act_embed_wires10, flip_tensor]
  have h := act_controlled_tensor U a u
  rw [show act (controlled U) (tensor (ket ![a]) u) = _ from h, flip_tensor]

lemma act_CZ01 (a : Fin 2) (v : State 1) :
    act (embed wires01 CZ.mat) (tensor (ket ![a]) v) = tensor (ket ![a]) (act (Z.mat ^ (a : ℕ)) v) :=
  act_ctrl01 Z.mat a v

lemma act_CZ10 (u : State 1) (a : Fin 2) :
    act (embed wires10 CZ.mat) (tensor u (ket ![a])) = tensor (act (Z.mat ^ (a : ℕ)) u) (ket ![a]) :=
  act_ctrl10 Z.mat u a

lemma act_CNOT01 (a : Fin 2) (v : State 1) :
    act (embed wires01 Gate.CNOT.mat) (tensor (ket ![a]) v) =
      tensor (ket ![a]) (act (Gate.X.mat ^ (a : ℕ)) v) :=
  act_ctrl01 Gate.X.mat a v

lemma act_CNOT10 (u : State 1) (a : Fin 2) :
    act (embed wires10 Gate.CNOT.mat) (tensor u (ket ![a])) =
      tensor (act (Gate.X.mat ^ (a : ℕ)) u) (ket ![a]) :=
  act_ctrl10 Gate.X.mat u a

/-- Gates on different wires commute. -/
lemma wire0_wire1_comm (U V : Op 1) :
    embed wire0 U * embed wire1 V = embed wire1 V * embed wire0 U := by
  apply op_ext
  intro a b
  rw [act_mul_apply', act_mul_apply', act_wire1, act_wire0, act_wire0, act_wire1]

lemma hadamard0_sq : embed wire0 Gate.H.mat * embed wire0 Gate.H.mat = 1 := by
  rw [← embed_mul, hadamard_hadamard, embed_one]

lemma hadamard1_sq : embed wire1 Gate.H.mat * embed wire1 Gate.H.mat = 1 := by
  rw [← embed_mul, hadamard_hadamard, embed_one]

/-! ## Measuring one wire -/

lemma measProj_wire0 (a b : Fin 2) (v : State 1) :
    measProj wire0 ![a] (tensor (ket ![b]) v) = if b = a then tensor (ket ![b]) v else 0 := by
  have h := measProj_tensor_ket (k := 1) ![a] ![b] v
  simp only [vec1_inj] at h
  exact h

lemma measProj_wire1 (a b : Fin 2) (u : State 1) :
    measProj wire1 ![a] (tensor u (ket ![b])) = if b = a then tensor u (ket ![b]) else 0 := by
  rw [measProj_eq]
  have h := act_reindex_kronecker (1 : Op 1) (proj ![a]) u (ket ![b])
  rw [act_one_apply, ← embed_natAddEmb, act_proj_ket] at h
  rw [show act (embed wire1 (proj ![a])) (tensor u (ket ![b])) = _ from h]
  simp only [vec1_inj]
  split_ifs
  · rfl
  · exact tensor_zero_right u

/-- An outcome whose projection is `(1/√2) χ` with `χ` a unit vector has probability `1/2` and
leaves `χ`. -/
lemma prob_post_isq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Type*}
    (P : M → E →L[ℂ] E) (φ χ : E) (a : M) (hχ : ‖χ‖ = 1) (h : P a φ = isq • χ) :
    prob P φ a = 1 / 2 ∧ post P φ a = χ := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hn : ‖P a φ‖ = (Real.sqrt 2)⁻¹ := by
    rw [h, norm_smul, hχ, mul_one, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
  refine ⟨?_, ?_⟩
  · rw [prob, hn, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [post, hn, h, smul_smul, Complex.ofReal_inv, inv_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne'), one_smul]

/-- If the projection of `ψ` is a norm-preserving map `A` applied to the projection of `φ`, then
`ψ` has the outcome with the same probability, and leaves `A` applied to what `φ` leaves. -/
lemma prob_post_of_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Type*}
    (P : M → E →L[ℂ] E) (A : E →L[ℂ] E) (hA : ∀ v, ‖A v‖ = ‖v‖) (φ ψ : E) (m : M)
    (h : P m ψ = A (P m φ)) : prob P ψ m = prob P φ m ∧ post P ψ m = A (post P φ m) := by
  refine ⟨by rw [prob, prob, h, hA], ?_⟩
  rw [post, post, h, hA, map_smul]

/-- A gate on wire `0` commutes with measuring wire `1`. -/
lemma measProj_wire1_act_wire0 (U : Op 1) (a : Fin 2) (φ : State 2) :
    measProj wire1 ![a] (act (embed wire0 U) φ) = act (embed wire0 U) (measProj wire1 ![a] φ) := by
  rw [measProj_eq, ← act_mul_apply', ← act_mul_apply', wire0_wire1_comm]

end

end QCertBench.ONEBITTELE
