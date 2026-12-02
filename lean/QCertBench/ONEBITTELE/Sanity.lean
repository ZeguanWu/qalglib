import QCertBench.ONEBITTELE.Statement
import QCertBench.CIRCUIT.Main

/-!
# ONEBITTELE: sanity checks of the statement

Not part of the proof, and independent of it: nothing here uses `ONEBITTELE.Main` or any proof
module of this item; only CIRCUIT's accepted lemmas are used. It shows that the hypotheses of
`QCertBench.ONEBITTELE.Statement` can hold together, checks the instances the brief names, and
checks the qubit-order conventions the claims depend on.

* **Hypotheses** (`hyps`): the hypotheses are a unit vector `ψ` (`|0⟩` and `|+⟩` are ones), any
  real `θ`, and a unitary `U` in `Fact3` (`X` is one). They hold together.
* **`ψ = |0⟩`** (`predicted_ket0`, `nielsen11_formulas_ket0`): the claimed output on qubit 2 is
  `X^m H|0⟩ = |+⟩` for both outcomes; at `ψ = |0⟩` the two pre-measurement formulas of `Nielsen11`
  agree (both are `|+⟩ ⊗ |+⟩`).
* **`ψ = |+⟩`** (`predicted_plus`): the claimed output is `X^m H|+⟩ = |m⟩`, so the two outcomes are
  perfectly correlated (the pre-measurement state is a Bell state): the claim is not the same for
  every input.
* **`θ = 0`** (`zRotMat_zero`, `nielsen12Op_zero`): `Z_0 = I`, and Eq. (12)'s circuit is Eq. (11)'s.
* **`θ = π/2`** (`zRotMat_pi_div_two`, `zRotMat_pi_div_two_ne`, `predicted12_ket0`):
  `Z_{π/2} = diag(e^{−iπ/4}, e^{iπ/4}) = e^{−iπ/4} R_{π/2}`, which is not CIRCUIT's `R_{π/2}`; on
  `ψ = |0⟩` the claimed output is `e^{−iπ/4}|+⟩`, which differs from Eq. (11)'s by that phase. So
  the exact equality of `Nielsen12` depends on Nielsen's phase convention for `Z_θ`.
* **Qubit order** (`cnot10_ket01`, `cnot01_ket10`, `measure_wire1`, `tensor_ket_ket`):
  `wires10` puts the control on wire `1` (`|0,1⟩ ↦ |1,1⟩`), `wires01` on wire `0`
  (`|1,0⟩ ↦ |1,1⟩`), `measProj wire1` reads the second bit, and `tensor u v` puts `u` on wire `0`.
* **Counts** (`counts`): Eqs. (5) and (7) have one `CNOT` each, and `isCNOT` is not trivially true.
-/

namespace QCertBench.ONEBITTELE.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.PAULI QCertBench.ONEBITTELE

noncomputable section

local notation "s" => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

/-! ## One-qubit facts -/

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

lemma pauliX_plus : act Gate.X.mat plus = plus := by
  rw [plus, map_smul, map_add, pauliX_ket0, pauliX_ket1, add_comm]

lemma hadamard_plus : act Gate.H.mat plus = ket ![0] := by
  have hs : s * s = 1 / 2 := inv_sqrt_two_mul_self
  rw [plus, map_smul, map_add, hadamard_ket0, hadamard_ket1, plus, minus]
  calc s • (s • (ket ![0] + ket ![1]) + s • (ket ![0] - ket ![1]))
      = ((s * s) * 2) • (ket ![0] : State 1) := by module
    _ = ket ![0] := by rw [hs]; norm_num

lemma act_mul_apply' {n : ℕ} (A B : Op n) (v : State n) : act (A * B) v = act A (act B v) := by
  rw [act_mul]
  rfl

/-! ## Hypotheses -/

/-- The hypotheses hold together: `|0⟩` and `|+⟩` are unit vectors, and `X` (for `Fact3`) is a
one-qubit unitary. -/
theorem hyps :
    ‖(ket ![0] : State 1)‖ = 1 ∧ ‖plus‖ = 1 ∧ Gate.X.mat ∈ unitaryGroup (Qubits 1) ℂ := by
  have hX := (gates_unitary 1 Gate.X).1
  have hH := (gates_unitary 1 Gate.H).1
  refine ⟨norm_ket _, ?_, hX⟩
  have h := mem_unitaryGroup_iff'.1 hH
  have hn : ‖act Gate.H.mat (ket ![0])‖ = ‖(ket ![0] : State 1)‖ := by
    have hi : inner ℂ (act Gate.H.mat (ket ![0])) (act Gate.H.mat (ket ![0])) =
        inner ℂ (ket ![0] : State 1) (ket ![0]) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        star_act, ← act_mul_apply', ← star_eq_conjTranspose, h, act_one, one_apply_eq_self]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast hi)
  rw [← hadamard_ket0, hn, norm_ket]

/-! ## `ψ = |0⟩` and `ψ = |+⟩` -/

/-- `ψ = |0⟩`: the output `X^m H|0⟩` that `Nielsen11` claims is `|+⟩` for both outcomes. -/
theorem predicted_ket0 (m : Fin 2) :
    act (Gate.X.mat ^ (m : ℕ) * Gate.H.mat) (ket ![0]) = plus := by
  rw [act_mul_apply', hadamard_ket0]
  fin_cases m
  · simp [act_one]
  · simp [pauliX_plus]

/-- `ψ = |0⟩`: the two pre-measurement formulas of `Nielsen11` agree; both are `|+⟩ ⊗ |+⟩`. -/
theorem nielsen11_formulas_ket0 :
    (ket ![0] : State 1) ![0] • tensor plus plus + (ket ![0] : State 1) ![1] • tensor minus minus =
        tensor plus plus ∧
      s • (tensor (ket ![0]) (act Gate.H.mat (ket ![0])) +
          tensor (ket ![1]) (act (Gate.X.mat * Gate.H.mat) (ket ![0]))) = tensor plus plus := by
  refine ⟨?_, ?_⟩
  · rw [ket_apply, ket_apply]
    simp
  · rw [act_mul_apply', hadamard_ket0, pauliX_plus, ← tensor_add_left, ← tensor_smul_left, plus]

/-- `ψ = |+⟩`: the output `X^m H|+⟩` that `Nielsen11` claims is `|m⟩`, so the two qubits end in
`|m⟩ ⊗ |m⟩`. -/
theorem predicted_plus (m : Fin 2) :
    act (Gate.X.mat ^ (m : ℕ) * Gate.H.mat) plus = ket ![m] := by
  rw [act_mul_apply', hadamard_plus]
  fin_cases m
  · simp [act_one]
  · simp [pauliX_ket0]

/-! ## `θ = 0` and `θ = π/2` -/

theorem zRotMat_zero : zRotMat 0 = 1 := by
  simp [zRotMat]

/-- `θ = 0`: Eq. (12)'s circuit is Eq. (11)'s. -/
theorem nielsen12Op_zero : nielsen12Op 0 = Circuit.eval gm nielsen11 := by
  rw [nielsen12Op, zRotMat_zero, mul_one]
  simp only [nielsen11, Circuit.eval, Instr.eval, one_mul]
  rfl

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

/-- `θ = π/2`: `Z_{π/2} = diag(e^{−iπ/4}, e^{iπ/4}) = e^{−iπ/4} R_{π/2}`. -/
theorem zRotMat_pi_div_two :
    zRotMat (Real.pi / 2) = Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) • phaseMat (Real.pi / 2) := by
  rw [zRotMat_eq_smul_phaseMat]
  congr 2
  push_cast
  ring

/-- `θ = π/2`: `Z_{π/2}` is not CIRCUIT's `R_{π/2}`: the global phase `e^{−iπ/4}` is not `1`. -/
theorem zRotMat_pi_div_two_ne : zRotMat (Real.pi / 2) ≠ phaseMat (Real.pi / 2) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [zRotMat_eq_diagonal] at h00
  simp [phaseMat] at h00
  have hre := congrArg Complex.re h00
  rw [Complex.exp_re] at hre
  simp at hre
  have h2 : Real.sqrt 2 = 2 := by
    rw [neg_div, Real.cos_neg, div_div, show (2 : ℝ) * 2 = 4 by norm_num,
      Real.cos_pi_div_four] at hre
    linarith
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h2] at this
  norm_num at this

/-- `θ = π/2`, `ψ = |0⟩`: the output `X^m H Z_{π/2}|0⟩` that `Nielsen12` claims is `e^{−iπ/4}|+⟩`,
Eq. (11)'s output `|+⟩` times the phase of `Z_{π/2}` on `|0⟩`. -/
theorem predicted12_ket0 (m : Fin 2) :
    act (Gate.X.mat ^ (m : ℕ) * Gate.H.mat * op1 (zRotMat (Real.pi / 2))) (ket ![0]) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) • plus := by
  have hz : act (op1 (zRotMat (Real.pi / 2))) (ket ![0]) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I / 4) • ket ![0] := by
    rw [act_op1_ket, zRotMat_eq_diagonal]
    simp
    congr 2
    ring
  rw [act_mul_apply', hz, map_smul, predicted_ket0]

/-! ## Qubit order -/

lemma agree_wires10 (x y : Qubits 2) : Agree wires10 x y := by
  intro j hj
  exact absurd (by simp [wires10]) (hj (Equiv.swap 0 1 j))

/-- `wires10` puts the control on wire `1`: `CNOT` placed there maps `|0, 1⟩` to `|1, 1⟩`. -/
theorem cnot10_ket01 : act (embed wires10 Gate.CNOT.mat) (ket ![0, 1]) = ket ![1, 1] := by
  have hC := gate_actions.2.2.2.2.1 1 0
  ext x
  rw [act_ket]
  show embed wires10 Gate.CNOT.mat x ![0, 1] = _
  rw [embed_apply, ite_eq_left (agree_wires10 _ _)]
  have h1 : (![0, 1] : Qubits 2) ∘ wires10 = ![1, 0] := by
    funext i
    fin_cases i <;> simp [wires10]
  rw [h1]
  have h2 := congrArg (fun φ : State 2 => φ (x ∘ wires10)) hC
  simp only [act_ket] at h2
  rw [show Gate.CNOT.mat (x ∘ wires10) ![1, 0] = ket ![1, 1 + 0] (x ∘ wires10) from h2]
  simp only [ket_apply, add_zero]
  congr 1
  apply propext
  simp [funext_iff, Fin.forall_fin_two, wires10, and_comm]

/-- `wires01` puts the control on wire `0`: `CNOT` placed there maps `|1, 0⟩` to `|1, 1⟩`. -/
theorem cnot01_ket10 : act (embed wires01 Gate.CNOT.mat) (ket ![1, 0]) = ket ![1, 1] := by
  rw [wires01, embed_refl, gate_actions.2.2.2.2.1 1 0, add_zero]

/-- `measProj wire1` reads the second bit: on `|0, 1⟩` the outcome `1` keeps the state and the
outcome `0` annihilates it. -/
theorem measure_wire1 :
    measProj wire1 ![1] (ket ![0, 1]) = ket ![0, 1] ∧ measProj wire1 ![0] (ket ![0, 1]) = 0 := by
  refine ⟨?_, ?_⟩ <;> ext x <;> rw [measProj_apply] <;> split_ifs with h
  · rfl
  · rw [ket_apply, ite_eq_right (by rintro rfl; exact h (by decide))]
  · rw [ket_apply, ite_eq_right (by rintro rfl; exact absurd h (by decide))]
    simp
  · rfl

/-- `tensor u v` puts `u` on wire `0`. -/
theorem tensor_ket_ket (a b : Fin 2) : tensor (ket ![a]) (ket ![b]) = ket ![a, b] := by
  rw [tensor_ket, vec2_eq_append]

/-! ## Counts -/

theorem counts : zTele.count isCNOT = 1 ∧ xTele.count isCNOT = 1 ∧ isCNOT 1 Gate.H = false :=
  ⟨rfl, rfl, rfl⟩

end

end QCertBench.ONEBITTELE.Sanity
