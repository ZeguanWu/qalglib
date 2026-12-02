import QCertBench.TELEPORT.Statement
import QCertBench.CIRCUIT.Main

/-!
# TELEPORT: sanity checks

Written before the proof and independent of it: this file uses the frozen statement and CIRCUIT's
accepted results only.

* **The hypothesis can hold** (AGENTS.md §4): `|α|² + |β|² = 1` holds for `|0⟩`, `|1⟩` and
  `|+⟩ = H|0⟩` (`hyp_zero`, `hyp_one`, `hyp_plus`; `qubit_zero`, `qubit_one`, `qubit_plus`), and
  it says exactly that `|ψ⟩` is a unit vector (`norm_qubit_sq`). It is not vacuous either way:
  `α = β = 1` fails it (`hyp_fails`).
* **The probabilities.** For every input that satisfies the hypothesis, `|ψ₂⟩` is a unit vector
  and the four outcome probabilities sum to `1`, by CIRCUIT's Born rule (`prob_sum`); in particular
  for `|0⟩`, `|1⟩` and `|+⟩` (`prob_sum_zero`, `prob_sum_one`, `prob_sum_plus`). The claimed
  value `1/4` for each outcome is consistent with this (`quarter_sum`).
* **The success condition is not trivial.** The target `|m₁m₂⟩|ψ⟩` of `Recovery` depends on the
  input (`target_ne`). Bob's uncorrected states of `BobState` are not `|ψ⟩` in general: for `|+⟩`
  and outcome `10` he holds `Z|+⟩ ≠ |+⟩`, and for `|0⟩` and outcome `01` he holds `X|0⟩ ≠ |0⟩`
  (`uncorrected_ne_plus`, `uncorrected_ne_zero`), so the correction does something.
* **Reading R4** (added after the freeze, CIRCUIT only): Alice's joint measurement of wires 0
  and 1 is the product, in either order, of the one-wire measurements that Fig. 1.13 draws
  (`joint_meas`).
-/

namespace QCertBench.TELEPORT.Sanity

open QCertBench.CIRCUIT QCertBench.PAULI QCertBench.TELEPORT Matrix
open scoped InnerProductSpace

noncomputable section

/-! ## Norms of basis combinations -/

/-- A unitary preserves norms (as in `LCUEXACT.norm_act_of_mem`; repeated here to keep this file
on CIRCUIT alone). -/
lemma norm_act_unitary {n : ℕ} {U : Op n} (hU : U ∈ unitaryGroup (Qubits n) ℂ) (φ : State n) :
    ‖act U φ‖ = ‖φ‖ := by
  have hUU : Uᴴ * U = 1 := by
    rw [← star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.1 hU
  have h : ⟪act U φ, act U φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_act, ← mul_apply_eq_comp, ← act_mul, hUU, act_one, one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖act U φ‖ ^ 2 = ‖φ‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

lemma inner_ket_ket {n : ℕ} {x y : Qubits n} (h : x ≠ y) : ⟪ket x, ket y⟫_ℂ = 0 := by
  show ⟪EuclideanSpace.single x 1, ket y⟫_ℂ = 0
  rw [EuclideanSpace.inner_single_left, ket_apply, ite_eq_right h, mul_zero]

lemma norm_sq_two {n : ℕ} (a b : ℂ) {x y : Qubits n} (h : x ≠ y) :
    ‖a • ket x + b • ket y‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h0 : ⟪a • ket x, b • ket y⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_ket_ket h, mul_zero, mul_zero]
  rw [norm_add_sq (𝕜 := ℂ), h0, map_zero, mul_zero, add_zero, norm_smul, norm_smul, norm_ket,
    norm_ket, mul_one, mul_one]

lemma norm_inv_sqrt_two_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-! ## The hypothesis can hold -/

theorem hyp_zero : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by
  simp

theorem hyp_one : ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1 := by
  simp

theorem hyp_plus :
    ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 + ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 := by
  rw [norm_inv_sqrt_two_sq]
  norm_num

theorem hyp_fails : ¬ (‖(1 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1) := by
  norm_num

theorem qubit_zero : qubit 1 0 = ket ![0] := by
  simp [qubit]

theorem qubit_one : qubit 0 1 = ket ![1] := by
  simp [qubit]

/-- `|+⟩ = H|0⟩`. -/
theorem qubit_plus :
    qubit ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = act Gate.H.mat (ket ![0]) := by
  rw [gate_actions.1 0]
  simp [qubit, smul_add]

/-- The hypothesis is `‖ψ‖ = 1`. -/
theorem norm_qubit_sq (α β : ℂ) : ‖qubit α β‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 :=
  norm_sq_two α β vec1_zero_ne_one

/-! ## The probabilities sum to one -/

lemma norm_bell00 : ‖bell00‖ = 1 := by
  have hne : (![0, 0] : Qubits 2) ≠ ![1, 1] := by
    intro h
    have := congrFun h 0
    simp at this
  have h2 : ‖bell00‖ ^ 2 = 1 ^ 2 := by
    rw [bell00, smul_add, norm_sq_two _ _ hne, norm_inv_sqrt_two_sq]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2

lemma aliceCircuit_unitary :
    Circuit.eval (fun _ g => g.mat) aliceCircuit ∈ unitaryGroup (Qubits 3) ℂ :=
  (sequential Gate (fun _ g => g.mat) 3).2 (fun k g => (gates_unitary k g).1) aliceCircuit

theorem norm_psi2 {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : ‖psi2 α β‖ = 1 := by
  have hq : ‖qubit α β‖ = 1 := by
    have h2 : ‖qubit α β‖ ^ 2 = 1 ^ 2 := by rw [norm_qubit_sq, h, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2
  rw [psi2, norm_act_unitary aliceCircuit_unitary, psi0, norm_tensor, hq, norm_bell00, mul_one]

/-- Pairs of bits are the outcomes of two wires. -/
def pairEquiv : Fin 2 × Fin 2 ≃ Qubits 2 where
  toFun p := ![p.1, p.2]
  invFun m := (m 0, m 1)
  left_inv _ := rfl
  right_inv m := by
    funext i
    fin_cases i <;> simp

lemma sum_qubits2 {M : Type*} [AddCommMonoid M] (f : Qubits 2 → M) :
    ∑ m, f m = ∑ a : Fin 2, ∑ b : Fin 2, f ![a, b] := by
  rw [← pairEquiv.sum_comp]
  exact Fintype.sum_prod_type' (fun a b => f ![a, b])

/-- CIRCUIT's Born rule: for every normalized input the four outcome probabilities sum to 1. -/
theorem prob_sum {α β : ℂ} (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    ∑ m₁ : Fin 2, ∑ m₂ : Fin 2, prob (measProj aliceWires) (psi2 α β) ![m₁, m₂] = 1 := by
  rw [← sum_qubits2 (fun m => prob (measProj aliceWires) (psi2 α β) m)]
  exact (born_rule (State 3) (Qubits 2) (measProj aliceWires) (psi2 α β)
    (register_measurement 2 3 aliceWires).1 (norm_psi2 h)).2.1

theorem prob_sum_zero :
    ∑ m₁ : Fin 2, ∑ m₂ : Fin 2, prob (measProj aliceWires) (psi2 1 0) ![m₁, m₂] = 1 :=
  prob_sum hyp_zero

theorem prob_sum_one :
    ∑ m₁ : Fin 2, ∑ m₂ : Fin 2, prob (measProj aliceWires) (psi2 0 1) ![m₁, m₂] = 1 :=
  prob_sum hyp_one

theorem prob_sum_plus :
    ∑ m₁ : Fin 2, ∑ m₂ : Fin 2, prob (measProj aliceWires)
      (psi2 ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ![m₁, m₂] = 1 :=
  prob_sum hyp_plus

/-- Four outcomes of probability `1/4` each: consistent with `prob_sum`. -/
theorem quarter_sum : ∑ _m₁ : Fin 2, ∑ _m₂ : Fin 2, (1 / 4 : ℝ) = 1 := by
  simp only [Fin.sum_univ_two]
  norm_num

/-! ## The success condition is not trivial -/

/-- The target of `Recovery` depends on the input: `|m₁m₂⟩|0⟩ ≠ |m₁m₂⟩|1⟩`. -/
theorem target_ne (m₁ m₂ : Fin 2) :
    (tensor (ket ![m₁, m₂]) (qubit 1 0) : State 3) ≠ tensor (ket ![m₁, m₂]) (qubit 0 1) := by
  rw [qubit_zero, qubit_one, tensor_ket, tensor_ket]
  intro h
  have h1 := congrArg (fun φ : State (2 + 1) => φ (Fin.append ![m₁, m₂] ![0])) h
  have hne : Fin.append (![m₁, m₂] : Qubits 2) (![0] : Qubits 1) ≠ Fin.append ![m₁, m₂] ![1] := by
    intro he
    have := congrFun he (Fin.natAdd 2 0)
    rw [Fin.append_right, Fin.append_right] at this
    simp at this
  simp [ket_apply, hne] at h1

/-- For `|+⟩` and outcome `m₁m₂ = 10`, Bob's uncorrected state `X⁰Z¹|+⟩ = |−⟩` is not `|+⟩`. -/
theorem uncorrected_ne_plus :
    act (op1 (pauliXMat ^ (0 : ℕ) * pauliZMat ^ (1 : ℕ)))
        (qubit ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ≠
      qubit ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  intro h
  have h1 := congrArg (fun φ : State 1 => φ ![1]) h
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 := by
    simp
  simp [qubit, act_op1_ket, pauliZMat, ket_apply] at h1
  exact hc (by linear_combination -h1 / 2)

/-- For `|0⟩` and outcome `m₁m₂ = 01`, Bob's uncorrected state `X¹Z⁰|0⟩ = |1⟩` is not `|0⟩`. -/
theorem uncorrected_ne_zero :
    act (op1 (pauliXMat ^ (1 : ℕ) * pauliZMat ^ (0 : ℕ))) (qubit 1 0) ≠ qubit 1 0 := by
  intro h
  have h1 := congrArg (fun φ : State 1 => φ ![0]) h
  simp [qubit, act_op1_ket, pauliXMat, ket_apply] at h1

/-! ## Reading R4: one joint measurement or two meters

Added 2026-11-08, after the freeze; it uses CIRCUIT only. Fig. 1.13 draws one meter on each of
Alice's two lines. The statement measures both lines at once (`measProj aliceWires`). The two are
the same measurement: the joint projection for `m₁m₂` is the product, in either order, of the
projection for `m₁` on wire 0 and the one for `m₂` on wire 1. So the probabilities and
post-measurement states agree. -/

/-- `|c⟩⟨c|` on the wires `w` is the diagonal projection onto the labels that read `c` there. -/
lemma embed_proj {k n : ℕ} (w : Fin k ↪ Fin n) (c : Qubits k) :
    embed w (proj c) = Matrix.diagonal fun x => if x ∘ w = c then 1 else 0 := by
  ext x y
  rw [embed_apply, Matrix.diagonal_apply, proj, Matrix.single_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Agree.refl, eq_comm]
  · rw [ite_eq_right hxy]
    split_ifs with hA h2
    · exact absurd (eq_of_agree_of_comp_eq hA (h2.1.symm.trans h2.2)) hxy
    · rfl
    · rfl

theorem joint_meas (a b : Fin 2) :
    measProj aliceWires ![a, b] = measProj (wire 0) ![a] * measProj (wire 1) ![b] ∧
      measProj aliceWires ![a, b] = measProj (wire 1) ![b] * measProj (wire 0) ![a] := by
  have key : ∀ x : Qubits 3,
      (if x ∘ aliceWires = ![a, b] then (1 : ℂ) else 0) =
        (if x ∘ wire 0 = ![a] then 1 else 0) * (if x ∘ wire 1 = ![b] then 1 else 0) := by
    intro x
    have hiff : x ∘ aliceWires = ![a, b] ↔ x ∘ wire 0 = ![a] ∧ x ∘ wire 1 = ![b] := by
      constructor
      · intro h
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i
        · exact congrFun h 0
        · exact congrFun h 1
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i
        · exact congrFun h0 0
        · exact congrFun h1 0
    by_cases h0 : x ∘ wire 0 = ![a] <;> by_cases h1 : x ∘ wire 1 = ![b] <;> simp [hiff, h0, h1]
  simp only [measProj, ← act_mul, embed_proj, Matrix.diagonal_mul_diagonal]
  constructor
  · congr 2
    funext x
    exact key x
  · congr 2
    funext x
    rw [key x, mul_comm]

end

end QCertBench.TELEPORT.Sanity
