import QCertBench.QFT.Main
import QCertBench.DFT.Quantum

/-!
# QFT: sanity checks (not part of the proof)

The statement has no hypotheses: every claim holds for every `n` and every label. These checks
show instead that the definitions of `QCertBench.QFT.Defs` are the objects the sources mean
(AGENTS.md §3 step 2.3).
-/

namespace QCertBench.QFT

open QCertBench.CIRCUIT Matrix

noncomputable section

/-! ## Labels, `F_2` and product states -/

/-- de Wolf §4.5, "`k₁` being the most significant bit": the label `|1 0⟩` is the integer `2`. -/
example : ((labelEquiv 2 ![1, 0] : Fin (2 ^ 2)) : ℕ) = 2 := by
  rw [labelEquiv_apply]
  decide

/-- `F_2 = H` on one qubit (de Wolf §4.1, through DFT's `TwoIsHadamard`). -/
example : qftOp 1 = op1 hadamardMat := by
  ext x y
  rw [qftOp_apply, qubits1_eq x, qubits1_eq y, op1_apply]
  generalize x 0 = a
  generalize y 0 = b
  fin_cases a <;> fin_cases b <;> simp [CIRCUIT.toNat, DFT.root_two, hadamardMat]

/-- `prodState` is the tensor product of CIRCUIT's model: `⨂ (v ++ w) = (⨂ v) ⊗ (⨂ w)`. -/
example {m k : ℕ} (v : Fin m → Fin 2 → ℂ) (w : Fin k → Fin 2 → ℂ) :
    prodState (Fin.append v w) = tensor (prodState v) (prodState w) :=
  prodState_append v w

/-- A basis state is the product state of its bits. -/
example {n : ℕ} (x : Qubits n) : ket x = prodState (fun ℓ => basisVec (x ℓ)) :=
  ket_eq_prodState x

/-- `qubitPhase θ = (1/√2)(|0⟩ + e^{2πiθ}|1⟩)` is a unit vector of `ℂ²`. -/
example (θ : ℝ) : ∑ b : Fin 2, ‖qubitPhase θ b‖ ^ 2 = 1 := by
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have he : ‖Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  simp only [Fin.sum_univ_two, qubitPhase, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, norm_mul, he, mul_one, h2]
  norm_num

/-! ## Binary fractions -/

/-- de Wolf §4.5: "binary `0.101` is `1·2^{-1} + 0·2^{-2} + 1·2^{-3} = 5/8`". -/
example : binFrac (![1, 0, 1] : Qubits 3) 3 = 5 / 8 := by
  simp [binFrac, Fin.sum_univ_three]
  norm_num

/-- de Wolf's `n = 2` example, `F_4|k₁k₂⟩ = (1/√2)(|0⟩ + e^{2πi 0.k₂}|1⟩) ⊗ (1/√2)(|0⟩ +
e^{2πi 0.k₁k₂}|1⟩)`: the first factor reads `0.k₂ = k₂/2`, the second `0.k₁k₂ = k₁/2 + k₂/4`. -/
example (k : Qubits 2) :
    binFrac k 1 = ((k 1 : ℕ) : ℝ) / 2 ∧
      binFrac k 2 = ((k 0 : ℕ) : ℝ) / 2 + ((k 1 : ℕ) : ℝ) / 4 := by
  constructor
  · simp [binFrac, Finset.sum_filter, Fin.sum_univ_two]
  · simp [binFrac, Fin.sum_univ_two]
    norm_num

/-! ## The circuit is de Wolf's Figure 4.1 -/

/-- Figure 4.1 (`n = 3`), wires counted from `0`: `H` on wire 0, `R_2` on wire 0 controlled by
wire 1, `R_3` on wire 0 controlled by wire 2, `H` on wire 1, `R_2` on wire 1 controlled by wire 2,
`H` on wire 2, and the SWAP of wires 0 and 2. Each instruction lists its wires (control first). -/
example : (qftCircuit 3).map (fun i => List.ofFn fun j => (i.wires j : ℕ)) =
    [[0], [1, 0], [2, 0], [1], [2, 1], [2], [0, 2]] := by
  decide

example : (qftCircuit 3).map (fun i => (isH i.gate, ctrlPhaseAngle i.gate, isSWAP i.gate)) =
    [(true, none, false), (false, some (2 * Real.pi / 2 ^ 2), false),
      (false, some (2 * Real.pi / 2 ^ 3), false), (true, none, false),
      (false, some (2 * Real.pi / 2 ^ 2), false), (true, none, false), (false, none, true)] := by
  rfl

/-- `R_2 = diag(1, i)` (de Wolf §4.5): the controlled phase of angle `π/2`. -/
example : ctrlPhaseAngle (Gate.ctrl (Gate.R 2)) = some (Real.pi / 2) := by
  simp [ctrlPhaseAngle, phaseAngle, Gate.R]
  ring

/-- For `n = 3`: three Hadamards, three controlled phases, one SWAP; `7 ≤ 9` gates. -/
example : Circuit.size (qftCircuit 3) = 7 ∧ Circuit.size (qftCircuit 3) ≤ 3 ^ 2 := by
  decide

end

end QCertBench.QFT
