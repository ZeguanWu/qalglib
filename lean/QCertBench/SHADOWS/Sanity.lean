import QCertBench.SHADOWS.PauliChan

/-!
# SHADOWS: sanity checks (the hypotheses can hold together)

* For every `n` (in particular `n = 1`), the random Pauli basis is a measurement primitive, and all
  hypotheses of Theorem 1 hold at once with `M = 1`, `O_1 = I`, `ρ = |0…0⟩⟨0…0|`, `ε = δ = 1`, `N = 1`,
  `K = 2`: `O_1 − tr(O_1)/2^n I = 0` has shadow norm `0`.
* The hypotheses of Lemma 1, Proposition 2's locality, Proposition 3 and Lemma 4 hold at once
  (a state, a Hermitian operator, an embedding of `k ≤ n` wires).
* Small values: `f(p, p) = 3^{|p|}` and `|0| = 0`.
-/

namespace QCertBench.SHADOWS

open Matrix QCertBench.CIRCUIT QCertBench.DENSITY QCertBench.PAULI

noncomputable section

variable {n : ℕ}

lemma traceless_one : traceless (1 : Op n) = 0 := by
  rw [traceless, trace_one_op, div_self (pow_ne_zero n two_ne_zero), one_smul, sub_self]

lemma shadowSq_zero_pauli : shadowSq (pauliU (n := n)) pauliW 0 = 0 := by
  have h0 : ∀ σ : Op n, snFun pauliU pauliW 0 σ = 0 := by
    intro σ
    simp [snFun, chanInv_zero pauli_bijective]
  rw [shadowSq_eq, show snFun pauliU pauliW (0 : Op n) = fun _ => 0 from funext h0,
    Set.Nonempty.image_const
    (⟨_, isDensity_ket0⟩ : ({σ | IsDensity σ} : Set (Op n)).Nonempty), csSup_singleton]

/-- All hypotheses of Theorem 1 hold together, for every `n`. -/
theorem theorem1_hyps (n : ℕ) :
    let O : Fin 1 → Op n := fun _ => 1
    IsPrimitive (pauliU (n := n)) pauliW ∧ (∀ i, (O i).IsHermitian) ∧
      IsDensity (ketbra (EuclideanSpace.single (0 : Qubits n) (1 : ℂ))) ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ 0 < (1 : ℕ) ∧
      (∀ i, 34 / (1 : ℝ) ^ 2 * shadowSq pauliU pauliW (traceless (O i)) ≤ ((1 : ℕ) : ℝ)) ∧
      2 * Real.log (2 * ((1 : ℕ) : ℝ) / 1) ≤ ((2 : ℕ) : ℝ) := by
  intro O
  refine ⟨pauliPrimitive n, fun _ => isHermitian_one, isDensity_ket0, one_pos, le_rfl, one_pos,
    le_rfl, one_pos, fun _ => ?_, ?_⟩
  · simp only [O, traceless_one, shadowSq_zero_pauli]
    norm_num
  · have := Real.log_two_lt_d9
    norm_num
    linarith

/-- The single-qubit case `n = 1` explicitly. -/
example : IsPrimitive (pauliU (n := 1)) pauliW := pauliPrimitive 1

/-- The hypotheses of Lemma 1, Lemma 4, Proposition 2's locality and Proposition 3 hold together:
a state, a Hermitian operator, and an embedding of `k ≤ n` wires. -/
example (n k : ℕ) (hk : k ≤ n) :
    IsPrimitive (pauliU (n := n)) pauliW ∧
      IsDensity (ketbra (EuclideanSpace.single (0 : Qubits n) (1 : ℂ))) ∧
      (1 : Op n).IsHermitian ∧ (1 : Op k).IsHermitian ∧ Nonempty (Fin k ↪ Fin n) :=
  ⟨pauliPrimitive n, isDensity_ket0, isHermitian_one, isHermitian_one, ⟨Fin.castLEEmb hk⟩⟩

/-- `f(p, p) = 3^{|p|}`. -/
example (p : PauliIndex n) : lemma4Coeff p p = 3 ^ pauliWeight p := by
  rw [lemma4Coeff, ite_eq_right (by simp), pauliWeight]
  congr 2
  ext j
  simp

/-- The identity string has weight `0`. -/
example : pauliWeight (fun _ : Fin n => (0 : Fin 4)) = 0 := by
  simp [pauliWeight]

end

end QCertBench.SHADOWS
