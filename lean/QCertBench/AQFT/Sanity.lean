import QCertBench.AQFT.Main

/-!
# AQFT: sanity checks (not part of the proof)

Written before the freeze (AGENTS.md §3 step 2.3). They show that the hypotheses of
`QCertBench.AQFT.Statement` and `QCertBench.AQFT.Derived` can hold together, and that the
definitions of `QCertBench.AQFT.Defs` are the objects the sources mean:
* `n = 2`, `m = 1`: the only controlled phase, `R_2` (distance 1), is deleted, leaving two
  Hadamards and the SWAP;
* `m ≥ n`: nothing is deleted, so the circuit is item QFT's and its error is `0`;
* `n = 4`, `m = 2`: Barenco et al.'s Figure 2 (only the phases between neighbouring qubits stay);
* `n = 1`, `m = 1`: Coppersmith's `AFFT_1` is the Hadamard gate.

Change after the proof (2026-11-09): the helper lemmas these checks first proved here
(`keep_hInstr`, `keep_swapInstr`, `two_pi_div_pow_succ`, `keep_crInstr`, `aqftCircuit_of_le`) moved
unchanged to `QCertBench.AQFT.Basic`, and this file imports `QCertBench.AQFT.Main`, so that both can
be imported together. The checks themselves did not change.
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

/-! ## Which gates are deleted (`keep_crInstr`, in `Basic`) -/

/-- The controlled `R_{j+2}` of wire `t`'s pass acts on wires `t + 1 + j` (control) and `t`, at
distance `d = j + 1`, with phase `π/2^d`. -/
example {n : ℕ} (t : Fin n) (j : Fin (n - 1 - t)) :
    List.ofFn (fun i => ((crInstr t j).wires i : ℕ)) = [(t : ℕ) + 1 + j, t] ∧
      ctrlPhaseAngle (crInstr t j).gate = some (Real.pi / 2 ^ ((j : ℕ) + 1)) := by
  refine ⟨rfl, ?_⟩
  simp only [crInstr, ctrlPhaseAngle, phaseAngle, Gate.R]
  rw [two_pi_div_pow_succ]

/-! ## `n = 2`, `m = 1` -/

lemma qftCircuit_two :
    qftCircuit 2 = [hInstr 0, crInstr 0 ⟨0, by decide⟩, hInstr 1, swapInstr ⟨0, by decide⟩] :=
  rfl

/-- With `m = 1` the controlled `R_2` (distance `1 ≥ m`) is deleted. -/
lemma aqftCircuit_two_one : aqftCircuit 2 1 = [hInstr 0, hInstr 1, swapInstr ⟨0, by decide⟩] := by
  rw [aqftCircuit, qftCircuit_two]
  simp [List.filter_cons, keep_hInstr, keep_crInstr, keep_swapInstr]

/-- The hypotheses `1 ≤ m ≤ n` of `Counts` hold at `n = 2`, `m = 1`, with BEST's counts:
`2` Hadamards, `(2·2 − 1)(1 − 1)/2 = 0` controlled phases, `1` SWAP, `3` gates. -/
example : Circuit.count (fun _ g => isH g) (aqftCircuit 2 1) = 2 ∧
    Circuit.count (fun _ g => (ctrlPhaseAngle g).isSome) (aqftCircuit 2 1) =
      (2 * 2 - 1) * (1 - 1) / 2 ∧
    Circuit.count (fun _ g => isSWAP g) (aqftCircuit 2 1) = 2 / 2 ∧
    Circuit.size (aqftCircuit 2 1) = 2 + (2 * 2 - 1) * (1 - 1) / 2 + 2 / 2 := by
  rw [aqftCircuit_two_one]
  decide

/-- The premise of `PerGate` can hold: at `n = 2`, `m = 1` the gate `R_2` of item QFT's circuit
is deleted. -/
example : ∃ i ∈ qftCircuit 2, keep 1 i = false :=
  ⟨crInstr 0 ⟨0, by decide⟩, by rw [qftCircuit_two]; simp, by rw [keep_crInstr]; decide⟩

/-! ## `m ≥ n`: nothing is deleted, the error is `0` -/

example {n m : ℕ} (h : n ≤ m) :
    ‖Circuit.eval (fun _ g => g.mat) (aqftCircuit n m) - qftOp n‖ = 0 ∧
      Real.pi * ∑ d ∈ Finset.Ico m n, ((n : ℝ) - d) / 2 ^ d = 0 := by
  rw [aqftCircuit_of_le h, eval_qftCircuit, sub_self, norm_zero, Finset.Ico_eq_empty_of_le h,
    Finset.sum_empty, mul_zero]
  exact ⟨rfl, rfl⟩

/-- At `m = n` BEST's count `(2n − m)(m − 1)/2` is item QFT's `n(n − 1)/2`. -/
example (n : ℕ) : (2 * n - n) * (n - 1) / 2 = n * (n - 1) / 2 := by
  rw [show 2 * n - n = n by omega]

/-! ## Barenco et al., Figure 2 (`n = 4`, `m = 2`) -/

/-- BEST Figure 2: with `m = 2` only the phases between neighbouring qubits (`θ_32`, `θ_21`, `θ_10`
in BEST's labels) stay. Each instruction lists its wires, control first. -/
example : (aqftCircuit 4 2).map (fun i => List.ofFn fun j => (i.wires j : ℕ)) =
    [[0], [1, 0], [1], [2, 1], [2], [3, 2], [3], [0, 3], [1, 2]] := by
  have h : qftCircuit 4 =
      [hInstr 0, crInstr 0 ⟨0, by decide⟩, crInstr 0 ⟨1, by decide⟩, crInstr 0 ⟨2, by decide⟩,
        hInstr 1, crInstr 1 ⟨0, by decide⟩, crInstr 1 ⟨1, by decide⟩,
        hInstr 2, crInstr 2 ⟨0, by decide⟩, hInstr 3,
        swapInstr ⟨0, by decide⟩, swapInstr ⟨1, by decide⟩] := rfl
  rw [aqftCircuit, h]
  simp [List.filter_cons, keep_hInstr, keep_crInstr, keep_swapInstr]
  decide

/-! ## `AFFT_1` on one qubit is the Hadamard gate -/

example : afftOp 1 1 = op1 hadamardMat := by
  ext x y
  rw [qubits1_eq x, qubits1_eq y, op1_apply]
  generalize x 0 = a
  generalize y 0 = b
  have hpi : Complex.exp (2 * Real.pi * Complex.I / 2) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 = Real.pi * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  fin_cases a <;> fin_cases b <;>
    simp [afftOp, afftSum, bit, hadamardMat, hpi]

/-! ## The hypotheses of `Cost` -/

example : ∃ (n : ℕ) (ε : ℝ), 1 ≤ n ∧ 0 < ε ∧ ε ≤ 1 := ⟨1, 1, le_rfl, one_pos, le_rfl⟩

end

end QCertBench.AQFT
