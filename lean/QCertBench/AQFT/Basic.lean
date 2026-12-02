import QCertBench.AQFT.Statement
import QCertBench.QFT.Main

/-!
# AQFT: which gates are deleted (`Construction`, `Unitary`)

Coppersmith (arXiv:quant-ph/0201067v1, p. 4): "we simply delete those matrices `Q_JK` with
`K ≥ J + m`". In item QFT's circuit the controlled `R_{j+2}` of wire `t`'s pass acts between wires
`t + 1 + j` and `t`, at distance `d = j + 1`, with phase `2π/2^{j+2} = π/2^{j+1}`; `keep m` deletes
it exactly when `j + 1 ≥ m`, and keeps every Hadamard and every SWAP.
-/

namespace QCertBench.AQFT

open QCertBench.CIRCUIT QCertBench.QFT Matrix

noncomputable section

variable {n : ℕ}

lemma keep_hInstr (m : ℕ) (t : Fin n) : keep m (hInstr t) = true := rfl

lemma keep_swapInstr (m : ℕ) (i : Fin (n / 2)) : keep m (swapInstr i) = true := rfl

/-- `2π/2^{k+1} = π/2^k`: `R_{d+1}` is the controlled phase `π/2^d`. -/
lemma two_pi_div_pow_succ (k : ℕ) : 2 * Real.pi / 2 ^ (k + 1) = Real.pi / 2 ^ k := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The controlled `R_{j+2}` of wire `t`'s pass (distance `j + 1`) stays exactly when
`j + 1 < m`. -/
lemma keep_crInstr (m : ℕ) (t : Fin n) (j : Fin (n - 1 - t)) :
    keep m (crInstr t j) = decide ((j : ℕ) + 1 < m) := by
  have h : Real.pi / 2 ^ m < 2 * Real.pi / 2 ^ ((j : ℕ) + 2) ↔ (j : ℕ) + 1 < m := by
    rw [two_pi_div_pow_succ, div_lt_div_iff_of_pos_left Real.pi_pos (by positivity)
      (by positivity)]
    exact pow_lt_pow_iff_right₀ one_lt_two
  simp only [keep, crInstr, ctrlPhaseAngle, phaseAngle, Gate.R]
  exact decide_eq_decide.2 h

/-- The angle of the controlled `R_{j+2}`: `π/2^{j+1}`. -/
lemma ctrlPhaseAngle_crInstr (t : Fin n) (j : Fin (n - 1 - t)) :
    ctrlPhaseAngle (crInstr t j).gate = some (Real.pi / 2 ^ ((j : ℕ) + 1)) := by
  simp only [crInstr, ctrlPhaseAngle, phaseAngle, Gate.R]
  rw [two_pi_div_pow_succ]

/-- Wire `t`'s pass in the approximate circuit: the Hadamard, then the controlled `R_{j+2}` with
`j + 1 < m`. -/
def apass (m : ℕ) (t : Fin n) : Circuit Gate n :=
  hInstr t :: ((List.finRange (n - 1 - (t : ℕ))).filter
    (fun j : Fin (n - 1 - (t : ℕ)) => decide ((j : ℕ) + 1 < m))).map (crInstr t)

lemma filter_pass (m : ℕ) (t : Fin n) : (pass t).filter (keep m) = apass m t := by
  unfold QFT.pass apass
  rw [List.filter_cons, keep_hInstr, List.filter_map]
  simp only [↓reduceIte]
  congr 2
  exact List.filter_congr fun j _ => keep_crInstr m t j

lemma filter_reversal (m : ℕ) : (reversal n).filter (keep m) = reversal n := by
  rw [List.filter_eq_self]
  intro i hi
  simp only [reversal, List.mem_map] at hi
  obtain ⟨j, -, rfl⟩ := hi
  rfl

/-- The approximate circuit is QFT's with the controlled phases of distance `≥ m` deleted. -/
lemma aqftCircuit_eq (m : ℕ) :
    aqftCircuit n m = (List.finRange n).flatMap (apass m) ++ reversal n := by
  rw [aqftCircuit, qftCircuit, List.filter_append, passes, List.filter_flatMap,
    filter_reversal]
  congr 1
  congr 1
  funext t
  exact filter_pass m t

theorem construction : Construction := fun _ m => aqftCircuit_eq m

/-- For `m ≥ n` nothing is deleted. -/
lemma aqftCircuit_of_le {m : ℕ} (h : n ≤ m) : aqftCircuit n m = qftCircuit n := by
  rw [aqftCircuit, List.filter_eq_self]
  intro i hi
  rcases mem_qftCircuit hi with ⟨t, rfl⟩ | ⟨t, j, rfl⟩ | ⟨j, rfl⟩
  · rfl
  · rw [keep_crInstr, decide_eq_true_eq]
    have := j.isLt
    omega
  · rfl

lemma gate_mem_unitaryGroup : ∀ (k : ℕ) (g : Gate k), g.mat ∈ unitaryGroup (Qubits k) ℂ :=
  fun _ g => (gate_mat_mem_unitaryGroup_and_adjoint g).1

/-- **Cop p. 4**: "So the AFFT is again unitary." -/
theorem unitary : Unitary := fun _ _ =>
  Circuit.eval_mem_unitaryGroup _ gate_mem_unitaryGroup _

end

end QCertBench.AQFT
