import QCertBench.TAYLORSIM.Statement
import QCertBench.CIRCUIT.Basic

/-!
# TAYLORSIM: sanity checks

Non-vacuity, written before the freeze:
* `hypotheses_hold`: for every `n`, `t ≥ 0` and `ε > 0`, the case `L = 1`, `α₁ = 1`, `H₁ = 𝟙` with the
  oracle `O = 𝟙` and the unit state `|0⟩` satisfies every hypothesis of `Simulation`.
* `tiny_time`: at `t = 1/100` (with `L = 1`, `α₁ = 1`) there is one segment.
* `time_zero`: at `t = 0` there are no segments.
* `ancillas_one`: for `L = 1` a segment has `1 + K` ancillas, while the printed `log(L)` of (22) is `0`;
  hence the `+ 1` in `QubitBound`.
-/

namespace QCertBench.TAYLORSIM.Sanity

open Matrix QCertBench.CIRCUIT QCertBench.Query

noncomputable section

/-- The single coefficient `α₁ = 1`. -/
abbrev α1 : Fin 1 → ℝ := fun _ => 1

/-- The single term `H₁ = 𝟙`. -/
abbrev H1 (n : ℕ) : Fin 1 → Op n := fun _ => 1

/-- `H = 𝟙` for `L = 1`, `α₁ = 1`, `H₁ = 𝟙`. -/
lemma ham_one (n : ℕ) : ham α1 (H1 n) = 1 := by
  simp [ham]

/-- **All hypotheses of `Simulation` hold together**, for every `n`, `t ≥ 0` and `ε > 0`: `L = 1`,
`α₁ = 1 > 0`, `H₁ = 𝟙` unitary, `H = 𝟙` Hermitian, `O = 𝟙` a `select(H)` oracle, `ψ = |0⟩` a unit state. -/
theorem hypotheses_hold (n : ℕ) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 < ε) :
    (∀ i, 0 < α1 i) ∧ 0 ≤ t ∧ 0 < ε ∧
      (∀ i, H1 n i ∈ unitaryGroup (Qubits n) ℂ) ∧ (ham α1 (H1 n)).IsHermitian ∧
      IsSelectH (d := Nat.clog 2 1) (H1 n) (1 : Op (Nat.clog 2 1 + n)) ∧
      ‖(ket (0 : Qubits n) : State n)‖ = 1 := by
  refine ⟨fun _ => one_pos, ht, hε, fun _ => one_mem _, ?_, ⟨one_mem _, fun x _ ψ => ?_⟩, norm_ket 0⟩
  · rw [ham_one]
    exact isHermitian_one
  · simp [act_one]

/-- **A tiny time**: `t = 1/100` gives `T = 1/100 < ln 2` and one segment. -/
theorem tiny_time : bigT α1 (1 / 100) = 1 / 100 ∧ numSeg (bigT α1 (1 / 100)) = 1 := by
  have hT : bigT α1 (1 / 100) = 1 / 100 := by simp [bigT]
  refine ⟨hT, ?_⟩
  rw [hT, numSeg, Nat.ceil_eq_iff one_ne_zero]
  have hl : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 < Real.log 2 := by linarith
  constructor
  · norm_num
    positivity
  · rw [Nat.cast_one, div_le_one hl0]
    linarith

/-- **Time zero**: no segments. -/
theorem time_zero {L : ℕ} (α : Fin L → ℝ) : numSeg (bigT α 0) = 0 := by
  simp [numSeg, bigT]

/-- **`L = 1`**: one label, no label qubits, `1 + K` ancillas; the printed `log(L)` is `0`. -/
theorem ancillas_one (K : ℕ) : ancillas 1 K = 1 + K ∧ Real.logb 2 (1 : ℕ) = 0 := by
  refine ⟨by simp [ancillas], by simp⟩

end

end QCertBench.TAYLORSIM.Sanity
