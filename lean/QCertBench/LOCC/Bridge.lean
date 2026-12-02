import QCertBench.LOCC.Forward

/-!
# LOCC: the bridge to DENSITY's registers (R4)

For the MBRES items, whose systems are CIRCUIT's qubit registers: a vector `ψ` on `m + n` qubits, with Alice holding
the first `m` wires and Bob the last `n` (DENSITY's convention), is the pair state `(x, y) ↦ ψ(x ++ y)`. Its reduced
state `ρ_ψ` is DENSITY's `trB |ψ⟩⟨ψ|`, and a unit vector gives a state.
-/

namespace QCertBench.LOCC

open QCertBench.CIRCUIT QCertBench.DENSITY

/-- **Bridge to DENSITY**: Alice's reduced state of a register vector is DENSITY's `trB (ketbra ψ)`. -/
theorem reducedA_registers {m n : ℕ} (ψ : State (m + n)) :
    reducedA (fun x : Qubits m × Qubits n => ψ (Fin.append x.1 x.2)) = trB (ketbra ψ) := by
  ext a a'
  simp [reducedA, trB, ketbra]

/-- A unit vector of the joined register is a state of the pair. -/
theorem isState_registers {m n : ℕ} (ψ : State (m + n)) (hψ : ‖ψ‖ = 1) :
    IsState (fun x : Qubits m × Qubits n => ψ (Fin.append x.1 x.2)) := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hψ
  rw [IsState, ← hψ]
  exact Fintype.sum_equiv (Fin.appendEquiv m n) _ _ fun _ => rfl

end QCertBench.LOCC
