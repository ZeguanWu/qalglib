import QCertBench.ORDERFIND.Basic

/-!
# ORDERFIND: the cost of one run

The gate count of the circuit is `L` Hadamards, MODEXP's `modExpZero` and QFT's
`L + L(L−1)/2 + ⌊L/2⌋` gates (QFT's `CircuitClaim`), on MODEXP's `L + 5ℓ + 2` wires; the gate kinds
come from QFT's `CircuitClaim` and MODEXP's `GateSet`.
-/

namespace QCertBench.ORDERFIND

open QCertBench.CIRCUIT QCertBench.MODEXP

noncomputable section

/-- **The claim `Cost`.** -/
theorem cost : Cost := by
  intro ℓ L N x b
  refine ⟨?_, by simp only [Wires]; ring, ?_⟩
  · simp only [program, Circuit.size, List.length_append, Circuit.mapWires, List.length_map,
      hLayer, List.length_finRange]
    have h := ((QFT.circuitClaim L).2.2.2.2.2.2.2.1)
    rw [Circuit.size] at h
    rw [h]
  · intro i hi
    simp only [program, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · simp only [Circuit.mapWires, hLayer, List.map_map, List.mem_map, List.mem_finRange,
        true_and] at hi
      obtain ⟨t, rfl⟩ := hi
      left; rfl
    · right; right; right
      exact (MODEXP.gate_set_claim ℓ L N x b 0 0).2.2.2 i hi
    · simp only [Circuit.mapWires, List.mem_map] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      rcases (QFT.circuitClaim L).2.2.2.1 j hj with h | h | ⟨s, -, -, h⟩
      · left; exact h
      · right; left; exact h
      · right; right; left
        show (QFT.ctrlPhaseAngle j.gate).isSome = true
        rw [h]; rfl

end

end QCertBench.ORDERFIND
