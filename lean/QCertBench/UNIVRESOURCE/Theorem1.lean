import QCertBench.UNIVRESOURCE.Statement

/-!
# UNIVRESOURCE: VDMB07 Theorem 1 and Corollary 2 (p. 20)

Theorem 1's proof: for every state `|φ⟩` on `n ≥ 1` qubits, universality gives `|ψ_i⟩ ≥_LOCC |φ⟩`, and (P1) gives
`E(|φ⟩) ≤ E(|ψ_i⟩) ≤ E(Ψ)`; hence `E* ≤ E(Ψ)` (Eq. (10)). The members of `Ψ` are states on at least one qubit, so
`E(Ψ) ≤ E*` by the definition of `E*` as a supremum. Corollary 2 is the contrapositive.
-/

namespace QCertBench.UNIVRESOURCE

open QCertBench.CIRCUIT

/-- **VDMB07 Theorem 1** (p. 20). -/
theorem theorem1 : Theorem1 := by
  intro ι Ψ E hΨ hU hE
  apply le_antisymm
  · refine iSup_le fun i => ?_
    exact le_iSup_of_le (Ψ i).1
      (le_iSup_of_le (hΨ i).1 (le_iSup_of_le (⟨(Ψ i).2, (hΨ i).2⟩ : {φ : State _ // ‖φ‖ = 1}) le_rfl))
  · refine iSup_le fun n => iSup_le fun hn => iSup_le fun φ => ?_
    obtain ⟨i, hi⟩ := hU n hn φ.1 φ.2
    exact le_iSup_of_le i (EReal.coe_le_coe_iff.2 (hE (Ψ i).1 n (Ψ i).2 φ.1 hn (hΨ i).2 φ.2 hi))

/-- **VDMB07 Corollary 2** (p. 20). -/
theorem corollary2 : Corollary2 := by
  intro ι Ψ E hΨ hE hlt hU
  exact absurd (theorem1 ι Ψ E hΨ hU hE) hlt.ne

end QCertBench.UNIVRESOURCE
