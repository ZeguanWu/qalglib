import QCertBench.BEGRAM.Model

/-!
# BEGRAM: the printed claim of GSLW Lemma 47 (statement)

Item `BEGRAM` (`items/BEGRAM/ITEM.md`), library block `begram`. The definitions are in
`QCertBench.BEGRAM.Model` and `QCertBench.BLOCKENC.Model`. This file states; it proves nothing.

## What this file is

**GSLW print Lemma 47 with no proof** (arXiv:1806.01838v1, p. 43; v1 is the only arXiv version), and
name no route and no citation for it. Gilyén's thesis (ILLC DS-2019-03, Lemma 3.3.4) repeats it with
no proof either. So under AGENTS.md rule 5 the lemma is **not a target** of this item, and this item
adds no complete source theorem to the count. This is issue BEGRAM-1 in `ITEM.md`.

`Lemma47` records the printed claim exactly, so that the agent's derivation can be checked against it
and reused: `besparse` follows this construction (GSLW, proof of Lemma 48), and what a proof uses gets
proved (rule 4). `U_L` and `U_R` are universally quantified unitaries, not oracles.
-/

namespace QCertBench.BEGRAM

open Matrix QCertBench.CIRCUIT QCertBench.BLOCKENC

/-- **GSLW Lemma 47, the printed claim** (no printed proof, issue BEGRAM-1): if the unitaries `U_L` and
`U_R` on `a + s` qubits act as `U_L : |0⟩|i⟩ → |ψ_i⟩` and `U_R : |0⟩|j⟩ → |φ_j⟩` for every label, then
`U_L†U_R` is a `(1, a, 0)`-block-encoding of the Gram matrix `A_ij = ⟨ψ_i|φ_j⟩`. -/
def Lemma47 : Prop :=
  ∀ (s a : ℕ) (UL UR : Op (a + s)) (ψ φ : Qubits s → State (a + s)),
    UL ∈ unitaryGroup (Qubits (a + s)) ℂ → UR ∈ unitaryGroup (Qubits (a + s)) ℂ →
    Prepares UL ψ → Prepares UR φ →
    IsBlockEncoding 1 a 0 (gram ψ φ) (ULᴴ * UR)

end QCertBench.BEGRAM
