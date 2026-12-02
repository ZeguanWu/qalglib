import QCertBench.AA.PhaseFromBit
import QCertBench.AA.Theorem2

/-!
# AA: main theorem

`statement` is the theorem of item `AA`: the frozen `Statement` (`Statement.lean`, with the query
model `Query.lean`; SHA-256 in `items/AA/FROZEN.sha256`). The proof follows the route recorded in
`items/AA/ITEM.md`:
* `PhaseFromBit.lean`: the block `query`'s claim (de Wolf §2.4);
* `Reflect0.lean`: the gates of `zeroRefl n` give `2|0⟩⟨0| − I = −S₀`;
* `Iterate.lean`: BHMT Eq. (1), `S_χ = R_K`, `𝒜 S₀ 𝒜⁻¹ = R_ψ`, and the program's state
  `(−R_ψ R_K)^m ψ`;
* `Rotation.lean`: the block form and BHMT's measurement sentence (p. 7), from item `ROT2`;
* `Theorem2.lean`: the query counts and BHMT Theorem 2, with BBHT §3's bound.
-/

namespace QCertBench.AA

theorem statement : Statement :=
  ⟨phaseFromBit_proof, iterate_proof, rotation_proof, measureAfter_proof, theorem2_proof⟩

end QCertBench.AA
