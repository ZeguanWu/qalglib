import QCertBench.PHASEREFL.Plane
import QCertBench.PHASEREFL.Bloch
import QCertBench.PHASEREFL.Unitary

/-!
# PHASEREFL: main theorem

`statement` is the theorem of item `PHASEREFL`: the frozen `Statement` (`Statement.lean`; SHA-256 in
`items/PHASEREFL/FROZEN.sha256`). Neither source writes a proof; every claim is a direct computation
from the definitions (reading 2 in `items/PHASEREFL/ITEM.md`):
* `Factors.lean`: the phase operators at `π` (items `AA`, `ROT2`) and YLC's `G(±π, ±π)`; on qubits,
  `S_χ(φ) = I + (e^{iφ} − 1)P_K` and `𝒜 S₀(ϕ) 𝒜† = I + (e^{iϕ} − 1)|ψ⟩⟨ψ|`;
* `Lemma5.lean`: BHMT Lemma 5 (for every unit `ψ`, so in particular for `0 < a < 1`) and the
  invariant plane;
* `Plane.lean`: YLC's basis (Eq. (4)) and matrices (Eqs. (6)–(7)) on the plane, with BHMT's factors;
* `Bloch.lean`: `R_φ(θ) = V diag(e^{−iθ/2}, e^{iθ/2}) V⁻¹` by Mathlib's `Matrix.exp_conj`, so
  `R_φ(θ) ∈ SU(2)` and YLC Eqs. (8)–(9).
`Unitary.lean` adds, outside the statement, that `S_χ(φ)`, `S₀(ϕ)` and `Q` are unitary.
-/

namespace QCertBench.PHASEREFL

theorem statement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] : Statement E :=
  ⟨generalizes_proof E, factors_proof E, lemma5Qubits_proof, lemma5_proof E, invariant_proof E,
    plane_proof E, eq8_proof, eq9_proof, su2_proof⟩

end QCertBench.PHASEREFL
