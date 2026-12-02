import QCertBench.ROT2.Lemma1
import QCertBench.ROT2.Eq8

/-!
# ROT2: main theorem

`statement` is the theorem of item `ROT2`: the frozen `Statement` (`Statement.lean`, SHA-256 in
`items/ROT2/FROZEN.sha256`). The proof follows the rotation route approved on 2026-10-28:
* `Lemma1.lean`: BHMT Lemma 1, by direct computation;
* `Rotation.lean`: the rotation by `2θ` and its `k`-th power (the block form);
* `Eq8.lean`: BHMT Eq. (8), from the block form by normalizing `Ψ₁` and `Ψ₀`.
-/

namespace QCertBench.ROT2

theorem statement (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    Statement 𝕜 E :=
  ⟨lemma1_proof 𝕜 E, eq8_proof 𝕜 E, rotation_proof 𝕜 E⟩

end QCertBench.ROT2
