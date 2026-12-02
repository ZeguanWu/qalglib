import QCertBench.JORDAN.Decomp
import QCertBench.JORDAN.Blocks

/-!
# JORDAN: main theorem

`statement` is the theorem of item `JORDAN`: the frozen `Statement` (`Statement.lean`, SHA-256 in
`items/JORDAN/FROZEN.sha256`). The proof follows reading choice R9 in `items/JORDAN/ITEM.md`:
* `Basic.lean`: orthogonal projectors, invariant subspaces, and unit eigenvectors (block
  `spectral`);
* `Step.lean`: one block inside an invariant subspace, from an eigenvector `v` of `PQP` and its
  image `Qv` (GSLW v1 Definition 12 and Lemma 14 at `U = I`);
* `Decomp.lean`: the whole space, block by block, by induction on the dimension.

`Blocks.lean` (imported here for later items, not used by the proof) reads off the blocks:
`P`, `Q` on one-dimensional blocks, and an orthonormal basis of each two-dimensional block.
-/

namespace QCertBench.JORDAN

theorem statement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Statement E := by
  intro P Q hP hQ
  exact exists_blocks hP hQ _ ⊤ rfl (invariant_top P) (invariant_top Q)

end QCertBench.JORDAN
