import QCertBench.JORDANROT.Eigen

/-!
# JORDANROT: main theorem

`statement` is the theorem of item `JORDANROT`: the frozen `Statement` (`Statement.lean`, SHA-256 in
`items/JORDANROT/FROZEN.sha256`). The proof combines accepted results, as the block says (reading
choice R10 in `items/JORDANROT/ITEM.md`):
* the blocks exist: `JORDAN.statement`;
* `±1` on a one-dimensional block: `Basic.lean`, `oneDim_act`, from JORDAN's `oneDim_cases`;
* the rotation by `2θ` on a two-dimensional block: `Basic.lean`, `isRotationBlock`, from ROT2's
  `rotation_step` and JORDAN's `angle_basis`;
* the eigenvalues: `Eigen.lean`, `hasEigenvalue_iff`.

`Blocks.lean` is imported by `Sanity.lean` and later items; the proof does not use it.
-/

namespace QCertBench.JORDANROT

open QCertBench.JORDAN

theorem statement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : Statement E := by
  intro P Q hP hQ
  refine ⟨JORDAN.statement E P Q hP hQ, fun n V hV => ⟨fun i h1 => ?_, fun i h2 θ hθ hang => ?_,
    hasEigenvalue_iff hP hQ hV⟩⟩
  · obtain ⟨hPV, hQV, -⟩ := hV.2.2 i
    exact oneDim_act hP hQ h1 hPV hQV
  · obtain ⟨-, hQV, -⟩ := hV.2.2 i
    exact isRotationBlock hQ h2 hQV hθ hang

end QCertBench.JORDANROT
