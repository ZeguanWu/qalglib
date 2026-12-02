import QCertBench.QSVTGIBBS.Inverse

/-!
# QSVTGIBBS: main theorem

`statement2` is the theorem of item `QSVTGIBBS` (second reading `Statement2`, R12, the item's target
since Astra's round 1): the claims of `QCertBench.QSVTGIBBS.Statement2`, proved in
`QCertBench.QSVTGIBBS.Core` (`Core`), `QCertBench.QSVTGIBBS.Implement` (`Implement`),
`QCertBench.QSVTGIBBS.Budget` (`Budget`), `QCertBench.QSVTGIBBS.Amplify` (`Amplify`) and
`QCertBench.QSVTGIBBS.Inverse` (`Gibbs2`, from `QCertBench.QSVTGIBBS.Gibbs`).

`statement` is the first statement `Statement`, still proved; it is no longer the target.
-/

namespace QCertBench.QSVTGIBBS

/-- **The theorem of item `QSVTGIBBS`** (second reading `Statement2`, the item's target). -/
theorem statement2 : Statement2 :=
  ⟨core, implement, budget, amplify, gibbs2⟩

/-- The first statement, with `Gibbs`'s product count: proved, no longer the target. -/
theorem statement : Statement :=
  ⟨core, implement, budget, amplify, gibbs⟩

end QCertBench.QSVTGIBBS
