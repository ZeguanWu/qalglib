import QAlgLib.QSVTGIBBS.Inverse

/-!
# QSVTGIBBS: main theorem

`statement2` is the theorem of item `QSVTGIBBS` (second reading `Statement2`, R12, the item's target
since Astra's round 1): the claims of `QAlgLib.QSVTGIBBS.Statement2`, proved in
`QAlgLib.QSVTGIBBS.Core` (`Core`), `QAlgLib.QSVTGIBBS.Implement` (`Implement`),
`QAlgLib.QSVTGIBBS.Budget` (`Budget`), `QAlgLib.QSVTGIBBS.Amplify` (`Amplify`) and
`QAlgLib.QSVTGIBBS.Inverse` (`Gibbs2`, from `QAlgLib.QSVTGIBBS.Gibbs`).

`statement` is the first statement `Statement`, still proved; it is no longer the target.
-/

namespace QAlgLib.QSVTGIBBS

/-- **The theorem of item `QSVTGIBBS`** (second reading `Statement2`, the item's target). -/
theorem statement2 : Statement2 :=
  ⟨core, implement, budget, amplify, gibbs2⟩

/-- The first statement, with `Gibbs`'s product count: proved, no longer the target. -/
theorem statement : Statement :=
  ⟨core, implement, budget, amplify, gibbs⟩

end QAlgLib.QSVTGIBBS
