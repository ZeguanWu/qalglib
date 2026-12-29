import QAlgLib.LIUUSYN.Correction

/-!
# LIUUSYN, part 2: the main theorem

`statementPart2 : StatementPart2`: with part 2's constants `C_A = max(C_A^{Lemma 5}, 1)` and
`c = 2|c₅| + 6|c₉| + 10⁶|C₄|` (`Common2.lean`), every refinement level (`levelStep`, `Level.lean`)
and every correction (`correctionStep`, `Correction.lean`) has good data.
-/

namespace QAlgLib.LIUUSYN

/-- **The statement of part 2 of item `LIUUSYN`** (proof of the frozen `StatementPart2`). -/
theorem statementPart2 : StatementPart2 :=
  ⟨cA, cc2, one_le_cA, levelStep, correctionStep⟩

end QAlgLib.LIUUSYN
