import QAlgLib.JUNIV.Univ

/-!
# JUNIV: the main theorem

DKP05 Lemma 1, Lemma 2 and Theorem 1 (`QAlgLib.JUNIV.Statement`).
-/

namespace QAlgLib.JUNIV

/-- **Item JUNIV.** -/
theorem statement : Statement :=
  ⟨lemma1, lemma2, theorem1⟩

end QAlgLib.JUNIV
