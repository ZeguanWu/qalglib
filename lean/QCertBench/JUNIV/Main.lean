import QCertBench.JUNIV.Univ

/-!
# JUNIV: the main theorem

DKP05 Lemma 1, Lemma 2 and Theorem 1 (`QCertBench.JUNIV.Statement`).
-/

namespace QCertBench.JUNIV

/-- **Item JUNIV.** -/
theorem statement : Statement :=
  ⟨lemma1, lemma2, theorem1⟩

end QCertBench.JUNIV
