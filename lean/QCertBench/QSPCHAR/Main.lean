import QCertBench.QSPCHAR.Thm5

/-!
# QSPCHAR: main theorem

`statement` is the theorem of item `QSPCHAR`: GSLW Theorem 3 (`theorem3`), Theorem 4 as far as
GSLW prove it (`theorem4`), Theorem 5 (`theorem5`) and Lemma 6 (`lemma6`).
-/

namespace QCertBench.QSPCHAR

theorem statement : Statement :=
  ⟨theorem3, theorem4, theorem5, lemma6⟩

end QCertBench.QSPCHAR
