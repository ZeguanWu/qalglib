import QCertBench.FACTORRED.Algo

/-!
# FACTORRED: the main theorem

`statement : Statement`: NC Theorem 5.2 (`SqrtFactor`), Shor's criterion (`OrderFactor`), NC
Lemma A4.12 with Shor's form (`HalfOrder`), the failure condition (`FailImp`), Shor's bound
`1 − 1/2^{k−1}` (`GoodProb`), and NC's algorithm with the order computed exactly (`Algorithm`).
-/

namespace QCertBench.FACTORRED

/-- **The item's statement.** -/
theorem statement : Statement :=
  ⟨sqrtFactor, orderFactor, halfOrder, failImp, goodProb, algorithm⟩

end QCertBench.FACTORRED
