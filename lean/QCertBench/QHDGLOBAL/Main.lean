import QCertBench.QHDGLOBAL.Proof

/-!
# QHDGLOBAL: main theorem

`statement` is the theorem of item `QHDGLOBAL`: the conjunction of the claims of
`QCertBench.QHDGLOBAL.Statement`, the exact steps of LHLW23's proof of Theorem 2 (Lemma 3, (B.29)–(B.31),
(B.33), (B.36)–(B.41) and the closing limit), proved in `Proof.lean`. Theorem 2 itself is not stated.
-/

namespace QCertBench.QHDGLOBAL

/-- The theorem of item `QHDGLOBAL`. -/
theorem statement : Statement :=
  ⟨lemma3, eqB29to31, eqB33, eqB38, eqB41, limitB41⟩

end QCertBench.QHDGLOBAL
