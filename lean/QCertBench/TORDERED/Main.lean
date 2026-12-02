import QCertBench.TORDERED.Lemmas

/-!
# TORDERED: main theorem

`statement` is the theorem of item `TORDERED`: the claims of block `tordered` that a readable
source proves (`Statement.lean`), proved in `QCertBench.TORDERED.Basic` and
`QCertBench.TORDERED.Lemmas`.
-/

namespace QCertBench.TORDERED

theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨existsUnique, constantCase, multiplicative, lemma1, lemma3, corollary5⟩

end QCertBench.TORDERED
