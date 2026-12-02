import QCertBench.INTPIC.Proof

/-!
# INTPIC: main theorem

`statement` is the theorem of item `INTPIC`: the conjunction of the claims of
`QCertBench.INTPIC.Statement`, proved in `Proof.lean` (CSTWZ Lemma 2 by item TORDERED's uniqueness;
LW (17)–(19) through TORDERED's constant case and uniqueness; the norm of `H_I` by unitary invariance,
item DISCADIAB).
-/

namespace QCertBench.INTPIC

/-- The theorem of item `INTPIC`. -/
theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨lemma2, eq17, normHI, eq18, eq19⟩

end QCertBench.INTPIC
