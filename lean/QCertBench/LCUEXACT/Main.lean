import QCertBench.LCUEXACT.Basic

/-!
# LCUEXACT: main theorem

`statement : Statement`: the LCU lemma of LC16 (arXiv:1610.06546v3) Lemma 5 with Eq. (10) and
AGGW17 (arXiv:1705.01843v4) Lemma 38, with the block's block-encoding and postselection clauses
(`lcuLemma`), and its form on `⌈log₂ m⌉` index qubits (`logAncilla`). Both are proved in
`QCertBench.LCUEXACT.Basic`.
-/

namespace QCertBench.LCUEXACT

/-- The statement of item `LCUEXACT`. -/
theorem statement : Statement :=
  ⟨lcuLemma, logAncilla⟩

end QCertBench.LCUEXACT
