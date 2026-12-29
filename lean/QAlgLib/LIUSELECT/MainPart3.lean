import QAlgLib.LIUSELECT.Cor1

/-!
# LIUSELECT, part 3: the main theorem

`statementPart3`: Lemma 7's cost (Eq. (14)) and Corollary 1 of Liu26 (arXiv:2610.18589v1, p. 8,
with the proofs on p. 17). Both use Lemma 2 (p. 3), which is Tan's Lemma 4.3 (item TANUCU), proved
from the flagged worst-case single-qubit Clifford+T approximation
(`lean/QAlgLib/FLAGGED/SingleQubitCliffordT.lean`; owner's decision of 2026-12-07,
`items/FLAGGED_RESULTS.md`). The flagged proposition is an explicit hypothesis, never an axiom.
-/

namespace QAlgLib.LIUSELECT

/-- **The statement of part 3** (proof of the frozen `StatementPart3`), with the flagged
single-qubit approximation as an explicit hypothesis. -/
theorem statementPart3 (hCT : FLAGGED.SingleQubitCliffordTApprox) : StatementPart3 :=
  ⟨lemma7Cost hCT, corollary1 hCT⟩

end QAlgLib.LIUSELECT
