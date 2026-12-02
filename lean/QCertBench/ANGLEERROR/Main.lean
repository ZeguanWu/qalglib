import QCertBench.ANGLEERROR.Pattern

/-!
# ANGLEERROR: the statement, proved

`statement : Statement` for item `ANGLEERROR` (`items/ANGLEERROR/ITEM.md`, block `angleerror`), with
one theorem per claim: `errorStep` (one error-prone step), `errorLadder` ((S100), `M` steps, MBS-9),
`protocol` (the symmetric protocol gives (i)), `symmetric` ((S103) with `U_ε|ψ_I⟩`, MBS-7 (i)) and
`eigenphases` ((S104)–(S105) in an eigenbasis of `U_g`, MBS-7 (ii)).
-/

namespace QCertBench.ANGLEERROR

/-- **The statement of item `ANGLEERROR`.** -/
theorem statement : Statement :=
  ⟨errorStep, errorLadder, protocol, symmetric, eigenphases⟩

end QCertBench.ANGLEERROR
