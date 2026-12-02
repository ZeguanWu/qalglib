import QCertBench.WALKCHEB.Chebyshev
import QCertBench.WALKCHEB.Norm
import QCertBench.WALKCHEB.Issue

/-!
# WALKCHEB: the main theorems

`statement : Statement`, item `WALKCHEB`'s frozen statement (CKS §4.1: `‖H‖ ≤ 1`, `T†T = 𝟙`,
`T†ST = H`, Lemmas 15–16, Eqs. (71)–(72) and the block's `T†WⁿT = T_n(H)`), and
`negativeDiagonal : NegativeDiagonal`, issue WALKCHEB-1.
-/

namespace QCertBench.WALKCHEB

/-- **Item `WALKCHEB`.** -/
theorem statement : Statement :=
  ⟨normBound_proof, observe_proof, lemma15_proof, lemma16_proof, eq71_proof, eq72_proof,
    blockForm_proof⟩

/-- **Issue WALKCHEB-1.** -/
theorem negativeDiagonal : NegativeDiagonal :=
  negativeDiagonal_proof

end QCertBench.WALKCHEB
