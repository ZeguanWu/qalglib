import QCertBench.ODESOLVE.Lemma8
import QCertBench.ODESOLVE.Correct
import QCertBench.ODESOLVE.Sparse

/-!
# ODESOLVE: the main theorem

`statement` proves the frozen `Statement` (`Statement.lean`) with no hypothesis: Lemma 8 (`Lemma8.lean`, with
`Prep.lean`), Lemmas 13–15 (`Lemmas.lean`), the sparsity count (`Sparse.lean`), the choice of `k` (`Params.lean`)
and the correctness of the measurement step (`Correct.lean`, through ODETAYLORLS's `theorem6` and `theorem7'`).
-/

namespace QCertBench.ODESOLVE

/-- **The statement of item `ODESOLVE`**, proved with no hypothesis. -/
theorem statement : Statement :=
  ⟨lemma8, lemma13, lemma14, lemma15, sparsity, parameters, correctness⟩

end QCertBench.ODESOLVE
