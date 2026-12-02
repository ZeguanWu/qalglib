import QCertBench.QUBITIZATION.Construction
import QCertBench.QUBITIZATION.Chebyshev
import QCertBench.QUBITIZATION.Rotation

/-!
# QUBITIZATION: main theorem

`statement : Statement`: LC16 (arXiv:1610.06546v3) Lemma 8 (`lemma8_proof`, in `Lemma8`),
Corollary 9 (`corollary9_proof`, in `Lemma8`), Lemma 10 (`lemma10_proof`, in `Construction`),
Theorem 2 without its gate count (`theorem2_proof`, in `Construction`), the Chebyshev consequence
(`chebyshev_proof`, in `Chebyshev`) and Eqs. (5)–(7) (`rotation_proof`, in `Rotation`).
-/

namespace QCertBench.QUBITIZATION

/-- The statement of item `QUBITIZATION`. -/
theorem statement : Statement :=
  ⟨lemma8_proof, corollary9_proof, lemma10_proof, theorem2_proof, chebyshev_proof, rotation_proof⟩

end QCertBench.QUBITIZATION
