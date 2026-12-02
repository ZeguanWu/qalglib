import QCertBench.QETU.Theorem1
import QCertBench.QETU.Counts
import QCertBench.QETU.Caption
import QCertBench.QETU.Instance
import QCertBench.QSPSYM.Main

/-!
# QETU: main theorem

`statement` is the theorem of item `QETU`: the conjunction of the claims of
`QCertBench.QETU.Statement`. The proof modules:

* `Algebra`: the `2 × 2` algebra on one eigenvector, including the sign gap of (B11) (`col0`);
* `Circuit`: the programs on `|u⟩|v⟩` for an eigenvector `v` (`acts_shape`), the rotations, the
  two-block operators (controlled `W`, `V`);
* `Spectral`: `e^{∓iH}` and the functional calculus on eigenvectors;
* `Theorem1`: `theorem1_of`, `corollary17_of` from item QSPSYM's `theorem16`;
* `Counts`: `queries_proof`; `Caption`: `fig7Caption`; `Instance`: `proofStepB11`.
-/

namespace QCertBench.QETU

theorem statement : Statement :=
  ⟨theorem1_of QSPSYM.theorem16, corollary17_of QSPSYM.theorem16, queries_proof, fig7Caption,
    proofStepB11⟩

end QCertBench.QETU
