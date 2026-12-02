import QCertBench.FOURIER1X.Gauss
import QCertBench.FOURIER1X.Lemma13
import QCertBench.FOURIER1X.Lemma12
import QCertBench.FOURIER1X.Lemma11

/-!
# FOURIER1X: the main theorem

`QCertBench.FOURIER1X.statement : Statement`: `CKS` (arXiv:1511.02306v2) §3, the representation (19)–(20),
Lemmas 12, 13 and 11, and for the same `h` the evolution times and the coefficient sum of (29)–(31) (upper bounds).
No hypothesis beyond those of the frozen claims; the plotted inequality of (35) and the tail bound (28) are proved
(R10, rule 4).
-/

namespace QCertBench.FOURIER1X

/-- **The main theorem of item FOURIER1X**: `Statement`. -/
theorem statement : Statement :=
  ⟨integralRep, lemma12, lemma13, lemma11, lemma11Terms⟩

end QCertBench.FOURIER1X
