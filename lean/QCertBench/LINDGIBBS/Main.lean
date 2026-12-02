import QCertBench.LINDGIBBS.Encoding
import QCertBench.LINDGIBBS.Counts
import QCertBench.LINDGIBBS.Claims

/-!
# LINDGIBBS: the main theorem

`QCertBench.LINDGIBBS.statement : Statement`: CKBG23 (arXiv:2303.18224v2) Lemma I.2 through
Lemma III.1, (3.10) with (A1)'s normalization, the Lindbladian (3.1), unitarity, the counts and the
QFT link.
-/

namespace QCertBench.LINDGIBBS

/-- The library edge `lindgibbs → qft`. -/
theorem qftLink : QFTLink :=
  ⟨qftN_eq, qftN_two_pow, sgn_labelEquiv⟩

/-- **CKBG23 Lemma I.2, by Lemma III.1.** -/
theorem statement : Statement :=
  ⟨blockEncoding, lindbladian, unitary, counts, qftLink⟩

end QCertBench.LINDGIBBS
