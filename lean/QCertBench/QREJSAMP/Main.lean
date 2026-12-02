import QCertBench.QREJSAMP.WaterFill
import QCertBench.QREJSAMP.Boundary
import QCertBench.QREJSAMP.Lower
import QCertBench.QREJSAMP.Lemma3

/-!
# QREJSAMP: the main theorem

Ozols–Roetteler–Roland (arXiv:1103.2774v4) Theorem 1 with Definition 5's well-definedness and
Lemmas 1–3, as frozen in `QCertBench.QREJSAMP.Statement`:
* `waterFill` (`WaterFill.lean`): `ε^p` exists and is unique;
* `lemma1` (`WaterFill.lean`): SDP (4) has value `‖ε^p‖₂²` (Appendix A's dual certificate);
* `lemma2` (`Lower.lean`): `T ≥ 1/‖ε^p‖₂` (Haar averaging over `F₂ⁿ × S`, the hybrid argument,
  program (9));
* `lemma3` and `theorem1Theta` (`Lemma3.lean`): `A_QRS` with `2t + 1 ≤ (π/2 + 2)/‖ε^p‖₂` queries;
* `theorem1Small`, `theorem1Large` (`Boundary.lean`): the cases `p ≤ p_min` and `p > p_max`.
-/

namespace QCertBench.QREJSAMP

/-- **The statement of item `QREJSAMP`.** -/
theorem statement : Statement :=
  ⟨waterFill, lemma1, lemma2, lemma3, theorem1Theta, theorem1Small, theorem1Large⟩

end QCertBench.QREJSAMP
