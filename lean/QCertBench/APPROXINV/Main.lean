import QCertBench.APPROXINV.Lemmas
import QCertBench.APPROXINV.Cor69

/-!
# APPROXINV: main theorem

`statement : Statement`, from the modules:
* `Cheb`: `CKS` (77) at the level of values, through `x = cos θ` (the binomial expansion of `sin^{2b} θ`) and the
  coefficient comparison (85)–(87);
* `Coeff`: the brackets of (77): `[j] ≤ 1/2`, and the Chernoff bound (89), proved;
* `Lemmas`: `CKS` Lemmas 17–19 and `GSLW` Lemma 40 (a local derivation from them);
* `Cor69`: `GSLW` Corollary 69 through Theorem 68 of item `APPROXTAYLOR`, with `B = 3/2` and
  `ε' = min(ε, 1/6)`, and the odd real part.
-/

namespace QCertBench.APPROXINV

/-- **The target:** `CKS` (arXiv:1511.02306v2) Lemmas 17–19, `GSLW` (arXiv:1806.01838v1) Lemma 40 (derived
from them) and Corollary 69. -/
theorem statement : Statement := ⟨lemma17, lemma18, lemma19, lemma40, corollary69⟩

end QCertBench.APPROXINV
