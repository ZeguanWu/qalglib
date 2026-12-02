import QCertBench.SPANALG.Witness
import QCertBench.SPANALG.Canonical
import QCertBench.SPANALG.Graph
import QCertBench.SPANALG.Spectral
import QCertBench.SPANALG.Theorem83
import QCertBench.SPANALG.Duality
import QCertBench.SPANALG.Lower

/-!
# SPANALG: the main theorem

`statement : Statement`, from the claims proved in the route modules:

* `Witness`: `lemma22_claim`, `wsizeAttained_claim`.
* `Canonical`: `theorem52_claim`.
* `Graph`: `theorem85_claim`.
* `Spectral`: `lemma810_claim`, `theorem89_claim`, `theorem87_claim`.
* `Theorem83`: `theorem83_claim`.
* `Duality`: `theorem61Lower_claim` (and `one_le_wsizeOn`, reading R9).
* `Lower`: `theorem14Lower_claim`.
-/

namespace QCertBench.SPANALG

theorem statement : Statement :=
  ⟨lemma22_claim, wsizeAttained_claim, theorem52_claim, theorem85_claim, lemma810_claim,
    theorem89_claim, theorem87_claim, theorem83_claim, theorem61Lower_claim, theorem14Lower_claim⟩

end QCertBench.SPANALG
