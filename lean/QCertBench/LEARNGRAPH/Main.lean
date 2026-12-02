import QCertBench.LEARNGRAPH.MinFlow
import QCertBench.LEARNGRAPH.Expand

/-!
# LEARNGRAPH: the main theorem

`statement : Statement`, from the claims proved in the route modules:

* `MinFlow`: `flowMinAttained_claim`.
* `Boolean`: `theorem3Boolean_claim` (the span program `Boolean.prog`, the witnesses
  `Boolean.negW`, `Boolean.posW`).
* `Expand`: `theorem3Expand_claim` (the learning graph `Expand.expand`), `theorem3Encoded_claim`,
  `bitsSuffice_claim`.
-/

namespace QCertBench.LEARNGRAPH

theorem statement : Statement :=
  ⟨flowMinAttained_claim, theorem3Boolean_claim, theorem3Expand_claim, theorem3Encoded_claim,
    bitsSuffice_claim⟩

end QCertBench.LEARNGRAPH
