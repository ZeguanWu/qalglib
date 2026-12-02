import QCertBench.FEJERRIESZ.Theorems

/-!
# FEJERRIESZ: main theorem

`statement` is the theorem of item `FEJERRIESZ`: the conjunction of the claims of
`QCertBench.FEJERRIESZ.Statement`. The proof modules:

* `Basic`: the unit circle (a polynomial vanishing on `𝕋` is zero), the conjugate reversal `rev`,
  `hv n R z = z^{−n}R(z)`, and MW23's self-inversive `R` (35) (`self_inversive`, `root_pair`);
* `Factor`: the root pairing (36)–(44) by induction on the degree (`factor`), with the pair factor
  `(x − w)(x − 1/w̄)`, double roots on `𝕋` (`deriv_zero_of_min`) and roots at `0`;
* `Theorems`: `fejerRiesz`, `complement`, `complementExact`, `not_theorem4FwdAsPrinted`.
-/

namespace QCertBench.FEJERRIESZ

theorem statement : Statement :=
  ⟨fejerRiesz, complement, complementExact, not_theorem4FwdAsPrinted⟩

end QCertBench.FEJERRIESZ
