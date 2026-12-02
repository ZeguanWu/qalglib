import QCertBench.GQSP.Theorem4
import QCertBench.GQSP.Lambda
import QCertBench.FEJERRIESZ.Main

/-!
# GQSP: main theorem

`statement` is the theorem of item `GQSP`: the conjunction of the claims of
`QCertBench.GQSP.Statement`. The proof modules:

* `Column`: the polynomials of the angles (10)–(11), the first block column of (7) (`column`), and
  conditions 1 and 2 for them (Theorem 3, "⟹");
* `Reverse`: a polynomial vanishing on `𝕋` is zero, the coefficient identity, the choice of
  `θ_d, φ_d`, the reduction (13)–(19) and the base case (Theorem 3, "⟸", on polynomials);
* `Theorem3`: `theorem3`, `theorem3Fwd`;
* `Program`: `implements`, `cost` (Fig. 2 as a program of item AA's query model);
* `Lambda`: `singleLambda`;
* `Theorem4`: Theorem 4, `Theorem4Exact` and Corollary 5 from item FEJERRIESZ's `Complement` and
  `ComplementExact`, supplied here by its theorems `complement` and `complementExact`.
-/

namespace QCertBench.GQSP

/-- **MW23 Theorem 4, as its proof supports it.** -/
theorem theorem4 : Theorem4 :=
  theorem4_of FEJERRIESZ.complement

/-- **MW23 Theorem 4 with `deg(P) = deg(Q)`, where it holds.** -/
theorem theorem4Exact : Theorem4Exact :=
  theorem4Exact_of FEJERRIESZ.complementExact

/-- **MW23 Corollary 5.** -/
theorem corollary5 : Corollary5 :=
  corollary5_of FEJERRIESZ.complement

/-- The theorem of item `GQSP`. -/
theorem statement : Statement :=
  ⟨theorem3, theorem3Fwd, singleLambda, implements, cost, theorem4, theorem4Exact, corollary5⟩

end QCertBench.GQSP
