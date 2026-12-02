import QCertBench.QPE.Claims

/-!
# QPE: main theorem

`statement : Statement`, the item's main theorem: quantum phase estimation as Cleve, Ekert,
Macchiavello and Mosca state and prove it (arXiv:quant-ph/9708016v1 §5, Eqs. (5.1)–(5.4) and
Figure 6, and Appendix C), with the block's coherent form on superpositions of eigenvectors and the
cost of CEMM p. 11, on the circuit model of item `CIRCUIT` and the query model of item `AA`.
-/

namespace QCertBench.QPE

theorem statement : Statement :=
  ⟨kickback51, inverseQFT52, exactCase, bestEstimate, tail, amplified, coherent, cost⟩

end QCertBench.QPE
