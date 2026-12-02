import QCertBench.JORDANGRAD.Theorem21

/-!
# JORDANGRAD: main theorem

`statement` is the theorem of item `JORDANGRAD`: the conjunction of the claims of
`QCertBench.JORDANGRAD.Statement`. The proofs are in
* `Basic.lean`: the grid and Claim 19;
* `Registers.lean`: product states of the registers;
* `Readout.lean`: the readout tail on the line, for every `n`;
* `Lemma20.lean`: the run, closeness, perturbation, GAW17 Lemma 20 and AGGW22 Lemma 8;
* `Claims.lean`: the cost, the median and Jordan's kickback;
* `Theorem21.lean`: the bit counts and GAW17 Theorem 21.
-/

namespace QCertBench.JORDANGRAD

theorem statement : Statement :=
  ⟨grid, claim19, idealProduct, idealReadout, closeness, perturbation, run, lemma20, coreLemma8,
    params, theorem21, cost, medianValue_isMedian, jordanKickback⟩

end QCertBench.JORDANGRAD
