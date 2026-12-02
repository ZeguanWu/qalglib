import QCertBench.SHADOWS.Theorem1
import QCertBench.SHADOWS.Prop3
import QCertBench.MEDMEANS.Main

/-!
# SHADOWS: main theorem

`statement` is the theorem of item `SHADOWS`: the conjunction of the claims of
`QCertBench.SHADOWS.Statement`. The proof modules:

* `Basic`: the general framework, (S1)–(S5) and Lemma 1 (`lemma1_of`); tomographic completeness
  gives a bijective channel (`bijective_of_primitive`);
* `Theorem1`: `shadowFacts`, `estUnbiased`, `lemma1`, and `theorem1_of`, Theorem 1 from the
  median-of-means guarantee;
* `Qubit`, `PauliChan`: the one-qubit channel `D_{1/3}`, the factorized Pauli channel,
  `pauliPrimitive`, `prop2Shadow`;
* `Lemma4`: `lemma4`, `lemma3`, and the shadow-norm functional through Lemma 4;
* `Local`: `prop2Local` (reduced and extended states);
* `Prop3`: `prop3`.

Theorem 1's median-of-means step is item MEDMEANS's `MedianOfMeansDelta`, supplied here by
`MEDMEANS.statement`.
-/

namespace QCertBench.SHADOWS

theorem medianOfMeansDelta' : MEDMEANS.MedianOfMeansDelta.{0} := MEDMEANS.statement.2.2.2

/-- **HKP Theorem 1.** -/
theorem theorem1 : Theorem1 := theorem1_of medianOfMeansDelta'

/-- **The theorem of item `SHADOWS`.** -/
theorem statement : Statement :=
  ⟨shadowFacts, estUnbiased, lemma1, theorem1, pauliPrimitive, prop2Shadow, prop2Local, lemma3,
    lemma4, prop3⟩

end QCertBench.SHADOWS
