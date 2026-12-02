import QCertBench.GENTLEMEAS.Mixed
import QCertBench.GENTLEMEAS.Gentle

/-!
# GENTLEMEAS: the main theorem

`statement` is the theorem of item `GENTLEMEAS`: the conjunction of the claims of
`QCertBench.GENTLEMEAS.Statement`, proved in `QCertBench.GENTLEMEAS.Pure` (`FidelityConvention`,
`Lemma7`, `Lemma8Sub`), `QCertBench.GENTLEMEAS.Mixed` (`Lemma8`) and `QCertBench.GENTLEMEAS.Gentle`
(`Lemma9`).
-/

namespace QCertBench.GENTLEMEAS

/-- **The theorem of item `GENTLEMEAS`.** -/
theorem statement : Statement :=
  ⟨fidelityConvention, lemma7, lemma8, lemma8Sub, lemma9⟩

end QCertBench.GENTLEMEAS
