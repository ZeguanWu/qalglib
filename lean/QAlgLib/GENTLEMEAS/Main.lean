import QAlgLib.GENTLEMEAS.Mixed
import QAlgLib.GENTLEMEAS.Gentle

/-!
# GENTLEMEAS: the main theorem

`statement` is the theorem of item `GENTLEMEAS`: the conjunction of the claims of
`QAlgLib.GENTLEMEAS.Statement`, proved in `QAlgLib.GENTLEMEAS.Pure` (`FidelityConvention`,
`Lemma7`, `Lemma8Sub`), `QAlgLib.GENTLEMEAS.Mixed` (`Lemma8`) and `QAlgLib.GENTLEMEAS.Gentle`
(`Lemma9`).
-/

namespace QAlgLib.GENTLEMEAS

/-- **The theorem of item `GENTLEMEAS`.** -/
theorem statement : Statement :=
  ⟨fidelityConvention, lemma7, lemma8, lemma8Sub, lemma9⟩

end QAlgLib.GENTLEMEAS
