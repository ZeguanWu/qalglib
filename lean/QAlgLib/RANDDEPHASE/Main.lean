import QAlgLib.RANDDEPHASE.Coherence

/-!
# RANDDEPHASE: main theorem

`statement` is the theorem of item `RANDDEPHASE`: block `randdephase` (D), (a)–(d), assembled from
`charFunForm`, `dephasing`, `population` (`QAlgLib.RANDDEPHASE.Dephase`), `coherence`
(`QAlgLib.RANDDEPHASE.Coherence`) and `uniformTime` (`QAlgLib.RANDDEPHASE.Dephase`).
-/

namespace QAlgLib.RANDDEPHASE

theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨charFunForm, dephasing, population, coherence, uniformTime⟩

end QAlgLib.RANDDEPHASE
