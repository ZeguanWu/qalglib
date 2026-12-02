import QCertBench.RANDDEPHASE.Coherence

/-!
# RANDDEPHASE: main theorem

`statement` is the theorem of item `RANDDEPHASE`: block `randdephase` (D), (a)–(d), assembled from
`charFunForm`, `dephasing`, `population` (`QCertBench.RANDDEPHASE.Dephase`), `coherence`
(`QCertBench.RANDDEPHASE.Coherence`) and `uniformTime` (`QCertBench.RANDDEPHASE.Dephase`).
-/

namespace QCertBench.RANDDEPHASE

theorem statement (ι : Type*) [Fintype ι] [DecidableEq ι] : Statement ι :=
  ⟨charFunForm, dephasing, population, coherence, uniformTime⟩

end QCertBench.RANDDEPHASE
