import QCertBench.PATCOMPOSE.Channel

/-!
# PATCOMPOSE: the main theorem

`QCertBench.PATCOMPOSE.statement : Statement`, assembled from `Channel` (`branches`,
`compositionality`), which rest on `Compose` (`branchMap_compose`) and `Frame` (`run_frame`).
-/

namespace QCertBench.PATCOMPOSE

universe u c

theorem statement : Statement.{u, c} :=
  ⟨branches, compositionality⟩

end QCertBench.PATCOMPOSE
