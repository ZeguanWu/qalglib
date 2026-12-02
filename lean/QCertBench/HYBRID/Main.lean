import QCertBench.HYBRID.Telescope

/-!
# HYBRID: main theorem

`statement` is the theorem of item `HYBRID`: LL Proposition 1.12 (`prop112`), LL Eq. (1.68)
(`eq168`) and de Wolf's ancilla-subspace form (`ancillaForm`), all in `QCertBench.HYBRID.Telescope`.
-/

namespace QCertBench.HYBRID

theorem statement (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] :
    Statement ι α :=
  ⟨prop112 ι, eq168 ι, ancillaForm ι α⟩

end QCertBench.HYBRID
