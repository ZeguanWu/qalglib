import QCertBench.CLUSTER2DUNIV.Removal

/-!
# CLUSTER2DUNIV: the main theorem

`QCertBench.CLUSTER2DUNIV.statement : Statement`, from `Concat` (Eq. (67)), `Output` (Eq. (68)),
`Side` (gates side by side), `Removal` (Eqs. (32)–(39)) and `Algebra` (Eqs. (70)–(78)).
-/

namespace QCertBench.CLUSTER2DUNIV

/-- **The main theorem.** -/
theorem statement : Statement :=
  ⟨concatenation, concatOutput, sideBySide, removal, printedRelations, propagation, readout⟩

end QCertBench.CLUSTER2DUNIV
