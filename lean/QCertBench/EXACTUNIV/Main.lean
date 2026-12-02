import QCertBench.EXACTUNIV.Univ

/-!
# EXACTUNIV: the main theorem

`QCertBench.EXACTUNIV.statement : Statement`, assembled from `Euler` (`zyDecomposition`,
`otherAxes`, `abcDecomposition`), `Ctrl` (`controlledGate`), `TwoLevel`
(`twoLevelDecomposition`) and `Univ` (`universality`).
-/

namespace QCertBench.EXACTUNIV

universe u

theorem statement : Statement.{u} :=
  ⟨zyDecomposition, otherAxes, abcDecomposition, controlledGate, twoLevelDecomposition,
    universality⟩

end QCertBench.EXACTUNIV
