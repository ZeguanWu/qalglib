import QAlgLib.EXACTUNIV.Univ

/-!
# EXACTUNIV: the main theorem

`QAlgLib.EXACTUNIV.statement : Statement`, assembled from `Euler` (`zyDecomposition`,
`otherAxes`, `abcDecomposition`), `Ctrl` (`controlledGate`), `TwoLevel`
(`twoLevelDecomposition`) and `Univ` (`universality`).
-/

namespace QAlgLib.EXACTUNIV

universe u

theorem statement : Statement.{u} :=
  ⟨zyDecomposition, otherAxes, abcDecomposition, controlledGate, twoLevelDecomposition,
    universality⟩

end QAlgLib.EXACTUNIV
