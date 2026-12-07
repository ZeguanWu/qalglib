import QAlgLib.BOUNDEDSIM.Assemble

/-!
# BOUNDEDSIM: the main theorem

`QAlgLib.BOUNDEDSIM.statement : Statement`, VDVB07 Theorem 3 with Eq. (19) as its proof supports it, from `Local`
(vectors on subsets of the qubits, partial inner products), `Schmidt` (the Schmidt decomposition across a cut),
`Build` (the network below an inner vertex: VDVB07 (24)–(29)) and `Assemble` (the roots, normal form, bonds, the
dimension).
-/

namespace QAlgLib.BOUNDEDSIM

/-- **The main theorem.** -/
theorem statement : Statement :=
  theorem3

end QAlgLib.BOUNDEDSIM
