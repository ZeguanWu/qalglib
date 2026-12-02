import QCertBench.BOUNDEDSIM.Assemble

/-!
# BOUNDEDSIM: the main theorem

`QCertBench.BOUNDEDSIM.statement : Statement`, VDVB07 Theorem 3 with Eq. (19) as its proof supports it, from `Local`
(vectors on subsets of the qubits, partial inner products), `Schmidt` (the Schmidt decomposition across a cut),
`Build` (the network below an inner vertex: VDVB07 (24)–(29)) and `Assemble` (the roots, normal form, bonds, the
dimension).
-/

namespace QCertBench.BOUNDEDSIM

/-- **The main theorem.** -/
theorem statement : Statement :=
  theorem3

end QCertBench.BOUNDEDSIM
