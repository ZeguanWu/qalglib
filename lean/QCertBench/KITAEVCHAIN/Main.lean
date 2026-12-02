import QCertBench.KITAEVCHAIN.Transport
import QCertBench.KITAEVCHAIN.Decomp

/-!
# KITAEVCHAIN: the statement, proved

`statement : Statement` for item `KITAEVCHAIN` (`items/KITAEVCHAIN/ITEM.md`, block `kitaevmbqc`,
second part): the glued-graph pattern framework (`gluing`, `latticePiece`, `transport`, `idleWires`,
`nonzeroOutput`) and Eqs. (S32)–(S36) (`decomposition`).
-/

namespace QCertBench.KITAEVCHAIN

universe u v

/-- **The glued-graph pattern framework.** -/
theorem framework : Framework.{u, v} :=
  ⟨gluing, latticePiece, transport, idleWires, nonzeroOutput⟩

/-- **The statement of item `KITAEVCHAIN`.** -/
theorem statement : Statement.{u, v} :=
  ⟨framework, decomposition⟩

end QCertBench.KITAEVCHAIN
