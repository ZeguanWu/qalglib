import QCertBench.COMPACTIFY.Pattern
import QCertBench.COMPACTIFY.Counts
import QCertBench.ZZPATTERN.Main

/-!
# COMPACTIFY: the statement, proved

`statement : Statement` for item `COMPACTIFY` (`items/COMPACTIFY/ITEM.md`, block `compactify`), with
one theorem per claim: `propagation` (SM p. 4, (S28)–(S29), `Prop.lean`), `procedure` (Fig. S2,
`Counts.lean`), `compactify` ((S25) seven times, `Final.lean`), `equivalence` and `rzzCCS` (the 5-qubit
pattern, `Pattern.lean`; `rzzCCS` uses item ZZPATTERN's `rzzGate`), `counts` (12(10) → 5(3)).
-/

namespace QCertBench.COMPACTIFY

/-- **`R_zz` on the compactified cluster** (main text p. 2): item ZZPATTERN's `RzzGate` for the 12-qubit
pattern, carried over by `realizes_transfer`. -/
theorem rzzCCS : RzzCCS := fun θ s =>
  realizes_transfer _ s _ (QCertBench.ZZPATTERN.rzzGate θ s).2

/-- **The statement of item `COMPACTIFY`.** -/
theorem statement : Statement :=
  ⟨propagation, procedure, compactify, equivalence, rzzCCS, counts⟩

end QCertBench.COMPACTIFY
