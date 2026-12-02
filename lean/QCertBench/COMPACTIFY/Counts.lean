import QCertBench.COMPACTIFY.Figure
import QCertBench.COMPACTIFY.Statement

/-!
# COMPACTIFY: the procedure and the counts

`procedure : Procedure`: each special neighbour is a neighbour of its measured vertex in the graph of
the previous step, and the seven steps end at the compactified graph (the drawn panels of Fig. S2,
`Figure.lean`). `counts : Counts`: 5 qubits and 3 measurements against 12 and 10, by evaluation.
-/

namespace QCertBench.COMPACTIFY

open QCertBench.CLUSTER QCertBench.ZZPATTERN QCertBench.GADGETTHM

set_option maxRecDepth 100000

/-- **The procedure of Fig. S2** (SM pp. 5–6, (S26)). -/
theorem procedure : Procedure := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, G₇_eq⟩
  · rw [G₁_eq]; decide
  · rw [G₄_eq]; decide
  · rw [G₅_eq]; decide
  · rw [G₆_eq]; decide

/-- **The counts** (main text p. 2, "12(10) to 5(3)"). -/
theorem counts : Counts := by
  unfold Counts
  decide +kernel

end QCertBench.COMPACTIFY
