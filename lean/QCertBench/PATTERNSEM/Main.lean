import QCertBench.PATTERNSEM.Embed

/-!
# PATTERNSEM: the statement

`statement : Statement` (`Statement.lean`, frozen): DKP07 Proposition 5 (`channel`, module
`Channel`) and Proposition 7 for exact strong determinism and for strong determinism up to a
global phase (`unitaryEmbedding`, `unitaryEmbeddingUpToPhase`, module `Embed`).
-/

namespace QCertBench.PATTERNSEM

universe u c

/-- **The statement of item `PATTERNSEM`.** -/
theorem statement : Statement.{u, c} :=
  ⟨channel, unitaryEmbedding, unitaryEmbeddingUpToPhase⟩

end QCertBench.PATTERNSEM
