import QCertBench.ROAA.Trace

/-!
# ROAA: the main theorem
-/

namespace QCertBench.ROAA

/-- **The main theorem of item `ROAA`.** -/
theorem statement : Statement :=
  ⟨setupIff, eq11, eq12, eq13, eq14, oaaBridge, unitarity_error, eq15, lemma14, eq16, bigO⟩

end QCertBench.ROAA
