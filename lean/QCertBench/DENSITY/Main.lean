import QCertBench.DENSITY.Purify

/-!
# DENSITY: main theorem

`statement : Statement`: density operators, the partial trace and purifications, after Watrous
(`TQI`) §2.1.2–2.1.3 and Lin Lin (arXiv:2201.08309v1) §1.2. The claims `States`, `Evolution`,
`Born`, `PartialTrace` and `Subsystem` are proved in `QCertBench.DENSITY.Basic`, and
`Purification` (TQI Theorem 2.10, Corollary 2.11) in `QCertBench.DENSITY.Purify`.
-/

namespace QCertBench.DENSITY

/-- The statement of item `DENSITY`. -/
theorem statement : Statement :=
  ⟨states, evolution, born, partialTrace, subsystem, purification⟩

end QCertBench.DENSITY
