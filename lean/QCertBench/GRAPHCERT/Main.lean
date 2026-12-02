import QCertBench.GRAPHCERT.Core

/-!
# GRAPHCERT: the main theorem

`QCertBench.GRAPHCERT.statement : Statement`: MK18 (arXiv:1801.05057v1): the measurement projectors
of Eq. (4), completeness (Eq. (2)), Eqs. (7)–(8), the Appendix's spectrum of `Q` (eigenvalues at
most one) and soundness `Tr(P_fail ρ_out) ≤ 1/M` (Eq. (9)).
-/

namespace QCertBench.GRAPHCERT

universe u

/-- **The main theorem of item GRAPHCERT.** -/
theorem statement : Statement.{u} :=
  ⟨measProjector, completeness, failTrace, spectrum, soundness⟩

end QCertBench.GRAPHCERT
