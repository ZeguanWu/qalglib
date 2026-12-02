import QCertBench.QDETBAL.Basis
import QCertBench.QDETBAL.Sanity

/-!
# QDETBAL: the main theorem

`statement : Statement`: the seven claims about quantum detailed balance (CKBG23 Definitions II.1–II.2
and Proposition II.1; TOVPV09 §6; the relation of the two definitions). `gibbsFixedPoint_nontrivial`
shows that a nonzero generator satisfies the hypotheses of Proposition II.1; it is not part of
`Statement`.
-/

namespace QCertBench.QDETBAL

open Matrix QCertBench.CPTP QCertBench.DENSITY

/-- **The item's statement.** -/
theorem statement : Statement.{u, v} :=
  ⟨adjointForms, traceGenerator, gibbsFixedPoint, approxDetailedBalance, temmeFixedPoint,
    temmeCriterion, relation⟩

/-- **A nonzero generator satisfies the hypotheses of Proposition II.1**: `𝓛[M] = Tr(M)ρ − M` at the
maximally mixed state `ρ` of a system with at least two levels generates a trace-preserving map
(`TraceGenerator`, since `Tr 𝓛[M] = 0`) and satisfies `ρ`-detailed balance. -/
theorem gibbsFixedPoint_nontrivial {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X] :
    GeneratesTracePreserving (Sanity.depol (Sanity.maxMixed X)) ∧
      IsDetailedBalance (Sanity.maxMixed X) (Sanity.depol (Sanity.maxMixed X)) ∧
      Sanity.depol (Sanity.maxMixed X) ≠ 0 := by
  have h := Sanity.detailedBalance_depol (X := X)
  exact ⟨(generatesTracePreserving_iff _).2 ((hsAdjoint_one_eq_zero_iff _).2 h.2.1), h.1,
    Sanity.depol_ne_zero⟩

end QCertBench.QDETBAL
