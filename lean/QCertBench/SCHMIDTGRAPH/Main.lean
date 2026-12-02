import QCertBench.SCHMIDTGRAPH.Ranks
import QCertBench.SCHMIDTGRAPH.Statement

/-!
# SCHMIDTGRAPH: the main theorem

`statement : Statement`: HEB04 (arXiv:quant-ph/0307130v7) Proposition 3, Eqs. (41) and (43), and HDERVB06
(arXiv:quant-ph/0602096v1) Propositions 8 and 10, with the flat spectrum (block `schmidtgraph`).
-/

namespace QCertBench.SCHMIDTGRAPH

universe u

theorem reducedStateB : ReducedStateB.{u} := fun _ _ _ G _ A => reducedStateB_apply G A

theorem stabilizerSum : StabilizerSum.{u} := fun _ _ _ G _ A _ e =>
  ⟨finite_stabA G A e, stabilizerSum_apply G A e⟩

theorem projectorForm : ProjectorForm.{u} := fun _ _ _ G _ A _ e => projectorForm_apply G A e

theorem basisForm : BasisForm.{u} := fun _ _ _ G _ A => basisForm_apply G A

theorem rangeSpan : RangeSpan.{u} := fun _ _ _ G _ A => rangeSpan_apply G A

theorem flatSpectrum : FlatSpectrum.{u} := fun _ _ _ G _ A _ e μ v hv h =>
  flatSpectrum_apply G A e μ v hv h

theorem schmidtRank : SchmidtRank.{u} := fun _ _ _ G _ A => schmidtRank_apply G A

theorem stabilizerRank : StabilizerRank.{u} := fun _ _ _ G _ A _ e => stabilizerRank_apply G A e

/-- **The statement of item SCHMIDTGRAPH.** -/
theorem statement : Statement.{u} :=
  ⟨reducedStateB, stabilizerSum, projectorForm, basisForm, rangeSpan, flatSpectrum, schmidtRank,
    stabilizerRank⟩

end QCertBench.SCHMIDTGRAPH
