import QCertBench.QSVT.Theorem17
import QCertBench.QSVT.WellDefined
import QCertBench.QSVT.Exists
import QCertBench.QSVT.Lemma14
import QCertBench.QSVT.Real
import QCertBench.QSVT.Circuit

/-!
# QSVT: the main theorem

`statement : Statement` proves the frozen statement of item `QSVT`. Public lemmas for later items:
`theorem17_odd`, `theorem17_even`, `corollary18_of_achieves` (for `P` of `deg ≤ n`, with `Φ` from
`QSPREAL.corollary8_of_condP` or `corollary10_of_le`), `achieves_neg`, `exists_svd`, `svOdd_eq`,
`svEven_eq`, `phaseOp_eq`, `exists_block`, `block_alt`, `act_phaseProg`, `act_progL`.
-/

namespace QCertBench.QSVT

universe u

/-- The closed form of the phase operators, GSLW (26), (28). -/
theorem phaseForm (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : PhaseForm E :=
  fun P φ hP => phaseOp_eq P φ hP

/-- **Item `QSVT`**: GSLW Definitions 11, 16, Lemma 14, Theorem 17, Corollary 18 and Lemma 19. -/
theorem statement : Statement.{u} :=
  ⟨fun E _ _ _ => ⟨definition11, wellDefined, phaseForm E, lemma14, theorem17⟩,
    parityOfAchieves, corollary18, lemma19⟩

end QCertBench.QSVT
