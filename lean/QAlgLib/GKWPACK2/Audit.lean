import QAlgLib.GKWPACK2.Main
import QAlgLib.GKWPACK2.Sanity

/-!
# GKWPACK2: audit

Axiom audit of the main theorem and its steps. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). The flagged result
`QAlgLib.FLAGGED.UnitaryCoveringLowerBound` (proof not found yet, `items/FLAGGED_RESULTS.md`) is a
definition, not an axiom: it appears as the hypothesis of `Statement` and of the theorems that use
it, never in the axiom lists below.

* `statement`: the main theorem, `Statement := UnitaryCoveringLowerBound → Fact_4_16`.
* `fact_4_16`: the same, as a function of the flagged hypothesis.
* `exists_sep_qubits`, `exists_sep_finset`, `hsNorm_submatrix`, `submatrix_mem_unitaryGroup`: the
  packing from covering and the relabelling of the basis.
* The last block: the sanity checks.
-/

#check (QAlgLib.GKWPACK2.statement : QAlgLib.GKWPACK2.Statement)
#check (QAlgLib.GKWPACK2.fact_4_16 :
  QAlgLib.FLAGGED.UnitaryCoveringLowerBound → QAlgLib.GKWPACK2.Fact_4_16)

#print axioms QAlgLib.GKWPACK2.statement
#print axioms QAlgLib.GKWPACK2.fact_4_16

#print axioms QAlgLib.GKWPACK2.exists_sep_qubits
#print axioms QAlgLib.GKWPACK2.exists_sep_finset
#print axioms QAlgLib.GKWPACK2.hsNorm_submatrix
#print axioms QAlgLib.GKWPACK2.submatrix_mem_unitaryGroup

#print axioms QAlgLib.GKWPACK2.frob_le_iff_hsNorm_le
#print axioms QAlgLib.GKWPACK2.one_is_net
#print axioms QAlgLib.GKWPACK2.hyps_fact_4_16
#print axioms QAlgLib.GKWPACK2.hyps_unitary
#print axioms QAlgLib.GKWPACK2.traceDist_choiState_phase
#print axioms QAlgLib.GKWPACK2.restricted_of_fact_4_16
