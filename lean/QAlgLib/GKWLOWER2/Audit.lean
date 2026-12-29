import QAlgLib.GKWLOWER2.Main
import QAlgLib.GKWLOWER2.Sanity

/-!
# GKWLOWER2: audit

Axiom audit of the main theorem and its steps. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). The flagged result
`QAlgLib.FLAGGED.UnitaryCoveringLowerBound` (proof not found yet, `items/FLAGGED_RESULTS.md`) is a
definition, not an axiom: it appears as the hypothesis of `Statement` and of the theorems that use
it, never in the axiom lists below.

* `statement`: the main theorem, `Statement := UnitaryCoveringLowerBound → Proposition_4_13 ∧
  Theorem_4_3`.
* `theorem_4_3`, `proposition_4_13`: its two parts, as functions of the flagged hypothesis.
* `theorem_4_3_of_proposition_4_13`, `exists_hard_unitary`: the reduction and the counting argument,
  with no flagged hypothesis.
* The inputs from other items: Fact 4.16 under the flag (item `GKWPACK2`) and the number of Clifford
  unitaries (item `AGCLIFF`), with no hypothesis.
* The last block: the sanity checks.
-/

#check (QAlgLib.GKWLOWER2.statement : QAlgLib.GKWLOWER2.Statement)
#check (QAlgLib.GKWLOWER2.statement : QAlgLib.FLAGGED.UnitaryCoveringLowerBound →
  QAlgLib.GKWLOWER2.Proposition_4_13 ∧ QAlgLib.GKWLOWER2.Theorem_4_3)
#check (QAlgLib.GKWLOWER2.theorem_4_3 :
  QAlgLib.FLAGGED.UnitaryCoveringLowerBound → QAlgLib.GKWLOWER2.Theorem_4_3)
#check (QAlgLib.GKWLOWER2.proposition_4_13 :
  QAlgLib.FLAGGED.UnitaryCoveringLowerBound → QAlgLib.GKWLOWER2.Proposition_4_13)
#check (QAlgLib.GKWLOWER2.theorem_4_3_of_proposition_4_13 :
  QAlgLib.GKWLOWER2.Proposition_4_13 → QAlgLib.GKWLOWER2.Theorem_4_3)
#check (QAlgLib.AGCLIFF.cliffordCount : QAlgLib.GKWLOWER.CliffordCount)

#print axioms QAlgLib.GKWLOWER2.statement
#print axioms QAlgLib.GKWLOWER2.theorem_4_3
#print axioms QAlgLib.GKWLOWER2.proposition_4_13

#print axioms QAlgLib.GKWLOWER2.theorem_4_3_of_proposition_4_13
#print axioms QAlgLib.GKWLOWER2.exists_hard_unitary

#print axioms QAlgLib.GKWPACK2.fact_4_16
#print axioms QAlgLib.AGCLIFF.cliffordCount

#print axioms QAlgLib.GKWLOWER2.range_nonempty
#print axioms QAlgLib.GKWLOWER2.range_not_contained
#print axioms QAlgLib.GKWLOWER2.theorem_4_3_hyps
#print axioms QAlgLib.GKWLOWER2.proposition_4_13_hyps
#print axioms QAlgLib.GKWLOWER2.theorem_4_3_conclusion_fails_at_one
#print axioms QAlgLib.GKWLOWER2.proposition_4_13_conclusion_fails_at_zero
#print axioms QAlgLib.GKWLOWER2.restricted_of_theorem_4_3
#print axioms QAlgLib.GKWLOWER2.restricted_of_proposition_4_13
#print axioms QAlgLib.GKWLOWER2.bound_at_fixed_error
