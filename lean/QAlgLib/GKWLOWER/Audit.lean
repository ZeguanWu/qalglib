import QAlgLib.GKWLOWER.Main
import QAlgLib.GKWLOWER.Sanity

/-!
# GKWLOWER: audit

Axiom audit of the claims this item proves and of the lemmas behind them. The only admissible axioms
are `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). No theorem takes a flagged
result as a hypothesis; `CliffordCount` is a named proposition and the condition of two local
results, not an axiom.

* `statement`: the three claims of `Statement`. The target, `Theorem_4_3_restricted`, is not proved.
* `reduction_4_11`: the reduction through Claim 4.11 (no condition).
* `counting_4_13`, `theorem_4_3_of_cliffordCount`: local results under the extra condition
  `CliffordCount`.
* `card_le_of_bad`, `card_code_le`, `canon_eq`, `count_arith`, `log_step`, `sqrt_logb_le`: the
  steps of the counting argument and of the reduction.
* The last block: the sanity checks.
-/

#check (QAlgLib.GKWLOWER.statement : QAlgLib.GKWLOWER.Statement)

#print axioms QAlgLib.GKWLOWER.statement
#print axioms QAlgLib.GKWLOWER.reduction_4_11
#print axioms QAlgLib.GKWLOWER.counting_4_13
#print axioms QAlgLib.GKWLOWER.theorem_4_3_of_cliffordCount

#print axioms QAlgLib.GKWLOWER.card_le_of_bad
#print axioms QAlgLib.GKWLOWER.card_code_le
#print axioms QAlgLib.GKWLOWER.canon_eq
#print axioms QAlgLib.GKWLOWER.count_arith
#print axioms QAlgLib.GKWLOWER.log_step
#print axioms QAlgLib.GKWLOWER.sqrt_logb_le

#print axioms QAlgLib.GKWLOWER.range_4_3
#print axioms QAlgLib.GKWLOWER.range_4_13
#print axioms QAlgLib.GKWLOWER.theorem_4_3_hyps
#print axioms QAlgLib.GKWLOWER.theorem_4_3_conclusion_fails_at_one
#print axioms QAlgLib.GKWLOWER.proposition_4_13_hyps
#print axioms QAlgLib.GKWLOWER.proposition_4_13_conclusion_fails_at_zero
#print axioms QAlgLib.GKWLOWER.cliffordCount_zero
