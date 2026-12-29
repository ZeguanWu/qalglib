import QAlgLib.AGCLIFF.Main
import QAlgLib.AGCLIFF.Sanity

/-!
# AGCLIFF: audit

Axiom audit of the claims this item proves and of the lemmas behind them. The only admissible axioms
are `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2).

* `statement`: the six claims of `Statement`, with no condition.
* `lemma5`, `allStates`: AG04 Lemma 5 and the sentence before it.
* `circuitCount` (the target, AG04's count on p. 10 in its upper half), `cliffordUnitaryCount`,
  `cliffordCount`, `theorem_4_3_restricted`: the counts, and item `GKWLOWER`'s condition and target.
* `finalTableau_op`, `Row.op_injective`, `ket_isStabilizer`, `op_eq_of_equivalent`,
  `fixed_of_tableau`, `exists_phase_of_tableau`: the steps of the proof.
* The last block: the sanity checks.
-/

#check (QAlgLib.AGCLIFF.statement : QAlgLib.AGCLIFF.Statement)
#check (QAlgLib.AGCLIFF.cliffordCount : QAlgLib.GKWLOWER.CliffordCount)
#check (QAlgLib.AGCLIFF.theorem_4_3_restricted : QAlgLib.GKWLOWER.Theorem_4_3_restricted)

#print axioms QAlgLib.AGCLIFF.statement
#print axioms QAlgLib.AGCLIFF.lemma5
#print axioms QAlgLib.AGCLIFF.allStates
#print axioms QAlgLib.AGCLIFF.circuitCount
#print axioms QAlgLib.AGCLIFF.cliffordUnitaryCount
#print axioms QAlgLib.AGCLIFF.cliffordCount
#print axioms QAlgLib.AGCLIFF.theorem_4_3_restricted

#print axioms QAlgLib.AGCLIFF.finalTableau_op
#print axioms QAlgLib.AGCLIFF.Row.op_injective
#print axioms QAlgLib.AGCLIFF.ket_isStabilizer
#print axioms QAlgLib.AGCLIFF.op_eq_of_equivalent
#print axioms QAlgLib.AGCLIFF.fixed_of_tableau
#print axioms QAlgLib.AGCLIFF.exists_phase_of_tableau

#print axioms QAlgLib.AGCLIFF.Sanity.ketZero_isStabilizer
#print axioms QAlgLib.AGCLIFF.Sanity.equivalent_refl
#print axioms QAlgLib.AGCLIFF.Sanity.finalTableau_nil
#print axioms QAlgLib.AGCLIFF.Sanity.not_equivalent_H
#print axioms QAlgLib.AGCLIFF.Sanity.printed_reading_false
