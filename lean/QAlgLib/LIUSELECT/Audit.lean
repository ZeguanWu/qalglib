import QAlgLib.LIUSELECT.Main
import QAlgLib.LIUSELECT.Sanity

/-!
# LIUSELECT: audit (part 1)

Axiom audit of the main theorem of part 1 and its parts. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). Part 1 takes no flagged hypothesis.

* `statement`: the main theorem of part 1, `Statement` (`Kickback ∧ CatalystProduct ∧ Lemma11`).
* `kickback`, `catalystProduct`, `lemma11`: its three claims.
* `core`: the select circuit for any table of integers, exact given the catalyst (Eq. (C3)).
* `rounded`: the rounded unitaries and the error `4π 2^κ / 2^B`.
* `cost_le`: the cost bound.
-/

#check (QAlgLib.LIUSELECT.statement : QAlgLib.LIUSELECT.Statement)

#print axioms QAlgLib.LIUSELECT.statement
#print axioms QAlgLib.LIUSELECT.kickback
#print axioms QAlgLib.LIUSELECT.catalystProduct
#print axioms QAlgLib.LIUSELECT.lemma11
#print axioms QAlgLib.LIUSELECT.core
#print axioms QAlgLib.LIUSELECT.rounded
#print axioms QAlgLib.LIUSELECT.cost_le
#print axioms QAlgLib.LIUSELECT.lemma11_hyps
#print axioms QAlgLib.LIUSELECT.exactGiven_unique
#print axioms QAlgLib.LIUSELECT.errorBound_lt_two
