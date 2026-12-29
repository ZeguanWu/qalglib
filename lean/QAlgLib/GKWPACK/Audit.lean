import QAlgLib.GKWPACK.Main
import QAlgLib.GKWPACK.Sanity

/-!
# GKWPACK: audit

Axiom audit of the main theorem and its parts. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). No theorem takes a flagged result as a
hypothesis.

* `statement`: the main theorem, `Statement`.
* `eq_66_68`, `eq_75_77`, `fact_4_14`, `expUnitary`, `eq_78_80`, `fact_4_16_restricted`: its six
  claims.
* `exists_separated`, `card_close_le`, `exists_indep`: the packing, the phase discretization and the
  selection in the proof of Fact 4.16.
* The last block: the sanity checks and the counterexample to the printed (80).
-/

#check (QAlgLib.GKWPACK.statement : QAlgLib.GKWPACK.Statement)

#print axioms QAlgLib.GKWPACK.statement
#print axioms QAlgLib.GKWPACK.eq_66_68
#print axioms QAlgLib.GKWPACK.eq_75_77
#print axioms QAlgLib.GKWPACK.fact_4_14
#print axioms QAlgLib.GKWPACK.expUnitary
#print axioms QAlgLib.GKWPACK.eq_78_80
#print axioms QAlgLib.GKWPACK.fact_4_16_restricted

#print axioms QAlgLib.GKWPACK.exists_separated
#print axioms QAlgLib.GKWPACK.card_close_le
#print axioms QAlgLib.GKWPACK.exists_indep

#print axioms QAlgLib.GKWPACK.hyps_66_68
#print axioms QAlgLib.GKWPACK.hyps_fact_4_14
#print axioms QAlgLib.GKWPACK.hyps_78_80
#print axioms QAlgLib.GKWPACK.hyps_fact_4_16
#print axioms QAlgLib.GKWPACK.traceDist_choiState_phase
#print axioms QAlgLib.GKWPACK.printed_eq80_fails
