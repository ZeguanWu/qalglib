import QAlgLib.GKWCOUNT.Main
import QAlgLib.GKWCOUNT.Sanity
import QAlgLib.GKWCOUNT.Main2
import QAlgLib.GKWCOUNT.Sanity2

/-!
# GKWCOUNT: audit (parts 1 and 2)

Axiom audit of the main theorem and its parts. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). No theorem takes a flagged result as a
hypothesis.

* `statement`: the main theorem of part 1, `Statement`.
* `factA6`, `lemmaA5`: its two claims.
* `normal_form`, `card_famStab_zeros`, `famStab_zeros_char`, `gather`, `cnotCtrl_fixes`, `trim`: the steps of
  the proof of Lemma A.5.
* `eq_blockLast`, `card_stab_choi`, `trace_string_ketbra`, `trace_choi`, `prop_A12`: the steps of the proof of
  Fact A.6.
* The sanity checks of part 1.
* `statement2`: the main theorem of part 2, `Statement2`.
* `factA3`, `lemmaA4`, `theoremA2`, `lemma48`: its four claims.
* `altProd_eq`, `cleanup`, `genGroup_fixes`, `card_genGroup`: the steps of the proof of Lemma A.4.
* `card_famStab_pow`, `card_famStab_le_tensor`, `act_mProd_tensor_zero`, `mProd_pad`: the steps of the
  proof of Theorem A.2.
* The last block: the sanity checks of part 2.
-/

#check (QAlgLib.GKWCOUNT.statement : QAlgLib.GKWCOUNT.Statement)

#print axioms QAlgLib.GKWCOUNT.statement
#print axioms QAlgLib.GKWCOUNT.factA6
#print axioms QAlgLib.GKWCOUNT.lemmaA5

#print axioms QAlgLib.GKWCOUNT.normal_form
#print axioms QAlgLib.GKWCOUNT.card_famStab_zeros
#print axioms QAlgLib.GKWCOUNT.famStab_zeros_char
#print axioms QAlgLib.GKWCOUNT.gather
#print axioms QAlgLib.GKWCOUNT.cnotCtrl_fixes
#print axioms QAlgLib.GKWCOUNT.trim

#print axioms QAlgLib.GKWCOUNT.eq_blockLast
#print axioms QAlgLib.GKWCOUNT.card_stab_choi
#print axioms QAlgLib.GKWCOUNT.trace_string_ketbra
#print axioms QAlgLib.GKWCOUNT.trace_choi
#print axioms QAlgLib.GKWCOUNT.prop_A12

#print axioms QAlgLib.GKWCOUNT.factA6_hyps
#print axioms QAlgLib.GKWCOUNT.lemmaA5_hyps

#check (QAlgLib.GKWCOUNT.statement2 : QAlgLib.GKWCOUNT.Statement2)

#print axioms QAlgLib.GKWCOUNT.statement2
#print axioms QAlgLib.GKWCOUNT.factA3
#print axioms QAlgLib.GKWCOUNT.lemmaA4
#print axioms QAlgLib.GKWCOUNT.theoremA2
#print axioms QAlgLib.GKWCOUNT.lemma48

#print axioms QAlgLib.GKWCOUNT.altProd_eq
#print axioms QAlgLib.GKWCOUNT.cleanup
#print axioms QAlgLib.GKWCOUNT.genGroup_fixes
#print axioms QAlgLib.GKWCOUNT.card_genGroup

#print axioms QAlgLib.GKWCOUNT.card_famStab_pow
#print axioms QAlgLib.GKWCOUNT.card_famStab_le_tensor
#print axioms QAlgLib.GKWCOUNT.act_mProd_tensor_zero
#print axioms QAlgLib.GKWCOUNT.mProd_pad

#print axioms QAlgLib.GKWCOUNT.factA3_hyps
#print axioms QAlgLib.GKWCOUNT.lemmaA4_hyps
#print axioms QAlgLib.GKWCOUNT.theoremA2_hyps
#print axioms QAlgLib.GKWCOUNT.lemma48_hyps
