import QAlgLib.SHADOWS.Main
import QAlgLib.SHADOWS.Sanity

/-!
# SHADOWS: axiom audit

Prints the axioms of the main theorem `statement`, of its ten parts, of the key lemmas and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.SHADOWS.statement

#print axioms QAlgLib.SHADOWS.shadowFacts
#print axioms QAlgLib.SHADOWS.estUnbiased
#print axioms QAlgLib.SHADOWS.lemma1
#print axioms QAlgLib.SHADOWS.theorem1
#print axioms QAlgLib.SHADOWS.pauliPrimitive
#print axioms QAlgLib.SHADOWS.prop2Shadow
#print axioms QAlgLib.SHADOWS.prop2Local
#print axioms QAlgLib.SHADOWS.lemma3
#print axioms QAlgLib.SHADOWS.lemma4
#print axioms QAlgLib.SHADOWS.prop3

#print axioms QAlgLib.SHADOWS.theorem1_of
#print axioms QAlgLib.SHADOWS.bijective_of_primitive
#print axioms QAlgLib.SHADOWS.lemma1_of
#print axioms QAlgLib.SHADOWS.qchan_eq
#print axioms QAlgLib.SHADOWS.qT_eq
#print axioms QAlgLib.SHADOWS.chan2_pauli
#print axioms QAlgLib.SHADOWS.snFun_le_core

#print axioms QAlgLib.SHADOWS.theorem1_hyps
#print axioms QAlgLib.SHADOWS.shadowSq_zero_pauli
