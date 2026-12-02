import QCertBench.SHADOWS.Main
import QCertBench.SHADOWS.Sanity

/-!
# SHADOWS: axiom audit

Prints the axioms of the main theorem `statement`, of its ten parts, of the key lemmas and of the
sanity checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.SHADOWS.statement

#print axioms QCertBench.SHADOWS.shadowFacts
#print axioms QCertBench.SHADOWS.estUnbiased
#print axioms QCertBench.SHADOWS.lemma1
#print axioms QCertBench.SHADOWS.theorem1
#print axioms QCertBench.SHADOWS.pauliPrimitive
#print axioms QCertBench.SHADOWS.prop2Shadow
#print axioms QCertBench.SHADOWS.prop2Local
#print axioms QCertBench.SHADOWS.lemma3
#print axioms QCertBench.SHADOWS.lemma4
#print axioms QCertBench.SHADOWS.prop3

#print axioms QCertBench.SHADOWS.theorem1_of
#print axioms QCertBench.SHADOWS.bijective_of_primitive
#print axioms QCertBench.SHADOWS.lemma1_of
#print axioms QCertBench.SHADOWS.qchan_eq
#print axioms QCertBench.SHADOWS.qT_eq
#print axioms QCertBench.SHADOWS.chan2_pauli
#print axioms QCertBench.SHADOWS.snFun_le_core

#print axioms QCertBench.SHADOWS.theorem1_hyps
#print axioms QCertBench.SHADOWS.shadowSq_zero_pauli
