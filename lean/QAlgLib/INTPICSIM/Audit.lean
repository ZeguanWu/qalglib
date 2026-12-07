import QAlgLib.INTPICSIM.Main
import QAlgLib.INTPICSIM.Sanity

/-!
# INTPICSIM: axiom audit

Prints the axioms of the main theorem `statement`, of its five parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.INTPICSIM.statement

#print axioms QAlgLib.INTPICSIM.lemma6
#print axioms QAlgLib.INTPICSIM.segmentBound
#print axioms QAlgLib.INTPICSIM.queryBound
#print axioms QAlgLib.INTPICSIM.mBoundScale
#print axioms QAlgLib.INTPICSIM.qubitBound

#print axioms QAlgLib.INTPICSIM.Sanity.hypotheses_hold
#print axioms QAlgLib.INTPICSIM.Sanity.exists_M
#print axioms QAlgLib.INTPICSIM.Sanity.zero_A
#print axioms QAlgLib.INTPICSIM.Sanity.zero_B
