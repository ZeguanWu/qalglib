import QCertBench.INTPICSIM.Main
import QCertBench.INTPICSIM.Sanity

/-!
# INTPICSIM: axiom audit

Prints the axioms of the main theorem `statement`, of its five parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.INTPICSIM.statement

#print axioms QCertBench.INTPICSIM.lemma6
#print axioms QCertBench.INTPICSIM.segmentBound
#print axioms QCertBench.INTPICSIM.queryBound
#print axioms QCertBench.INTPICSIM.mBoundScale
#print axioms QCertBench.INTPICSIM.qubitBound

#print axioms QCertBench.INTPICSIM.Sanity.hypotheses_hold
#print axioms QCertBench.INTPICSIM.Sanity.exists_M
#print axioms QCertBench.INTPICSIM.Sanity.zero_A
#print axioms QCertBench.INTPICSIM.Sanity.zero_B
