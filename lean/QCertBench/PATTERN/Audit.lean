import QCertBench.PATTERN.Main
import QCertBench.PATTERN.Sanity

/-!
# PATTERN: axiom audit

Prints the axioms of the main theorem `statement2` and of the first statement `statement`, then
those of their parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.PATTERN.statement2
#print axioms QCertBench.PATTERN.statement

#print axioms QCertBench.PATTERN.signals
#print axioms QCertBench.PATTERN.definiteness
#print axioms QCertBench.PATTERN.liveSets
#print axioms QCertBench.PATTERN.counts
#print axioms QCertBench.PATTERN.measBasis
#print axioms QCertBench.PATTERN.pauliMeasurements
#print axioms QCertBench.PATTERN.anglesMod2Pi
#print axioms QCertBench.PATTERN.actions
#print axioms QCertBench.PATTERN.dependentMeasurement
#print axioms QCertBench.PATTERN.actionsCommute

#print axioms QCertBench.PATTERN.jPat_valid
#print axioms QCertBench.PATTERN.jPrinted_valid
#print axioms QCertBench.PATTERN.jPat_live
#print axioms QCertBench.PATTERN.empty_valid
#print axioms QCertBench.PATTERN.jPatFin_valid
