import QAlgLib.PATTERN.Main
import QAlgLib.PATTERN.Sanity

/-!
# PATTERN: axiom audit

Prints the axioms of the main theorem `statement2` and of the first statement `statement`, then
those of their parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.PATTERN.statement2
#print axioms QAlgLib.PATTERN.statement

#print axioms QAlgLib.PATTERN.signals
#print axioms QAlgLib.PATTERN.definiteness
#print axioms QAlgLib.PATTERN.liveSets
#print axioms QAlgLib.PATTERN.counts
#print axioms QAlgLib.PATTERN.measBasis
#print axioms QAlgLib.PATTERN.pauliMeasurements
#print axioms QAlgLib.PATTERN.anglesMod2Pi
#print axioms QAlgLib.PATTERN.actions
#print axioms QAlgLib.PATTERN.dependentMeasurement
#print axioms QAlgLib.PATTERN.actionsCommute

#print axioms QAlgLib.PATTERN.jPat_valid
#print axioms QAlgLib.PATTERN.jPrinted_valid
#print axioms QAlgLib.PATTERN.jPat_live
#print axioms QAlgLib.PATTERN.empty_valid
#print axioms QAlgLib.PATTERN.jPatFin_valid
