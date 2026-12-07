import QAlgLib.PAULI.Main
import QAlgLib.PAULI.Sanity

/-!
# PAULI: axiom audit

Prints the axioms the main theorem depends on, then those of its parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.PAULI.statement

#print axioms QAlgLib.PAULI.pauliBasis
#print axioms QAlgLib.PAULI.characteristicFunction
#print axioms QAlgLib.PAULI.pauliGroup_claim
#print axioms QAlgLib.PAULI.gateConjugations
#print axioms QAlgLib.PAULI.cliffordMembers
#print axioms QAlgLib.PAULI.cliffordGeneration
#print axioms QAlgLib.PAULI.stabilizerBasics
#print axioms QAlgLib.PAULI.groupDeterminesState
#print axioms QAlgLib.PAULI.generatorsDetermineState
#print axioms QAlgLib.PAULI.stabilizerTheorem

#print axioms QAlgLib.PAULI.not_literal_generation
#print axioms QAlgLib.PAULI.not_generated_by_gates
#print axioms QAlgLib.PAULI.exists_phase_not_circuit
#print axioms QAlgLib.PAULI.not_isCliffordState_example
#print axioms QAlgLib.PAULI.stabilizer_zero
#print axioms QAlgLib.PAULI.generators_exist
#print axioms QAlgLib.PAULI.group_exists
