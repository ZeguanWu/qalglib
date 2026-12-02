import QCertBench.PAULI.Main
import QCertBench.PAULI.Sanity

/-!
# PAULI: axiom audit

Prints the axioms the main theorem depends on, then those of its parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.PAULI.statement

#print axioms QCertBench.PAULI.pauliBasis
#print axioms QCertBench.PAULI.characteristicFunction
#print axioms QCertBench.PAULI.pauliGroup_claim
#print axioms QCertBench.PAULI.gateConjugations
#print axioms QCertBench.PAULI.cliffordMembers
#print axioms QCertBench.PAULI.cliffordGeneration
#print axioms QCertBench.PAULI.stabilizerBasics
#print axioms QCertBench.PAULI.groupDeterminesState
#print axioms QCertBench.PAULI.generatorsDetermineState
#print axioms QCertBench.PAULI.stabilizerTheorem

#print axioms QCertBench.PAULI.not_literal_generation
#print axioms QCertBench.PAULI.not_generated_by_gates
#print axioms QCertBench.PAULI.exists_phase_not_circuit
#print axioms QCertBench.PAULI.not_isCliffordState_example
#print axioms QCertBench.PAULI.stabilizer_zero
#print axioms QCertBench.PAULI.generators_exist
#print axioms QCertBench.PAULI.group_exists
