import QCertBench.CIRCUIT.Circuits
import QCertBench.CIRCUIT.Runs

/-!
# CIRCUIT: main theorem

`statement` is the claim of item `CIRCUIT` (`QCertBench.CIRCUIT.Statement`): the circuit and
measurement results of de Wolf (arXiv:1907.09415v6) §1.2.2, §1.3, §1.4, §2.1.2, §4.5 and Lin Lin
(arXiv:2201.08309v1) §1.1, §1.3, Example 2.5, about the model of `QCertBench.CIRCUIT.Model`.

The proofs are in `Basic` (`Register`, `Tensor`), `Gates` (`GatesUnitary`, `GateActions`,
`Controlled`), `Circuits` (`Sequential`, `Parallel`, `Inverse`), `Measure` (`BornRule`,
`RegisterMeasurement`, `Postselection`) and `Runs` (`RepeatUntilSuccess`, `FlagMeasurement`).
-/

namespace QCertBench.CIRCUIT

theorem statement : Statement.{u, v} :=
  ⟨register, tensor_claim, gates_unitary, gate_actions, controlled_claim, sequential, parallel,
    inverse_claim, born_rule, register_measurement, postselection, flag_measurement,
    repeat_until_success⟩

end QCertBench.CIRCUIT
