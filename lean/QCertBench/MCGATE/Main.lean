import QCertBench.MCGATE.Ctrl

/-!
# MCGATE: the main theorem

`statement : Statement` proves the frozen statement of item `MCGATE` (library block `mcgate`):
* `toffoli_claim` (`Toffoli.lean`): NC Fig. 4.9 is `ctrl (ctrl X)` in 16 two-qubit gates
  (6 `CNOT`, 2 `H`, 7 `T`/`T†`, one `S`);
* `multiControlled_claim` (`Multi.lean`): NC Fig. 4.10, `C^k(g)` with `k − 1` clean work qubits in
  `32(k − 1) + 1` gates, and controls on any pattern in at most `2k` more;
* `reflection_claim` (`Refl.lean`): `e^{iπ|0⟩⟨0|} = 1 − 2|0⟩⟨0|`, the controlled reflection in at
  most `32(k + m) + 2m` gates, and the reflection with no control;
* `controlledCircuit_claim` (`Ctrl.lean`): the controlled circuit in at most `33|C|` gates with one
  clean work qubit, the inverse circuit, and the controlled version of a clean implementation;
* `cleanCompose_claim` (`Clean.lean`): products, placement, substitution and inverses of clean
  implementations.
-/

namespace QCertBench.MCGATE

/-- **The statement of item `MCGATE`**. -/
theorem statement : Statement :=
  ⟨toffoli_claim, multiControlled_claim, reflection_claim, controlledCircuit_claim,
    cleanCompose_claim⟩

end QCertBench.MCGATE
