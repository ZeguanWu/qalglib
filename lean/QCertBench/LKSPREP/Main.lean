import QCertBench.LKSPREP.PrepCost

/-!
# LKSPREP: the main theorem

The proof modules: `Toffoli` (App. B.2.3), `Swap` (Eq. (7), App. B.2), `LookupBasic` and `Lookup`
(Fig. 1c, Fig. 1d, Table 2), `LookupArith` (Table 2's qubit column, `O(√(bN))`), `PrepWires`,
`PrepLabels`, `PrepSteps`, `PrepRun` (the run of §3's program), `PrepError` (the error and the choice of
`b`), `PrepCost` (the counts).
-/

namespace QCertBench.LKSPREP

/-- **LKSPREP.** Low–Kliuchnikov–Schaeffer (arXiv:1812.00954v2) §2, §3, App. B.2 and App. D.1: the
SelectSwap lookup with dirty qubits, with exact T counts, and the state preparation with the error from
`b` bits of precision. -/
theorem statement : Statement :=
  ⟨toffoli_circuit, swap_network, garbage_lookup, dirty_lookup, lookup_cost, qubit_count, sqrt_cost,
    state_prep, state_prep_cost, precision_choice⟩

end QCertBench.LKSPREP
