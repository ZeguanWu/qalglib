import QCertBench.HADAMARDTEST.Swap

/-!
# HADAMARDTEST: the main theorem

`statement : Statement`: Lin Lin (arXiv:2201.08309v1) §3.1, the Hadamard test (Fig. 3.1,
Eq. (3.3)), the imaginary Hadamard test (Fig. 3.2, Eqs. (3.4)–(3.6)) and its variant with `S`,
the combined identity, the swap of two registers and the SWAP test (Example 3.1, Fig. 3.3,
Eq. (3.7)).
-/

namespace QCertBench.HADAMARDTEST

/-- **Item `HADAMARDTEST`**: the statement of `QCertBench.HADAMARDTEST.Statement`. -/
theorem statement : Statement :=
  ⟨phase_gate, real_test, imag_test, imag_test_S, combined, reg_swap, swap_test⟩

end QCertBench.HADAMARDTEST
