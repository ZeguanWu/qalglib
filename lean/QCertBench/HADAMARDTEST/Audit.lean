import QCertBench.HADAMARDTEST.Main
import QCertBench.HADAMARDTEST.Sanity

/-!
# HADAMARDTEST: axiom audit

Prints the axioms of the main theorem, of each of its seven parts and of the Sanity checks. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md rule 2).
-/

#print axioms QCertBench.HADAMARDTEST.statement
#print axioms QCertBench.HADAMARDTEST.phase_gate
#print axioms QCertBench.HADAMARDTEST.real_test
#print axioms QCertBench.HADAMARDTEST.imag_test
#print axioms QCertBench.HADAMARDTEST.imag_test_S
#print axioms QCertBench.HADAMARDTEST.combined
#print axioms QCertBench.HADAMARDTEST.reg_swap
#print axioms QCertBench.HADAMARDTEST.swap_test
#print axioms QCertBench.HADAMARDTEST.real_eigen_check
#print axioms QCertBench.HADAMARDTEST.phase_eigen_check
#print axioms QCertBench.HADAMARDTEST.check_S
#print axioms QCertBench.HADAMARDTEST.check_eq_3_12
#print axioms QCertBench.HADAMARDTEST.check_swap_equal
#print axioms QCertBench.HADAMARDTEST.regSwap_one
