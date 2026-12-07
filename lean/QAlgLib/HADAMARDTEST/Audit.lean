import QAlgLib.HADAMARDTEST.Main
import QAlgLib.HADAMARDTEST.Sanity

/-!
# HADAMARDTEST: axiom audit

Prints the axioms of the main theorem, of each of its seven parts and of the Sanity checks. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md rule 2).
-/

#print axioms QAlgLib.HADAMARDTEST.statement
#print axioms QAlgLib.HADAMARDTEST.phase_gate
#print axioms QAlgLib.HADAMARDTEST.real_test
#print axioms QAlgLib.HADAMARDTEST.imag_test
#print axioms QAlgLib.HADAMARDTEST.imag_test_S
#print axioms QAlgLib.HADAMARDTEST.combined
#print axioms QAlgLib.HADAMARDTEST.reg_swap
#print axioms QAlgLib.HADAMARDTEST.swap_test
#print axioms QAlgLib.HADAMARDTEST.real_eigen_check
#print axioms QAlgLib.HADAMARDTEST.phase_eigen_check
#print axioms QAlgLib.HADAMARDTEST.check_S
#print axioms QAlgLib.HADAMARDTEST.check_eq_3_12
#print axioms QAlgLib.HADAMARDTEST.check_swap_equal
#print axioms QAlgLib.HADAMARDTEST.regSwap_one
