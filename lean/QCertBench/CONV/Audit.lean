import QCertBench.CONV.Main
import QCertBench.CONV.Sanity

/-!
# CONV: axiom audit

Prints the axioms of the main theorem, of the derivation of the block's other sentences, and of the
checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.CONV.statement
#print axioms QCertBench.CONV.shiftLaw
#print axioms QCertBench.CONV.shiftDiagonal
#print axioms QCertBench.CONV.derived
#print axioms QCertBench.CONV.circulantDiagonal
#print axioms QCertBench.CONV.exercise2
#print axioms QCertBench.CONV.convolutionSqrtN
#print axioms QCertBench.CONV.shift_single
#print axioms QCertBench.CONV.shift_eq_circulant
#print axioms QCertBench.CONV.shiftLaw_one
#print axioms QCertBench.CONV.cconv_one
#print axioms QCertBench.CONV.hadamard_X_eq_Z_hadamard
#print axioms QCertBench.CONV.hadamard_X_eq_Z_hadamard'
#print axioms QCertBench.CONV.shift_two_minus
#print axioms QCertBench.CONV.identity_circulant
#print axioms QCertBench.CONV.convolution_delta
#print axioms QCertBench.CONV.dwConv_delta
#print axioms QCertBench.CONV.exercise2_real
#print axioms QCertBench.CONV.lomont67
#print axioms QCertBench.CONV.lomont68
