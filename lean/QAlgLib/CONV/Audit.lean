import QAlgLib.CONV.Main
import QAlgLib.CONV.Sanity

/-!
# CONV: axiom audit

Prints the axioms of the main theorem, of the derivation of the block's other sentences, and of the
checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.CONV.statement
#print axioms QAlgLib.CONV.shiftLaw
#print axioms QAlgLib.CONV.shiftDiagonal
#print axioms QAlgLib.CONV.derived
#print axioms QAlgLib.CONV.circulantDiagonal
#print axioms QAlgLib.CONV.exercise2
#print axioms QAlgLib.CONV.convolutionSqrtN
#print axioms QAlgLib.CONV.shift_single
#print axioms QAlgLib.CONV.shift_eq_circulant
#print axioms QAlgLib.CONV.shiftLaw_one
#print axioms QAlgLib.CONV.cconv_one
#print axioms QAlgLib.CONV.hadamard_X_eq_Z_hadamard
#print axioms QAlgLib.CONV.hadamard_X_eq_Z_hadamard'
#print axioms QAlgLib.CONV.shift_two_minus
#print axioms QAlgLib.CONV.identity_circulant
#print axioms QAlgLib.CONV.convolution_delta
#print axioms QAlgLib.CONV.dwConv_delta
#print axioms QAlgLib.CONV.exercise2_real
#print axioms QAlgLib.CONV.lomont67
#print axioms QAlgLib.CONV.lomont68
