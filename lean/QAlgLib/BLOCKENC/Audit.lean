import QAlgLib.BLOCKENC.Main
import QAlgLib.BLOCKENC.Sanity

/-!
# BLOCKENC: axiom audit

Prints the axioms of the main theorem and of its two parts, and of the definition checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.BLOCKENC.statement
#print axioms QAlgLib.BLOCKENC.normBound
#print axioms QAlgLib.BLOCKENC.trivial
#print axioms QAlgLib.BLOCKENC.isBlockEncoding_one
#print axioms QAlgLib.BLOCKENC.hadamard_isBlockEncoding
#print axioms QAlgLib.BLOCKENC.isBlockEncoding_iff_projected
#print axioms QAlgLib.BLOCKENC.isStandardForm_iff
#print axioms QAlgLib.BLOCKENC.pad_mul
#print axioms QAlgLib.BLOCKENC.pad_injective
