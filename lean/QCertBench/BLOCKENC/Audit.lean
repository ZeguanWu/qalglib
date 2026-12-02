import QCertBench.BLOCKENC.Main
import QCertBench.BLOCKENC.Sanity

/-!
# BLOCKENC: axiom audit

Prints the axioms of the main theorem and of its two parts, and of the definition checks in
`Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.BLOCKENC.statement
#print axioms QCertBench.BLOCKENC.normBound
#print axioms QCertBench.BLOCKENC.trivial
#print axioms QCertBench.BLOCKENC.isBlockEncoding_one
#print axioms QCertBench.BLOCKENC.hadamard_isBlockEncoding
#print axioms QCertBench.BLOCKENC.isBlockEncoding_iff_projected
#print axioms QCertBench.BLOCKENC.isStandardForm_iff
#print axioms QCertBench.BLOCKENC.pad_mul
#print axioms QCertBench.BLOCKENC.pad_injective
