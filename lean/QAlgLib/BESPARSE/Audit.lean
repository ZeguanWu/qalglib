import QAlgLib.BESPARSE.Main
import QAlgLib.BESPARSE.Sanity

/-!
# BESPARSE: axiom audit

Prints the axioms of the main theorem and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.BESPARSE.statement
#print axioms QAlgLib.BESPARSE.lemma48
#print axioms QAlgLib.BESPARSE.zero_hyps
#print axioms QAlgLib.BESPARSE.identity_hyps
#print axioms QAlgLib.BESPARSE.dense_hyps
#print axioms QAlgLib.BESPARSE.explicit_hyps
#print axioms QAlgLib.BESPARSE.ones_hyps
#print axioms QAlgLib.BESPARSE.sparsity_le_of_row
#print axioms QAlgLib.BESPARSE.sparsity_le_of_col
#print axioms QAlgLib.BESPARSE.no_row_oracle_of_overflow
#print axioms QAlgLib.BESPARSE.entry_of_value
#print axioms QAlgLib.BESPARSE.not_blockEncoding_zero
#print axioms QAlgLib.BESPARSE.printed_eps
#print axioms QAlgLib.BESPARSE.explicit_block
