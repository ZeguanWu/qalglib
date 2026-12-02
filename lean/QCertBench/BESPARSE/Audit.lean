import QCertBench.BESPARSE.Main
import QCertBench.BESPARSE.Sanity

/-!
# BESPARSE: axiom audit

Prints the axioms of the main theorem and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.BESPARSE.statement
#print axioms QCertBench.BESPARSE.lemma48
#print axioms QCertBench.BESPARSE.zero_hyps
#print axioms QCertBench.BESPARSE.identity_hyps
#print axioms QCertBench.BESPARSE.dense_hyps
#print axioms QCertBench.BESPARSE.explicit_hyps
#print axioms QCertBench.BESPARSE.ones_hyps
#print axioms QCertBench.BESPARSE.sparsity_le_of_row
#print axioms QCertBench.BESPARSE.sparsity_le_of_col
#print axioms QCertBench.BESPARSE.no_row_oracle_of_overflow
#print axioms QCertBench.BESPARSE.entry_of_value
#print axioms QCertBench.BESPARSE.not_blockEncoding_zero
#print axioms QCertBench.BESPARSE.printed_eps
#print axioms QCertBench.BESPARSE.explicit_block
