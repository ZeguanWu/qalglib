import QCertBench.SZEGEDYSPEC.Main
import QCertBench.SZEGEDYSPEC.Sanity
import QCertBench.SZEGEDYSPEC.Sanity2

/-!
# SZEGEDYSPEC: axiom audit

Prints the axioms the main theorem depends on, then those of its parts, the proof's main steps and
the sanity checks (`Sanity2` was added after Astra's review, note N1). Accepted code may use only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.SZEGEDYSPEC.statement

#print axioms QCertBench.SZEGEDYSPEC.spectralTheorem
#print axioms QCertBench.SZEGEDYSPEC.markovWalk
#print axioms QCertBench.SZEGEDYSPEC.phaseGapBound

#print axioms QCertBench.SZEGEDYSPEC.walk_pair
#print axioms QCertBench.SZEGEDYSPEC.relations
#print axioms QCertBench.SZEGEDYSPEC.reverse_row
#print axioms QCertBench.SZEGEDYSPEC.eigenvalue_shape
#print axioms QCertBench.SZEGEDYSPEC.noOther
#print axioms QCertBench.SZEGEDYSPEC.dimensions
#print axioms QCertBench.SZEGEDYSPEC.norms
#print axioms QCertBench.SZEGEDYSPEC.singularForm
#print axioms QCertBench.SZEGEDYSPEC.section5
#print axioms QCertBench.SZEGEDYSPEC.angular
#print axioms QCertBench.SZEGEDYSPEC.phaseGap_bound

#print axioms QCertBench.SZEGEDYSPEC.hyps_any
#print axioms QCertBench.SZEGEDYSPEC.same_eig_one
#print axioms QCertBench.SZEGEDYSPEC.same_walk
#print axioms QCertBench.SZEGEDYSPEC.perp_eig_zero
#print axioms QCertBench.SZEGEDYSPEC.perp_walk
#print axioms QCertBench.SZEGEDYSPEC.perp_lemma10_fails
#print axioms QCertBench.SZEGEDYSPEC.perp_norm
#print axioms QCertBench.SZEGEDYSPEC.angle_eig
#print axioms QCertBench.SZEGEDYSPEC.angle_eigenvector
#print axioms QCertBench.SZEGEDYSPEC.angle_row2
#print axioms QCertBench.SZEGEDYSPEC.chain_hyps
#print axioms QCertBench.SZEGEDYSPEC.chain_halfDiscr
#print axioms QCertBench.SZEGEDYSPEC.chain_phaseGap_le
#print axioms QCertBench.SZEGEDYSPEC.chain_gap

#print axioms QCertBench.SZEGEDYSPEC.half_hyps
#print axioms QCertBench.SZEGEDYSPEC.open_set_empty
#print axioms QCertBench.SZEGEDYSPEC.closed_mem
#print axioms QCertBench.SZEGEDYSPEC.printed_open_fails
