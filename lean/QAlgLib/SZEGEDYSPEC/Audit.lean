import QAlgLib.SZEGEDYSPEC.Main
import QAlgLib.SZEGEDYSPEC.Sanity
import QAlgLib.SZEGEDYSPEC.Sanity2

/-!
# SZEGEDYSPEC: axiom audit

Prints the axioms the main theorem depends on, then those of its parts, the proof's main steps and
the sanity checks (`Sanity2` was added after Astra's review, note N1). Accepted code may use only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.SZEGEDYSPEC.statement

#print axioms QAlgLib.SZEGEDYSPEC.spectralTheorem
#print axioms QAlgLib.SZEGEDYSPEC.markovWalk
#print axioms QAlgLib.SZEGEDYSPEC.phaseGapBound

#print axioms QAlgLib.SZEGEDYSPEC.walk_pair
#print axioms QAlgLib.SZEGEDYSPEC.relations
#print axioms QAlgLib.SZEGEDYSPEC.reverse_row
#print axioms QAlgLib.SZEGEDYSPEC.eigenvalue_shape
#print axioms QAlgLib.SZEGEDYSPEC.noOther
#print axioms QAlgLib.SZEGEDYSPEC.dimensions
#print axioms QAlgLib.SZEGEDYSPEC.norms
#print axioms QAlgLib.SZEGEDYSPEC.singularForm
#print axioms QAlgLib.SZEGEDYSPEC.section5
#print axioms QAlgLib.SZEGEDYSPEC.angular
#print axioms QAlgLib.SZEGEDYSPEC.phaseGap_bound

#print axioms QAlgLib.SZEGEDYSPEC.hyps_any
#print axioms QAlgLib.SZEGEDYSPEC.same_eig_one
#print axioms QAlgLib.SZEGEDYSPEC.same_walk
#print axioms QAlgLib.SZEGEDYSPEC.perp_eig_zero
#print axioms QAlgLib.SZEGEDYSPEC.perp_walk
#print axioms QAlgLib.SZEGEDYSPEC.perp_lemma10_fails
#print axioms QAlgLib.SZEGEDYSPEC.perp_norm
#print axioms QAlgLib.SZEGEDYSPEC.angle_eig
#print axioms QAlgLib.SZEGEDYSPEC.angle_eigenvector
#print axioms QAlgLib.SZEGEDYSPEC.angle_row2
#print axioms QAlgLib.SZEGEDYSPEC.chain_hyps
#print axioms QAlgLib.SZEGEDYSPEC.chain_halfDiscr
#print axioms QAlgLib.SZEGEDYSPEC.chain_phaseGap_le
#print axioms QAlgLib.SZEGEDYSPEC.chain_gap

#print axioms QAlgLib.SZEGEDYSPEC.half_hyps
#print axioms QAlgLib.SZEGEDYSPEC.open_set_empty
#print axioms QAlgLib.SZEGEDYSPEC.closed_mem
#print axioms QAlgLib.SZEGEDYSPEC.printed_open_fails
