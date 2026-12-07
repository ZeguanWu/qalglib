import QAlgLib.BACKTRACK.Main
import QAlgLib.BACKTRACK.Sanity

/-!
# BACKTRACK: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.BACKTRACK.statement

#print axioms QAlgLib.BACKTRACK.roundClaims
#print axioms QAlgLib.BACKTRACK.lemma6
#print axioms QAlgLib.BACKTRACK.accept_pos
#print axioms QAlgLib.BACKTRACK.accept_neg
#print axioms QAlgLib.BACKTRACK.accept_neg_bits
#print axioms QAlgLib.BACKTRACK.walk_phi
#print axioms QAlgLib.BACKTRACK.projA_eta
#print axioms QAlgLib.BACKTRACK.projB_eta
#print axioms QAlgLib.BACKTRACK.roundProb_formula
#print axioms QAlgLib.BACKTRACK.eval_roundProgram
#print axioms QAlgLib.BACKTRACK.calls_A
#print axioms QAlgLib.BACKTRACK.calls_B
#print axioms QAlgLib.BACKTRACK.queries_round
#print axioms QAlgLib.BACKTRACK.prob_frac_le

#print axioms QAlgLib.BACKTRACK.Sanity.psi_norm
#print axioms QAlgLib.BACKTRACK.Sanity.cover_A
#print axioms QAlgLib.BACKTRACK.Sanity.cover_B
#print axioms QAlgLib.BACKTRACK.Sanity.reflA_on
#print axioms QAlgLib.BACKTRACK.Sanity.reflB_on
#print axioms QAlgLib.BACKTRACK.Sanity.reflB_root
#print axioms QAlgLib.BACKTRACK.Sanity.precision_le
#print axioms QAlgLib.BACKTRACK.Sanity.answersMarked_all
#print axioms QAlgLib.BACKTRACK.Sanity.answersMarked_none
#print axioms QAlgLib.BACKTRACK.Sanity.exists_enc
#print axioms QAlgLib.BACKTRACK.Sanity.exists_boxA
#print axioms QAlgLib.BACKTRACK.Sanity.exists_boxB
#print axioms QAlgLib.BACKTRACK.Sanity.sum_roundProb
#print axioms QAlgLib.BACKTRACK.Sanity.rounds_exist
#print axioms QAlgLib.BACKTRACK.Sanity.oneVertex
#print axioms QAlgLib.BACKTRACK.Sanity.path
#print axioms QAlgLib.BACKTRACK.Sanity.cherry
