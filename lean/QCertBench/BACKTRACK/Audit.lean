import QCertBench.BACKTRACK.Main
import QCertBench.BACKTRACK.Sanity

/-!
# BACKTRACK: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.BACKTRACK.statement

#print axioms QCertBench.BACKTRACK.roundClaims
#print axioms QCertBench.BACKTRACK.lemma6
#print axioms QCertBench.BACKTRACK.accept_pos
#print axioms QCertBench.BACKTRACK.accept_neg
#print axioms QCertBench.BACKTRACK.accept_neg_bits
#print axioms QCertBench.BACKTRACK.walk_phi
#print axioms QCertBench.BACKTRACK.projA_eta
#print axioms QCertBench.BACKTRACK.projB_eta
#print axioms QCertBench.BACKTRACK.roundProb_formula
#print axioms QCertBench.BACKTRACK.eval_roundProgram
#print axioms QCertBench.BACKTRACK.calls_A
#print axioms QCertBench.BACKTRACK.calls_B
#print axioms QCertBench.BACKTRACK.queries_round
#print axioms QCertBench.BACKTRACK.prob_frac_le

#print axioms QCertBench.BACKTRACK.Sanity.psi_norm
#print axioms QCertBench.BACKTRACK.Sanity.cover_A
#print axioms QCertBench.BACKTRACK.Sanity.cover_B
#print axioms QCertBench.BACKTRACK.Sanity.reflA_on
#print axioms QCertBench.BACKTRACK.Sanity.reflB_on
#print axioms QCertBench.BACKTRACK.Sanity.reflB_root
#print axioms QCertBench.BACKTRACK.Sanity.precision_le
#print axioms QCertBench.BACKTRACK.Sanity.answersMarked_all
#print axioms QCertBench.BACKTRACK.Sanity.answersMarked_none
#print axioms QCertBench.BACKTRACK.Sanity.exists_enc
#print axioms QCertBench.BACKTRACK.Sanity.exists_boxA
#print axioms QCertBench.BACKTRACK.Sanity.exists_boxB
#print axioms QCertBench.BACKTRACK.Sanity.sum_roundProb
#print axioms QCertBench.BACKTRACK.Sanity.rounds_exist
#print axioms QCertBench.BACKTRACK.Sanity.oneVertex
#print axioms QCertBench.BACKTRACK.Sanity.path
#print axioms QCertBench.BACKTRACK.Sanity.cherry
