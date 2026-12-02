import QCertBench.ELECWALK.Main
import QCertBench.ELECWALK.Sanity

/-!
# ELECWALK: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.ELECWALK.statement

#print axioms QCertBench.ELECWALK.detect_param
#print axioms QCertBench.ELECWALK.accept_pos
#print axioms QCertBench.ELECWALK.accept_neg
#print axioms QCertBench.ELECWALK.accept_formula
#print axioms QCertBench.ELECWALK.eval_phaseProgram
#print axioms QCertBench.ELECWALK.queries_phaseProgram
#print axioms QCertBench.ELECWALK.flow_bound
#print axioms QCertBench.ELECWALK.flowVec_perp

#print axioms QCertBench.ELECWALK.Sanity.exists_enc
#print axioms QCertBench.ELECWALK.Sanity.exists_walkBox
#print axioms QCertBench.ELECWALK.Sanity.exists_checkBox
#print axioms QCertBench.ELECWALK.Sanity.starState_inner
#print axioms QCertBench.ELECWALK.Sanity.refl_projOff_apply
#print axioms QCertBench.ELECWALK.Sanity.no_flow_empty
#print axioms QCertBench.ELECWALK.Sanity.twoVertex
#print axioms QCertBench.ELECWALK.Sanity.oneVertex
#print axioms QCertBench.ELECWALK.Sanity.disconnected
#print axioms QCertBench.ELECWALK.Sanity.notMarked_norm
#print axioms QCertBench.ELECWALK.Sanity.joint_eq
