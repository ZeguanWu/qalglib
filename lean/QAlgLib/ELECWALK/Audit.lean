import QAlgLib.ELECWALK.Main
import QAlgLib.ELECWALK.Sanity

/-!
# ELECWALK: axiom audit

Prints the axioms the main theorem depends on, then those of the proof's main steps, and of the sanity
checks. Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.ELECWALK.statement

#print axioms QAlgLib.ELECWALK.detect_param
#print axioms QAlgLib.ELECWALK.accept_pos
#print axioms QAlgLib.ELECWALK.accept_neg
#print axioms QAlgLib.ELECWALK.accept_formula
#print axioms QAlgLib.ELECWALK.eval_phaseProgram
#print axioms QAlgLib.ELECWALK.queries_phaseProgram
#print axioms QAlgLib.ELECWALK.flow_bound
#print axioms QAlgLib.ELECWALK.flowVec_perp

#print axioms QAlgLib.ELECWALK.Sanity.exists_enc
#print axioms QAlgLib.ELECWALK.Sanity.exists_walkBox
#print axioms QAlgLib.ELECWALK.Sanity.exists_checkBox
#print axioms QAlgLib.ELECWALK.Sanity.starState_inner
#print axioms QAlgLib.ELECWALK.Sanity.refl_projOff_apply
#print axioms QAlgLib.ELECWALK.Sanity.no_flow_empty
#print axioms QAlgLib.ELECWALK.Sanity.twoVertex
#print axioms QAlgLib.ELECWALK.Sanity.oneVertex
#print axioms QAlgLib.ELECWALK.Sanity.disconnected
#print axioms QAlgLib.ELECWALK.Sanity.notMarked_norm
#print axioms QAlgLib.ELECWALK.Sanity.joint_eq
