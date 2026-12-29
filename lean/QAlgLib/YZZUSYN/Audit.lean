import QAlgLib.YZZUSYN.Main
import QAlgLib.YZZUSYN.Sanity

/-!
# YZZUSYN: axiom audit

Every line below must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md, hard rule 2).
-/

#check (QAlgLib.YZZUSYN.statement : QAlgLib.YZZUSYN.Statement)

/-! ## The main theorem and its two claims -/

#print axioms QAlgLib.YZZUSYN.statement
#print axioms QAlgLib.YZZUSYN.eq67to69
#print axioms QAlgLib.YZZUSYN.theoremV4

/-! ## The steps of the proof -/

#print axioms QAlgLib.YZZUSYN.exists_k
#print axioms QAlgLib.YZZUSYN.vCircuit
#print axioms QAlgLib.YZZUSYN.main_bounds
#print axioms QAlgLib.YZZUSYN.toC_signalRot
#print axioms QAlgLib.YZZUSYN.ampOp_toC
#print axioms QAlgLib.YZZUSYN.progOp_seqProg
#print axioms QAlgLib.YZZUSYN.tCount_seqProg
#print axioms QAlgLib.YZZUSYN.conj_relabel
#print axioms QAlgLib.YZZUSYN.two_le_of_hyps

/-! ## `Sanity.lean`: the hypotheses can hold, and the success condition is not trivial -/

#print axioms QAlgLib.YZZUSYN.theoremV4_hyps
#print axioms QAlgLib.YZZUSYN.eq67to69_hyps
#print axioms QAlgLib.YZZUSYN.not_epsApprox_empty
#print axioms QAlgLib.YZZUSYN.form_97
