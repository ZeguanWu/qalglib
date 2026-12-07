import QAlgLib.GAPPEDPE.Main
import QAlgLib.GAPPEDPE.Sanity

/-!
# GAPPEDPE: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.GAPPEDPE.statement
#print axioms QAlgLib.GAPPEDPE.lemma22_proof
#print axioms QAlgLib.GAPPEDPE.cost_proof
#print axioms QAlgLib.GAPPEDPE.eval_qpeU
#print axioms QAlgLib.GAPPEDPE.run_runs
#print axioms QAlgLib.GAPPEDPE.act_voteCircuit
#print axioms QAlgLib.GAPPEDPE.vote_tail
#print axioms QAlgLib.GAPPEDPE.fail_le
#print axioms QAlgLib.GAPPEDPE.queries_gpeProgram
#print axioms QAlgLib.GAPPEDPE.Sanity.hyps_hold
#print axioms QAlgLib.GAPPEDPE.Sanity.cases_nonempty
#print axioms QAlgLib.GAPPEDPE.Sanity.two_le_estBits
