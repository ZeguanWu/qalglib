import QCertBench.GAPPEDPE.Main
import QCertBench.GAPPEDPE.Sanity

/-!
# GAPPEDPE: axiom audit

Prints the axioms of the main theorem, of its parts, and of the checks in `Sanity.lean`. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.GAPPEDPE.statement
#print axioms QCertBench.GAPPEDPE.lemma22_proof
#print axioms QCertBench.GAPPEDPE.cost_proof
#print axioms QCertBench.GAPPEDPE.eval_qpeU
#print axioms QCertBench.GAPPEDPE.run_runs
#print axioms QCertBench.GAPPEDPE.act_voteCircuit
#print axioms QCertBench.GAPPEDPE.vote_tail
#print axioms QCertBench.GAPPEDPE.fail_le
#print axioms QCertBench.GAPPEDPE.queries_gpeProgram
#print axioms QCertBench.GAPPEDPE.Sanity.hyps_hold
#print axioms QCertBench.GAPPEDPE.Sanity.cases_nonempty
#print axioms QCertBench.GAPPEDPE.Sanity.two_le_estBits
