import QCertBench.TAYLORGATES.Main
import QCertBench.TAYLORGATES.Sanity

/-!
# TAYLORGATES: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`. The main theorem is
`statement`, which is `statement_of` (from MCGATE's claim (3)) applied to `MCGATE.reflection_claim`.
-/

#print axioms QCertBench.TAYLORGATES.statement
#print axioms QCertBench.TAYLORGATES.statement_of
#print axioms QCertBench.TAYLORGATES.prep
#print axioms QCertBench.TAYLORGATES.calls
#print axioms QCertBench.TAYLORGATES.implements_of
#print axioms QCertBench.TAYLORGATES.gates_of
#print axioms QCertBench.TAYLORGATES.segError
#print axioms QCertBench.TAYLORGATES.orderClaim
#print axioms QCertBench.TAYLORGATES.continuity
#print axioms QCertBench.TAYLORGATES.act_prep
#print axioms QCertBench.TAYLORGATES.cleanImpl_segOf
#print axioms QCertBench.TAYLORGATES.density_bound
#print axioms QCertBench.TAYLORGATES.iterate_bound
#print axioms QCertBench.TAYLORGATES.gates_hyps
#print axioms QCertBench.TAYLORGATES.segError_hyps
#print axioms QCertBench.TAYLORGATES.gates_hyps_all
#print axioms QCertBench.TAYLORGATES.segError_hyps_all
