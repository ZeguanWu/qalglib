import QAlgLib.TAYLORGATES.Main
import QAlgLib.TAYLORGATES.Sanity

/-!
# TAYLORGATES: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`. The main theorem is
`statement`, which is `statement_of` (from MCGATE's claim (3)) applied to `MCGATE.reflection_claim`.
-/

#print axioms QAlgLib.TAYLORGATES.statement
#print axioms QAlgLib.TAYLORGATES.statement_of
#print axioms QAlgLib.TAYLORGATES.prep
#print axioms QAlgLib.TAYLORGATES.calls
#print axioms QAlgLib.TAYLORGATES.implements_of
#print axioms QAlgLib.TAYLORGATES.gates_of
#print axioms QAlgLib.TAYLORGATES.segError
#print axioms QAlgLib.TAYLORGATES.orderClaim
#print axioms QAlgLib.TAYLORGATES.continuity
#print axioms QAlgLib.TAYLORGATES.act_prep
#print axioms QAlgLib.TAYLORGATES.cleanImpl_segOf
#print axioms QAlgLib.TAYLORGATES.density_bound
#print axioms QAlgLib.TAYLORGATES.iterate_bound
#print axioms QAlgLib.TAYLORGATES.gates_hyps
#print axioms QAlgLib.TAYLORGATES.segError_hyps
#print axioms QAlgLib.TAYLORGATES.gates_hyps_all
#print axioms QAlgLib.TAYLORGATES.segError_hyps_all
