import QAlgLib.SSOSIM.Main
import QAlgLib.SSOSIM.Sanity

/-!
# SSOSIM: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`: the frozen `Statement.lean`
(`statement`, with its three claims) and the Sanity witnesses.
-/

#print axioms QAlgLib.SSOSIM.statement
#print axioms QAlgLib.SSOSIM.implementable
#print axioms QAlgLib.SSOSIM.ssosim
#print axioms QAlgLib.SSOSIM.ssogates
#print axioms QAlgLib.SSOSIM.error
#print axioms QAlgLib.SSOSIM.Sanity.hyps
#print axioms QAlgLib.SSOSIM.Sanity.data_hyps
#print axioms QAlgLib.SSOSIM.Sanity.hyps_all
#print axioms QAlgLib.SSOSIM.Arith.isArith_X
#print axioms QAlgLib.SSOSIM.Arith.isArith_Y
