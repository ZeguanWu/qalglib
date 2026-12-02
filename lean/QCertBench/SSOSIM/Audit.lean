import QCertBench.SSOSIM.Main
import QCertBench.SSOSIM.Sanity

/-!
# SSOSIM: axiom audit

Each main result must depend only on `propext`, `Classical.choice` and `Quot.sound`: the frozen `Statement.lean`
(`statement`, with its three claims) and the Sanity witnesses.
-/

#print axioms QCertBench.SSOSIM.statement
#print axioms QCertBench.SSOSIM.implementable
#print axioms QCertBench.SSOSIM.ssosim
#print axioms QCertBench.SSOSIM.ssogates
#print axioms QCertBench.SSOSIM.error
#print axioms QCertBench.SSOSIM.Sanity.hyps
#print axioms QCertBench.SSOSIM.Sanity.data_hyps
#print axioms QCertBench.SSOSIM.Sanity.hyps_all
#print axioms QCertBench.SSOSIM.Arith.isArith_X
#print axioms QCertBench.SSOSIM.Arith.isArith_Y
