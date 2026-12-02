import QCertBench.HUBBARDEND.Main
import QCertBench.HUBBARDEND.Sanity

/-!
# HUBBARDEND: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.HUBBARDEND.statement
#print axioms QCertBench.HUBBARDEND.panelW
#print axioms QCertBench.HUBBARDEND.panelW_realizes
#print axioms QCertBench.HUBBARDEND.wGate_split
#print axioms QCertBench.HUBBARDEND.wGateH_mem
#print axioms QCertBench.HUBBARDEND.emb2W
#print axioms QCertBench.HUBBARDEND.trotterStep
#print axioms QCertBench.HUBBARDEND.trotter_eq
#print axioms QCertBench.HUBBARDEND.pProd_eq
#print axioms QCertBench.HUBBARDEND.vGate_eq
#print axioms QCertBench.HUBBARDEND.wGate_eq
#print axioms QCertBench.HUBBARDEND.core
