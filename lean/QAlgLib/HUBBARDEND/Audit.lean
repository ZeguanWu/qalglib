import QAlgLib.HUBBARDEND.Main
import QAlgLib.HUBBARDEND.Sanity

/-!
# HUBBARDEND: axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.HUBBARDEND.statement
#print axioms QAlgLib.HUBBARDEND.panelW
#print axioms QAlgLib.HUBBARDEND.panelW_realizes
#print axioms QAlgLib.HUBBARDEND.wGate_split
#print axioms QAlgLib.HUBBARDEND.wGateH_mem
#print axioms QAlgLib.HUBBARDEND.emb2W
#print axioms QAlgLib.HUBBARDEND.trotterStep
#print axioms QAlgLib.HUBBARDEND.trotter_eq
#print axioms QAlgLib.HUBBARDEND.pProd_eq
#print axioms QAlgLib.HUBBARDEND.vGate_eq
#print axioms QAlgLib.HUBBARDEND.wGate_eq
#print axioms QAlgLib.HUBBARDEND.core
