import QAlgLib.JORDANWIGNER.Main
import QAlgLib.JORDANWIGNER.Sanity

/-!
# JORDANWIGNER (with PAULIROT): axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QAlgLib.JORDANWIGNER.statement
#print axioms QAlgLib.JORDANWIGNER.jordanWigner
#print axioms QAlgLib.JORDANWIGNER.pauliRotations
#print axioms QAlgLib.JORDANWIGNER.jwOperators
#print axioms QAlgLib.JORDANWIGNER.qubitHamiltonians
#print axioms QAlgLib.JORDANWIGNER.trotterFactors
#print axioms QAlgLib.JORDANWIGNER.pauliRotClosedForm
#print axioms QAlgLib.JORDANWIGNER.pauliRotBasics
#print axioms QAlgLib.JORDANWIGNER.byproductPropagation
#print axioms QAlgLib.JORDANWIGNER.oneQubitRotations
#print axioms QAlgLib.JORDANWIGNER.eulerReduction
#print axioms QAlgLib.JORDANWIGNER.rxxIdentity
#print axioms QAlgLib.JORDANWIGNER.hubbardBasisChange
#print axioms QAlgLib.JORDANWIGNER.eulerMerges
#print axioms QAlgLib.JORDANWIGNER.prodOp_conj_pauliRot
#print axioms QAlgLib.JORDANWIGNER.conj_wires_two
#print axioms QAlgLib.JORDANWIGNER.ry_euler
#print axioms QAlgLib.JORDANWIGNER.jwString_eq
