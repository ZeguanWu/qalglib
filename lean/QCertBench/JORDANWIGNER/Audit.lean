import QCertBench.JORDANWIGNER.Main
import QCertBench.JORDANWIGNER.Sanity

/-!
# JORDANWIGNER (with PAULIROT): axiom audit

Each line prints the axioms of a main declaration; every one must list only `propext`,
`Classical.choice` and `Quot.sound`.
-/

#print axioms QCertBench.JORDANWIGNER.statement
#print axioms QCertBench.JORDANWIGNER.jordanWigner
#print axioms QCertBench.JORDANWIGNER.pauliRotations
#print axioms QCertBench.JORDANWIGNER.jwOperators
#print axioms QCertBench.JORDANWIGNER.qubitHamiltonians
#print axioms QCertBench.JORDANWIGNER.trotterFactors
#print axioms QCertBench.JORDANWIGNER.pauliRotClosedForm
#print axioms QCertBench.JORDANWIGNER.pauliRotBasics
#print axioms QCertBench.JORDANWIGNER.byproductPropagation
#print axioms QCertBench.JORDANWIGNER.oneQubitRotations
#print axioms QCertBench.JORDANWIGNER.eulerReduction
#print axioms QCertBench.JORDANWIGNER.rxxIdentity
#print axioms QCertBench.JORDANWIGNER.hubbardBasisChange
#print axioms QCertBench.JORDANWIGNER.eulerMerges
#print axioms QCertBench.JORDANWIGNER.prodOp_conj_pauliRot
#print axioms QCertBench.JORDANWIGNER.conj_wires_two
#print axioms QCertBench.JORDANWIGNER.ry_euler
#print axioms QCertBench.JORDANWIGNER.jwString_eq
