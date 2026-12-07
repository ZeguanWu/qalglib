import QAlgLib.QHDCONVEX.Main
import QAlgLib.QHDCONVEX.Sanity

/-!
# QHDCONVEX: axiom audit

Each declaration below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- the main theorem and its seven parts
#print axioms QAlgLib.QHDCONVEX.statement
#print axioms QAlgLib.QHDCONVEX.lemma1
#print axioms QAlgLib.QHDCONVEX.lemma2
#print axioms QAlgLib.QHDCONVEX.lemma2Dim
#print axioms QAlgLib.QHDCONVEX.lemma2c
#print axioms QAlgLib.QHDCONVEX.eqB22
#print axioms QAlgLib.QHDCONVEX.proposition2
#print axioms QAlgLib.QHDCONVEX.theorem1
-- main lemmas
#print axioms QAlgLib.QHDCONVEX.convex_grad_le
#print axioms QAlgLib.QHDCONVEX.sub_le_fderiv
#print axioms QAlgLib.QHDCONVEX.integrable_dil
#print axioms QAlgLib.QHDCONVEX.jSq_eq
#print axioms QAlgLib.QHDCONVEX.momN_eq_one
#print axioms QAlgLib.QHDCONVEX.hasDerivAt_lyapM
-- non-vacuity
#print axioms QAlgLib.QHDCONVEX.qhd_hyps
#print axioms QAlgLib.QHDCONVEX.ccr
#print axioms QAlgLib.QHDCONVEX.ccr_dim
#print axioms QAlgLib.QHDCONVEX.lemma1_hyps
