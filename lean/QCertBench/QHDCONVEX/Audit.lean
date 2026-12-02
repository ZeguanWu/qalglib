import QCertBench.QHDCONVEX.Main
import QCertBench.QHDCONVEX.Sanity

/-!
# QHDCONVEX: axiom audit

Each declaration below must depend only on `propext`, `Classical.choice` and `Quot.sound`.
-/

-- the main theorem and its seven parts
#print axioms QCertBench.QHDCONVEX.statement
#print axioms QCertBench.QHDCONVEX.lemma1
#print axioms QCertBench.QHDCONVEX.lemma2
#print axioms QCertBench.QHDCONVEX.lemma2Dim
#print axioms QCertBench.QHDCONVEX.lemma2c
#print axioms QCertBench.QHDCONVEX.eqB22
#print axioms QCertBench.QHDCONVEX.proposition2
#print axioms QCertBench.QHDCONVEX.theorem1
-- main lemmas
#print axioms QCertBench.QHDCONVEX.convex_grad_le
#print axioms QCertBench.QHDCONVEX.sub_le_fderiv
#print axioms QCertBench.QHDCONVEX.integrable_dil
#print axioms QCertBench.QHDCONVEX.jSq_eq
#print axioms QCertBench.QHDCONVEX.momN_eq_one
#print axioms QCertBench.QHDCONVEX.hasDerivAt_lyapM
-- non-vacuity
#print axioms QCertBench.QHDCONVEX.qhd_hyps
#print axioms QCertBench.QHDCONVEX.ccr
#print axioms QCertBench.QHDCONVEX.ccr_dim
#print axioms QCertBench.QHDCONVEX.lemma1_hyps
