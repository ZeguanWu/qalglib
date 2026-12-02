import QCertBench.QUBITIZATION.Main
import QCertBench.QUBITIZATION.Sanity

/-!
# QUBITIZATION: axiom audit

Prints the axioms of the main theorem, of its six parts, and of the checks in `Sanity.lean` and the
lemmas it cites. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QCertBench.QUBITIZATION.statement
#print axioms QCertBench.QUBITIZATION.lemma8_proof
#print axioms QCertBench.QUBITIZATION.corollary9_proof
#print axioms QCertBench.QUBITIZATION.lemma10_proof
#print axioms QCertBench.QUBITIZATION.theorem2_proof
#print axioms QCertBench.QUBITIZATION.chebyshev_proof
#print axioms QCertBench.QUBITIZATION.rotation_proof
#print axioms QCertBench.QUBITIZATION.hyps_all
#print axioms QCertBench.QUBITIZATION.hyps_reflection
#print axioms QCertBench.QUBITIZATION.not_isIterate_reflection
#print axioms QCertBench.QUBITIZATION.iterate_fixed_of_abs_eq_one
#print axioms QCertBench.QUBITIZATION.gPerp_eq
#print axioms QCertBench.QUBITIZATION.act_aeval_eigen
#print axioms QCertBench.QUBITIZATION.cheb_check
#print axioms QCertBench.QUBITIZATION.act_reflG
#print axioms QCertBench.QUBITIZATION.conj_refl0
#print axioms QCertBench.QUBITIZATION.lemma10_standardForm
