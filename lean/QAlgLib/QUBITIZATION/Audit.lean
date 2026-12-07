import QAlgLib.QUBITIZATION.Main
import QAlgLib.QUBITIZATION.Sanity

/-!
# QUBITIZATION: axiom audit

Prints the axioms of the main theorem, of its six parts, and of the checks in `Sanity.lean` and the
lemmas it cites. Each must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md,
hard rule 2).
-/

#print axioms QAlgLib.QUBITIZATION.statement
#print axioms QAlgLib.QUBITIZATION.lemma8_proof
#print axioms QAlgLib.QUBITIZATION.corollary9_proof
#print axioms QAlgLib.QUBITIZATION.lemma10_proof
#print axioms QAlgLib.QUBITIZATION.theorem2_proof
#print axioms QAlgLib.QUBITIZATION.chebyshev_proof
#print axioms QAlgLib.QUBITIZATION.rotation_proof
#print axioms QAlgLib.QUBITIZATION.hyps_all
#print axioms QAlgLib.QUBITIZATION.hyps_reflection
#print axioms QAlgLib.QUBITIZATION.not_isIterate_reflection
#print axioms QAlgLib.QUBITIZATION.iterate_fixed_of_abs_eq_one
#print axioms QAlgLib.QUBITIZATION.gPerp_eq
#print axioms QAlgLib.QUBITIZATION.act_aeval_eigen
#print axioms QAlgLib.QUBITIZATION.cheb_check
#print axioms QAlgLib.QUBITIZATION.act_reflG
#print axioms QAlgLib.QUBITIZATION.conj_refl0
#print axioms QAlgLib.QUBITIZATION.lemma10_standardForm
