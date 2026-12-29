import QAlgLib.TANUCU.Main
import QAlgLib.TANUCU.Sanity

/-!
# TANUCU: axiom audit

Every line below must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

#check (QAlgLib.TANUCU.statement :
  QAlgLib.FLAGGED.SingleQubitCliffordTApprox → QAlgLib.TANUCU.Statement)

#print axioms QAlgLib.TANUCU.statement
#print axioms QAlgLib.TANUCU.tanLemma43
#print axioms QAlgLib.TANUCU.lemma41_last
#print axioms QAlgLib.TANUCU.rGate_mul_dGate
#print axioms QAlgLib.TANUCU.exists_list
#print axioms QAlgLib.TANUCU.tanLemma43_hyps
#print axioms QAlgLib.TANUCU.not_implementsWithin_one
#print axioms QAlgLib.TANUCU.tanLemma43_blockForm
