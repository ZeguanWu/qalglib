import QAlgLib.QMETRO.Main
import QAlgLib.QMETRO.Sanity

/-!
# QMETRO: audit

Prints the axioms of the main theorem, of its five parts and of the sanity checks. Expected:
`propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms QAlgLib.QMETRO.statement
#print axioms QAlgLib.QMETRO.metropolisIdentity
#print axioms QAlgLib.QMETRO.acceptBalance
#print axioms QAlgLib.QMETRO.rejectZeroBalance
#print axioms QAlgLib.QMETRO.errorBound
#print axioms QAlgLib.QMETRO.failureBound
#print axioms QAlgLib.QMETRO.symmetric_one
#print axioms QAlgLib.QMETRO.not_basisCondition
#print axioms QAlgLib.QMETRO.replace_hyps
