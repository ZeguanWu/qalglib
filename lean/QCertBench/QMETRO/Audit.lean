import QCertBench.QMETRO.Main
import QCertBench.QMETRO.Sanity

/-!
# QMETRO: audit

Prints the axioms of the main theorem, of its five parts and of the sanity checks. Expected:
`propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms QCertBench.QMETRO.statement
#print axioms QCertBench.QMETRO.metropolisIdentity
#print axioms QCertBench.QMETRO.acceptBalance
#print axioms QCertBench.QMETRO.rejectZeroBalance
#print axioms QCertBench.QMETRO.errorBound
#print axioms QCertBench.QMETRO.failureBound
#print axioms QCertBench.QMETRO.symmetric_one
#print axioms QCertBench.QMETRO.not_basisCondition
#print axioms QCertBench.QMETRO.replace_hyps
