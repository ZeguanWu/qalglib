import QAlgLib.TANUSYN.Main

/-!
# TANUSYN: axiom audit

Every line below must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

#check (QAlgLib.TANUSYN.statement :
  QAlgLib.FLAGGED.SingleQubitCliffordTApprox → QAlgLib.TANUSYN.Statement)

#print axioms QAlgLib.TANUSYN.statement
#print axioms QAlgLib.TANUSYN.tanTheorem11
#print axioms QAlgLib.TANUSYN.exists_eq89
#print axioms QAlgLib.TANUSYN.Lemma43.single
#print axioms QAlgLib.TANUSYN.mainBound_hyps
#print axioms QAlgLib.TANUSYN.tradeOff_hyps
#print axioms QAlgLib.TANUSYN.epsApprox_iff_tanApprox
#print axioms QAlgLib.TANUSYN.not_epsApprox_empty
#print axioms QAlgLib.TANUSYN.statement_block
