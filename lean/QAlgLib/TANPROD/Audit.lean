import QAlgLib.TANPROD.Main

/-!
# TANPROD: audit

Axiom audit of the main theorem and its parts. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). `statement` and `tanLemma41` take the flagged
result `FLAGGED.SingleQubitCliffordTApprox` (Tan25 Lemma 2.4) as an explicit hypothesis;
`monomialsAtZero` does not.

* `statement`: the main theorem, `FLAGGED.SingleQubitCliffordTApprox → Statement`.
* `monomialsAtZero`, `tanLemma41`: its two claims.
* `remark42`, `exists_coeff`, `exists_factor`, `exists_circuit`: the steps of the proof.
* `tanLemma41_hyps`, `exists_ordering`: the hypotheses can hold (Sanity).
-/

#check (QAlgLib.TANPROD.statement :
  QAlgLib.FLAGGED.SingleQubitCliffordTApprox → QAlgLib.TANPROD.Statement)

#print axioms QAlgLib.TANPROD.statement
#print axioms QAlgLib.TANPROD.monomialsAtZero
#print axioms QAlgLib.TANPROD.tanLemma41
#print axioms QAlgLib.TANPROD.remark42
#print axioms QAlgLib.TANPROD.exists_coeff
#print axioms QAlgLib.TANPROD.exists_factor
#print axioms QAlgLib.TANPROD.exists_circuit
#print axioms QAlgLib.TANPROD.tanLemma41_hyps
#print axioms QAlgLib.TANPROD.exists_ordering
