import QAlgLib.LIUSELECT.MainPart3
import QAlgLib.LIUSELECT.SanityPart3

/-!
# LIUSELECT: audit (part 3)

Axiom audit of the main theorem of part 3 and its parts. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). Part 3 takes the flagged proposition
`FLAGGED.SingleQubitCliffordTApprox` as an explicit hypothesis (AGENTS.md §2 rule 4,
`items/FLAGGED_RESULTS.md`); it is a hypothesis of the theorem, not an axiom, so it does not appear
in the lists below.

* `statementPart3`: the main theorem of part 3, `StatementPart3` (`Lemma7Cost ∧ Corollary1`).
* `lemma7Cost`, `corollary1`: its two claims.
* `epsApprox_ctrl_uK`, `four_queries`: the controlled query and the four queries.
* `epsApprox_ctrlPerm`, `epsApprox_ctrlSelect`: the controlled `Π` and the controlled `SELECT`.
* `epsApprox_adj`, `epsApprox_uncontrol`: the adjoint program and the control set to `|1⟩`.
* `ucuBound_le`, `bound14L_le_cor1`, `s_pow_le`: the bounds.
* the sanity theorems of `SanityPart3`.
-/

#check (QAlgLib.LIUSELECT.statementPart3 :
  QAlgLib.FLAGGED.SingleQubitCliffordTApprox → QAlgLib.LIUSELECT.StatementPart3)

#print axioms QAlgLib.LIUSELECT.statementPart3
#print axioms QAlgLib.LIUSELECT.lemma7Cost
#print axioms QAlgLib.LIUSELECT.corollary1
#print axioms QAlgLib.LIUSELECT.epsApprox_ctrl_uK
#print axioms QAlgLib.LIUSELECT.four_queries
#print axioms QAlgLib.LIUSELECT.epsApprox_ctrlPerm
#print axioms QAlgLib.LIUSELECT.epsApprox_ctrlSelect
#print axioms QAlgLib.LIUSELECT.epsApprox_adj
#print axioms QAlgLib.LIUSELECT.epsApprox_uncontrol
#print axioms QAlgLib.LIUSELECT.ucuBound_le
#print axioms QAlgLib.LIUSELECT.bound14L_le_cor1
#print axioms QAlgLib.LIUSELECT.s_pow_le
#print axioms QAlgLib.LIUSELECT.lemma7Cost_hyps
#print axioms QAlgLib.LIUSELECT.corollary1_hyps
#print axioms QAlgLib.LIUSELECT.corollary1_hyps_two
#print axioms QAlgLib.LIUSELECT.costApprox_not_trivial
#print axioms QAlgLib.LIUSELECT.bound14L_pos
#print axioms QAlgLib.LIUSELECT.bound_cor1_pos
