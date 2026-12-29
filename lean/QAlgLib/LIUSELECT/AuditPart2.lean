import QAlgLib.LIUSELECT.Lemma9
import QAlgLib.LIUSELECT.SanityPart2

/-!
# LIUSELECT: audit (part 2)

Axiom audit of the main theorem of part 2 and its parts. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). Part 2 takes no flagged hypothesis.

* `statementPart2`: the main theorem of part 2, `StatementPart2` (`Lemma7C ∧ Lemma9`).
* `lemma7C`, `lemma9`: its two claims.
* `kt_herm`, `kt_err`, `blockEnc9`: the matrix part of Lemma 9.
* `ctrl9`: the circuit of a singly controlled query.
* the sanity theorems of `SanityPart2`.
-/

#check (QAlgLib.LIUSELECT.statementPart2 : QAlgLib.LIUSELECT.StatementPart2)

#print axioms QAlgLib.LIUSELECT.statementPart2
#print axioms QAlgLib.LIUSELECT.lemma7C
#print axioms QAlgLib.LIUSELECT.lemma9
#print axioms QAlgLib.LIUSELECT.kt_herm
#print axioms QAlgLib.LIUSELECT.kt_err
#print axioms QAlgLib.LIUSELECT.blockEnc9
#print axioms QAlgLib.LIUSELECT.ctrl9
#print axioms QAlgLib.LIUSELECT.lemma7C_hyps
#print axioms QAlgLib.LIUSELECT.lemma9_hyps
#print axioms QAlgLib.LIUSELECT.lemma9_hyps_one
#print axioms QAlgLib.LIUSELECT.exactOp_unique
#print axioms QAlgLib.LIUSELECT.exactOp_nil
#print axioms QAlgLib.LIUSELECT.bound15_lt_one
#print axioms QAlgLib.LIUSELECT.bound14_pos
