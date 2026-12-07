import QAlgLib.JACOBIANGER.Main
import QAlgLib.JACOBIANGER.Sanity

/-!
# JACOBIANGER: axiom audit

Prints the axioms of the main theorem and of its parts. Each must list only `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.JACOBIANGER.statement
#print axioms QAlgLib.JACOBIANGER.besselReal
#print axioms QAlgLib.JACOBIANGER.jacobiAnger
#print axioms QAlgLib.JACOBIANGER.lc16
#print axioms QAlgLib.JACOBIANGER.eq55
#print axioms QAlgLib.JACOBIANGER.eq56
#print axioms QAlgLib.JACOBIANGER.lc17
#print axioms QAlgLib.JACOBIANGER.def52
#print axioms QAlgLib.JACOBIANGER.lemma57
#print axioms QAlgLib.JACOBIANGER.lemma59
#print axioms QAlgLib.JACOBIANGER.blockTruncation
#print axioms QAlgLib.JACOBIANGER.besselJ_hasSum
#print axioms QAlgLib.JACOBIANGER.besselJ_genfun
#print axioms QAlgLib.JACOBIANGER.Sanity.block_odd_multiplicative_fails
#print axioms QAlgLib.JACOBIANGER.Sanity.lemma57_printed_sign_false
