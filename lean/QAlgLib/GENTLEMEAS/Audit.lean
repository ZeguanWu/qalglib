import QAlgLib.GENTLEMEAS.Main
import QAlgLib.GENTLEMEAS.Sanity

/-!
# GENTLEMEAS: axiom audit

Prints the axioms of the main theorem `statement`, of its five parts and of the sanity checks.
Accepted code may use only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.GENTLEMEAS.statement

#print axioms QAlgLib.GENTLEMEAS.fidelityConvention
#print axioms QAlgLib.GENTLEMEAS.lemma7
#print axioms QAlgLib.GENTLEMEAS.lemma8
#print axioms QAlgLib.GENTLEMEAS.lemma8Sub
#print axioms QAlgLib.GENTLEMEAS.lemma9
#print axioms QAlgLib.GENTLEMEAS.posSemidef_sqrt_sub

#print axioms QAlgLib.GENTLEMEAS.Sanity.id_example
#print axioms QAlgLib.GENTLEMEAS.Sanity.proj_example
#print axioms QAlgLib.GENTLEMEAS.Sanity.orth_example
#print axioms QAlgLib.GENTLEMEAS.Sanity.remark_false
