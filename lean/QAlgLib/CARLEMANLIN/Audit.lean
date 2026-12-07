import QAlgLib.CARLEMANLIN.Main

/-!
# CARLEMANLIN: axiom audit

Prints the axioms of the main theorem and of the results it is built from. Each must list only
`propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CARLEMANLIN.statement
#print axioms QAlgLib.CARLEMANLIN.lemma1
#print axioms QAlgLib.CARLEMANLIN.lemma2
#print axioms QAlgLib.CARLEMANLIN.corollary1
#print axioms QAlgLib.CARLEMANLIN.P.decay
#print axioms QAlgLib.CARLEMANLIN.P.roots
#print axioms QAlgLib.CARLEMANLIN.P.compare
#print axioms QAlgLib.CARLEMANLIN.P.hasDerivWithinAt_tpow_hier
#print axioms QAlgLib.CARLEMANLIN.P.quad_sum
#print axioms QAlgLib.CARLEMANLIN.P.cor428
#print axioms QAlgLib.CARLEMANLIN.P.cor429
#print axioms QAlgLib.CARLEMANLIN.P.Jf_top
