import QAlgLib.LCUEXACT.Main
import QAlgLib.LCUEXACT.Sanity

/-!
# LCUEXACT: axiom audit

Prints the axioms of the main theorem, of its two parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.LCUEXACT.statement
#print axioms QAlgLib.LCUEXACT.lcuLemma
#print axioms QAlgLib.LCUEXACT.logAncilla
#print axioms QAlgLib.LCUEXACT.exists_prepare
#print axioms QAlgLib.LCUEXACT.hyps_hold
#print axioms QAlgLib.LCUEXACT.clog_eq_ceil_logb
#print axioms QAlgLib.LCUEXACT.m_one
#print axioms QAlgLib.LCUEXACT.hadamard_prepare
#print axioms QAlgLib.LCUEXACT.select_two
#print axioms QAlgLib.LCUEXACT.block_eq_of_agree
#print axioms QAlgLib.LCUEXACT.norm_lcu_le
