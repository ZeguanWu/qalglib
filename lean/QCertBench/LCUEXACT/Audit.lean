import QCertBench.LCUEXACT.Main
import QCertBench.LCUEXACT.Sanity

/-!
# LCUEXACT: axiom audit

Prints the axioms of the main theorem, of its two parts, and of the checks in `Sanity.lean`. Each
must list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.LCUEXACT.statement
#print axioms QCertBench.LCUEXACT.lcuLemma
#print axioms QCertBench.LCUEXACT.logAncilla
#print axioms QCertBench.LCUEXACT.exists_prepare
#print axioms QCertBench.LCUEXACT.hyps_hold
#print axioms QCertBench.LCUEXACT.clog_eq_ceil_logb
#print axioms QCertBench.LCUEXACT.m_one
#print axioms QCertBench.LCUEXACT.hadamard_prepare
#print axioms QCertBench.LCUEXACT.select_two
#print axioms QCertBench.LCUEXACT.block_eq_of_agree
#print axioms QCertBench.LCUEXACT.norm_lcu_le
