import QCertBench.CPTP.Main
import QCertBench.CPTP.Sanity

/-!
# CPTP: axiom audit

Prints the axioms of the main theorem and of its parts, and of the checks in `Sanity.lean`. Each must
list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QCertBench.CPTP.statement
#print axioms QCertBench.CPTP.tensorIdentity
#print axioms QCertBench.CPTP.adjointMap
#print axioms QCertBench.CPTP.choiOperator
#print axioms QCertBench.CPTP.proposition_2_20
#print axioms QCertBench.CPTP.theorem_2_22
#print axioms QCertBench.CPTP.zeroMapCase
#print axioms QCertBench.CPTP.theorem_2_26
#print axioms QCertBench.CPTP.corollary_2_27
#print axioms QCertBench.CPTP.tfae_cp
#print axioms QCertBench.CPTP.tfae_tp
#print axioms QCertBench.CPTP.tfae_channel
#print axioms QCertBench.CPTP.trB_eq_traceRight
#print axioms QCertBench.CPTP.trA_eq_traceLeft
#print axioms QCertBench.CPTP.traceRight_kronecker
#print axioms QCertBench.CPTP.traceLeft_kronecker
#print axioms QCertBench.CPTP.choiRank_zero
#print axioms QCertBench.CPTP.isKrausRep_zero
#print axioms QCertBench.CPTP.isChannel_id
#print axioms QCertBench.CPTP.choiRank_id
#print axioms QCertBench.CPTP.isChannel_dephase
#print axioms QCertBench.CPTP.choiRank_dephase
#print axioms QCertBench.CPTP.isPositiveMap_transpose
#print axioms QCertBench.CPTP.not_isPositiveMap_tensorId_transpose
#print axioms QCertBench.CPTP.not_posSemidef_choi_transpose
#print axioms QCertBench.CPTP.not_isCompletelyPositive_transpose
#print axioms QCertBench.CPTP.isCompletelyPositive_four
#print axioms QCertBench.CPTP.not_isChannel_four
#print axioms QCertBench.CPTP.nonempty_of_ne_zero
#print axioms QCertBench.CPTP.isCompletelyPositive_universe
#print axioms QCertBench.CPTP.choiRank_le_card
#print axioms QCertBench.CPTP.IsChannel.isDensity
#print axioms QCertBench.CPTP.isChannel_of_isEmpty
#print axioms QCertBench.CPTP.not_isChannel_of_isEmpty_output
#print axioms QCertBench.CPTP.isChannel_trace
#print axioms QCertBench.CPTP.isChannel_prepare_iff
