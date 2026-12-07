import QAlgLib.CPTP.Main
import QAlgLib.CPTP.Sanity

/-!
# CPTP: axiom audit

Prints the axioms of the main theorem and of its parts, and of the checks in `Sanity.lean`. Each must
list only `propext`, `Classical.choice` and `Quot.sound` (AGENTS.md, hard rule 2).
-/

#print axioms QAlgLib.CPTP.statement
#print axioms QAlgLib.CPTP.tensorIdentity
#print axioms QAlgLib.CPTP.adjointMap
#print axioms QAlgLib.CPTP.choiOperator
#print axioms QAlgLib.CPTP.proposition_2_20
#print axioms QAlgLib.CPTP.theorem_2_22
#print axioms QAlgLib.CPTP.zeroMapCase
#print axioms QAlgLib.CPTP.theorem_2_26
#print axioms QAlgLib.CPTP.corollary_2_27
#print axioms QAlgLib.CPTP.tfae_cp
#print axioms QAlgLib.CPTP.tfae_tp
#print axioms QAlgLib.CPTP.tfae_channel
#print axioms QAlgLib.CPTP.trB_eq_traceRight
#print axioms QAlgLib.CPTP.trA_eq_traceLeft
#print axioms QAlgLib.CPTP.traceRight_kronecker
#print axioms QAlgLib.CPTP.traceLeft_kronecker
#print axioms QAlgLib.CPTP.choiRank_zero
#print axioms QAlgLib.CPTP.isKrausRep_zero
#print axioms QAlgLib.CPTP.isChannel_id
#print axioms QAlgLib.CPTP.choiRank_id
#print axioms QAlgLib.CPTP.isChannel_dephase
#print axioms QAlgLib.CPTP.choiRank_dephase
#print axioms QAlgLib.CPTP.isPositiveMap_transpose
#print axioms QAlgLib.CPTP.not_isPositiveMap_tensorId_transpose
#print axioms QAlgLib.CPTP.not_posSemidef_choi_transpose
#print axioms QAlgLib.CPTP.not_isCompletelyPositive_transpose
#print axioms QAlgLib.CPTP.isCompletelyPositive_four
#print axioms QAlgLib.CPTP.not_isChannel_four
#print axioms QAlgLib.CPTP.nonempty_of_ne_zero
#print axioms QAlgLib.CPTP.isCompletelyPositive_universe
#print axioms QAlgLib.CPTP.choiRank_le_card
#print axioms QAlgLib.CPTP.IsChannel.isDensity
#print axioms QAlgLib.CPTP.isChannel_of_isEmpty
#print axioms QAlgLib.CPTP.not_isChannel_of_isEmpty_output
#print axioms QAlgLib.CPTP.isChannel_trace
#print axioms QAlgLib.CPTP.isChannel_prepare_iff
