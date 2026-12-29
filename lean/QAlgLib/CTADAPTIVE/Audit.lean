import QAlgLib.CTADAPTIVE.Main
import QAlgLib.CTADAPTIVE.Sanity

/-!
# CTADAPTIVE: audit

Axiom audit of the main theorem and its parts. The only admissible axioms are `propext`,
`Classical.choice` and `Quot.sound` (AGENTS.md §2 rule 2). No theorem takes a flagged result as a
hypothesis.

* `statement`: the main theorem, `Statement`.
* `eq49`, `eq54`, `eq60`, `claim_4_5`, `fact_4_10`, `claim_4_11`: its six claims.
* `exists_good`, `compile`, `reduction`, `act_bellCircuit`: the steps of the proofs of Claims 4.5 and
  4.11.
* The last block: the sanity checks.
-/

#check (QAlgLib.CTADAPTIVE.statement : QAlgLib.CTADAPTIVE.Statement)

#print axioms QAlgLib.CTADAPTIVE.statement
#print axioms QAlgLib.CTADAPTIVE.eq49
#print axioms QAlgLib.CTADAPTIVE.eq54
#print axioms QAlgLib.CTADAPTIVE.eq60
#print axioms QAlgLib.CTADAPTIVE.claim_4_5
#print axioms QAlgLib.CTADAPTIVE.fact_4_10
#print axioms QAlgLib.CTADAPTIVE.claim_4_11

#print axioms QAlgLib.CTADAPTIVE.AdaptiveCircuit.exists_good
#print axioms QAlgLib.CTADAPTIVE.compile
#print axioms QAlgLib.CTADAPTIVE.reduction
#print axioms QAlgLib.CTADAPTIVE.act_bellCircuit

#print axioms QAlgLib.CTADAPTIVE.halts_ofProgram
#print axioms QAlgLib.CTADAPTIVE.map_ofProgram
#print axioms QAlgLib.CTADAPTIVE.tcounts_ofProgram
#print axioms QAlgLib.CTADAPTIVE.map_ofProgram_of_exact
#print axioms QAlgLib.CTADAPTIVE.hypotheses_4_5
#print axioms QAlgLib.CTADAPTIVE.hypotheses_4_11
#print axioms QAlgLib.CTADAPTIVE.exactImpl_nil
#print axioms QAlgLib.CTADAPTIVE.hypotheses_repeatCircuit
#print axioms QAlgLib.CTADAPTIVE.tmax_repeatCircuit
#print axioms QAlgLib.CTADAPTIVE.not_halts_foreverCircuit
#print axioms QAlgLib.CTADAPTIVE.hermPauli_iff
#print axioms QAlgLib.CTADAPTIVE.magic_one
#print axioms QAlgLib.CTADAPTIVE.iota_eq_maxEnt
#print axioms QAlgLib.CTADAPTIVE.choiState_one
