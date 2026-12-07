import QAlgLib.LEARNGRAPH.Main
import QAlgLib.LEARNGRAPH.Sanity

/-!
# LEARNGRAPH: axiom audit

Prints the axioms of the main theorem, of its parts, of the route lemmas later items can reuse, and
of the checks in `Sanity.lean`. Each must list only `propext`, `Classical.choice` and `Quot.sound`
(AGENTS.md rule 2).
-/

#print axioms QAlgLib.LEARNGRAPH.statement
#print axioms QAlgLib.LEARNGRAPH.flowMinAttained_claim
#print axioms QAlgLib.LEARNGRAPH.theorem3Boolean_claim
#print axioms QAlgLib.LEARNGRAPH.theorem3Expand_claim
#print axioms QAlgLib.LEARNGRAPH.theorem3Encoded_claim
#print axioms QAlgLib.LEARNGRAPH.bitsSuffice_claim
#print axioms QAlgLib.LEARNGRAPH.Boolean.negW_isWitness0
#print axioms QAlgLib.LEARNGRAPH.Boolean.negW_size
#print axioms QAlgLib.LEARNGRAPH.Boolean.posW_isWitness1
#print axioms QAlgLib.LEARNGRAPH.Boolean.posW_size
#print axioms QAlgLib.LEARNGRAPH.Expand.isFlow_expand
#print axioms QAlgLib.LEARNGRAPH.Expand.inflow_sub_outflow
#print axioms QAlgLib.LEARNGRAPH.Expand.isCorrect_expand
#print axioms QAlgLib.LEARNGRAPH.Sanity.orGraph_correct
#print axioms QAlgLib.LEARNGRAPH.Sanity.orGraph_hasFlows
#print axioms QAlgLib.LEARNGRAPH.Sanity.orGraph_negComplexity
#print axioms QAlgLib.LEARNGRAPH.Sanity.or2_posComplexity
#print axioms QAlgLib.LEARNGRAPH.Sanity.or2_complexity
#print axioms QAlgLib.LEARNGRAPH.Sanity.or2_flow_10
#print axioms QAlgLib.LEARNGRAPH.Sanity.or2_flow_11
#print axioms QAlgLib.LEARNGRAPH.Sanity.boolean_hyps
#print axioms QAlgLib.LEARNGRAPH.Sanity.expand_hyps
#print axioms QAlgLib.LEARNGRAPH.Sanity.correct_without_flow
